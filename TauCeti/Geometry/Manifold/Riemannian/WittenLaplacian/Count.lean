/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.IsometricChart
public import TauCeti.Geometry.Manifold.Morse.IsometricChart.Normalized
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.LowEnergy
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Quasimode
import TauCeti.Geometry.Manifold.Morse.IsometricChart.Orientation

/-!
# The number of low-energy forms of the Witten Laplacian on a closed manifold

Let `f` be a smooth function on a compact oriented Riemannian manifold `M` of dimension `n`, and
`Δ_t = Δ + t K_f + t² |df|²` its Witten Laplacian (`TauCeti.wittenLaplacian`). Witten's analytic
proof of the Morse inequalities shows that, for large `t`, `Δ_t` has in degree `k` exactly as many
low-lying eigenvalues as `f` has critical points of Morse index `k`, and that the rest of its
spectrum lies above a gap linear in `t`. This file proves this count for the quadratic form of
`Δ_t` on smooth forms, when the metric is Euclidean near the critical points.

The two halves of the count are on hand for given charts: quasimodes in isometric Morse charts
with disjoint images span a space of dimension the number `N` of charts of Morse index `k` on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`
(`TauCeti.eventually_exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le`), and for a
partition by squares adapted to the charts, every space on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ t c ∫_M |α|² vol` has dimension at most `N`
(`TauCeti.eventually_forall_rank_le_of_integralTopForm_inner_wittenLaplacian_le`). Both ask the
charts to preserve orientation. This file removes that requirement and the supplied partition:

* **Orientation.** Inside an isometric Morse chart `φ : U → M` centred at `x₀` there is one which
  preserves orientation everywhere, with the same centre and quadratic model
  (`TauCeti.IsLocalRiemannianIsometry.exists_isOrientationPreservingAt`), so the charts may be
  replaced by orientation-preserving ones.
* **The count for isometric Morse charts.** On a closed manifold, for isometric Morse charts with
  disjoint images centred at all the critical points of `f`, the partition by squares of
  `TauCeti.exists_sum_sq_add_sq_eq_one_of_forall_mgradient_eq_zero` gives the upper bound, and so
  for every `ε > 0` and all large `t` the largest dimension of a space of smooth `k`-forms on which
  the quadratic form of `Δ_t` is at most `λ` times the squared `L²` norm is `N`, for every
  `ε ≤ λ ≤ t c`
  (`TauCeti.eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian`).
* **The count for Morse charts.** When the Euclidean charts of Morse charts
  (`TauCeti.MorseBottChart.euclideanChart`) in their coordinates
  (`TauCeti.MorseBottChart.euclideanCoord`) at the critical points are local Riemannian isometries
  with disjoint images, their weights are `±1` and their numbers of negative weights are the Morse
  indices, so `N` is the number of critical points of `f` of Morse index `k`
  (`TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`).
* **The count for normalized Morse charts.** When instead the metric is Euclidean in the
  normalized coordinates `f = f x - |v⁻|² + |v⁺|²` of Morse charts at the critical points
  (`TauCeti.MorseChart.IsNormalizedEuclidean`), as for the standard metrics of Morse–Smale theory,
  the inverse normalized charts are isometric Morse charts with weights `±2`, and the count holds
  with the gap `2 t`:
  `eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian_of_normalized`.

For the self-adjoint Witten Laplacian on `L²` forms, the min-max principle turns the count into
the statement that `Δ_t` has exactly `N` eigenvalues in `[0, ε]` and none in `(ε, t]` in degree
`k`, counted with multiplicity
(`TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`,
in `TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Count`).

## Main results

* `TauCeti.eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian`: the low-energy count
  on a closed manifold by the isometric Morse charts of index `k`.
* `TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`: the
  low-energy count on a closed manifold by the critical points of Morse index `k`.
* `eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian_of_normalized`:
  the same count, with the gap `2 t`, for metrics Euclidean in normalized Morse coordinates.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

section IsometricChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k l : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [LinearOrder ι]

/-- **The low-energy forms of the Witten Laplacian on a closed manifold.** Let `f` be a smooth
function on a compact, oriented, Hausdorff, boundaryless Riemannian manifold `M` of positive
dimension `n`, and let `φₚ : Uₚ → M`, indexed by a finite type, be isometric Morse charts with
pairwise disjoint images, centred at all the critical points of `f`: each is a local Riemannian
isometry and open embedding from an open subset `Uₚ` of a Euclidean space `V`, in which `f ∘ φₚ`
is the quadratic model `f₀ₚ + ∑ᵢ aₚᵢ ⟨eₚᵢ, y - xₚ⟩² / 2`, with `xₚ ∈ Uₚ` and `0 < c ≤ |aₚᵢ|`, and
every critical point of `f` is a centre `φₚ xₚ`. Let `N` be the number of charts of Morse index
`#{i | aₚᵢ < 0} = k`. Then for every `ε > 0` and all large `t`:

* there is a space of smooth `k`-forms of dimension `N` on which
  `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`;
* every space of smooth `k`-forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ t c ∫_M |α|² vol` has dimension
  at most `N`.

So the largest dimension of a space of smooth `k`-forms on which the quadratic form of `Δ_t` is at
most `λ` times the squared `L²` norm is exactly `N` for every `λ` between `ε` and `t c`. The charts
need not preserve orientation. -/
theorem eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [NeZero n]
    (o : Manifold.Orientation I M (Fin n)) (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = n) {P : Type*}
    [Fintype P] {U : P → Opens V} {φ : (p : P) → U p → M}
    (hφ : ∀ p, IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ p))
    (hφ' : ∀ p, Topology.IsOpenEmbedding (φ p))
    (b : P → OrthonormalBasis ι ℝ V) {a : P → ι → ℝ} {x₀ : P → V} {f₀ : P → ℝ}
    (hx₀ : ∀ p, x₀ p ∈ U p)
    (hf : ∀ p (y : U p),
      f (φ p y) = f₀ p + diagonalQuadratic (a p) ((b p).toBasis.equivFunL ((y : V) - x₀ p)))
    {c : ℝ} (hc₀ : 0 < c) (hc : ∀ p i, c ≤ |a p i|)
    (hdisj : Pairwise fun p q ↦ Disjoint (range (φ p)) (range (φ q)))
    (hcrit : ∀ x, Manifold.mgradient I f x = 0 → ∃ p, φ p ⟨x₀ p, hx₀ p⟩ = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      (∃ W : Submodule ℝ (SmoothForm I M ℝ k),
        finrank ℝ W =
          (Finset.univ.filter fun p ↦ (Finset.univ.filter fun i ↦ a p i < 0).card = k).card ∧
        ∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
            ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
          ε * integralTopForm o (fun x ↦
            alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
              riemannianVolumeForm o x)) ∧
      ∀ W : Submodule ℝ (SmoothForm I M ℝ k),
        (∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
            ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
          t * c * integralTopForm o (fun x ↦
            alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
              riemannianVolumeForm o x)) →
        Module.rank ℝ W ≤
          (Finset.univ.filter fun p ↦ (Finset.univ.filter fun i ↦ a p i < 0).card = k).card := by
  -- Replace the charts by orientation-preserving ones with the same centres and models.
  let oV : Orientation ℝ V (Fin n) := (Module.finBasisOfFinrankEq ℝ V Fact.out).orientation
  choose U' φ' hx₀' hφ₁ hφ₁' ho₁ hf₁ hr₁ hc₁ using fun p ↦
    (hφ p).exists_isOrientationPreservingAt (hφ' p) o oV (b p) (hx₀ p) (hf p)
  have hdisj' : Pairwise fun p q ↦ Disjoint (range (φ' p)) (range (φ' q)) :=
    fun p q hpq ↦ (hdisj hpq).mono (hr₁ p) (hr₁ q)
  -- A partition by squares adapted to the new charts, which still contain the critical points.
  obtain ⟨J, K, C, hJK, hC, hJ, hK⟩ := exists_sum_sq_add_sq_eq_one_of_forall_mgradient_eq_zero f
    (fun p ↦ (hφ₁' p).isOpen_range) fun x hx ↦ by
      obtain ⟨p, rfl⟩ := hcrit x hx
      exact ⟨p, hc₁ p ▸ mem_range_self _⟩
  filter_upwards [eventually_exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le o oV
      f hkl hφ₁ hφ₁' ho₁ b hx₀' hf₁ (fun p i ↦ (abs_pos.1 (hc₀.trans_le (hc p i)))) hdisj' hε,
    eventually_forall_rank_le_of_integralTopForm_inner_wittenLaplacian_le o oV f hkl
      (K := fun _ : Unit ↦ K) (fun x ↦ by simpa using hJK x) (fun x ↦ by simpa using hC x) hφ₁
      hφ₁' ho₁ b hf₁ hc₀ hc hJ (fun _ ↦ (isClosed_tsupport _).isCompact) (fun _ ↦ hK)]
    with t hlow hup
  obtain ⟨W, -, hW, hWε⟩ := hlow
  refine ⟨⟨W, hW, hWε⟩, fun W hW ↦ hup W ?_ hW⟩
  simp [compactlySupportedForms_eq_top]

end IsometricChart

section MorseIndex

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

/-- Counting the critical points of Morse index `k` through any function `g` that agrees with the
Morse index: the number of critical points `x` with `g x = k` is the number of critical points of
index `k`. -/
private theorem card_filter_eq_ncard_manifoldMorseIndex_eq {f : M → ℝ}
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] {g : criticalPoints 𝓘(ℝ, E) f → ℕ}
    (hg : ∀ x, g x = manifoldMorseIndex 𝓘(ℝ, E) f x) (k : ℕ) :
    (Finset.univ.filter fun x ↦ g x = k).card =
      {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = k}.ncard := by
  simp_rw [hg]
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  simp [and_comm]

end MorseIndex

section MorseChart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {k l : ℕ}

/-- **As many low-energy forms of the Witten Laplacian as critical points of Morse index `k`.**
Let `f` be a smooth function with finitely many critical points on a compact, oriented, Hausdorff
Riemannian manifold `M` of positive dimension, modelled on `E`. Suppose that the metric is
Euclidean near the critical points: each critical point `x` has a Morse chart `φₓ`
(`TauCeti.MorseChart`), in which `f = f x + ∑ᵢ wᵢ yᵢ² / 2` with `wᵢ = ±1`, whose Euclidean chart
(`TauCeti.MorseBottChart.euclideanChart`) in the coordinates
`TauCeti.MorseBottChart.euclideanCoord` is a local Riemannian isometry, and the images of these
charts are pairwise disjoint. Let `N` be the number of critical points of `f` of Morse index `k`
(`TauCeti.manifoldMorseIndex`). Then for every `ε > 0` and all large `t`:

* there is a space of smooth `k`-forms of dimension `N` on which
  `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`;
* every space of smooth `k`-forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ t ∫_M |α|² vol` has dimension at
  most `N`.

Such a metric and such charts exist for every function with nondegenerate critical points
(`IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart`). For the
self-adjoint Witten Laplacian on `L²` forms, the min-max principle turns this into the statement
that `Δ_t` has exactly `N` eigenvalues, counted with multiplicity, in `[0, ε]` and none in
`(ε, t]`, in degree `k`
(`TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`).
-/
theorem eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian [T2Space M]
    [CompactSpace M] [NeZero (finrank ℝ E)] (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hkl : k + l = finrank ℝ E)
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, E) f, MorseChart E f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
      (range ((φ y).euclideanChart (φ y).euclideanCoord)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      (∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℝ k),
        finrank ℝ W = {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = k}.ncard ∧
        ∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
            ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
          ε * integralTopForm o (fun x ↦
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.val x) (α.val x) •
              riemannianVolumeForm o x)) ∧
      ∀ W : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℝ k),
        (∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
            ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
          t * integralTopForm o (fun x ↦
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.val x) (α.val x) •
              riemannianVolumeForm o x)) →
        Module.rank ℝ W ≤
          {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = k}.ncard := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) = finrank ℝ E) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := hfin.fintype
  -- The number of Euclidean charts of Morse index `k` is the number of critical points of index
  -- `k`.
  have hN : (Finset.univ.filter fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (Finset.univ.filter fun i ↦ (φ x).weight i < 0).card = k).card =
      {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = k}.ncard := by
    have hidx (x : criticalPoints 𝓘(ℝ, E) f) :
        (Finset.univ.filter fun i ↦ (φ x).weight i < 0).card = manifoldMorseIndex 𝓘(ℝ, E) f x := by
      rw [← (φ x).ncard_weight_neg, ← Set.toFinset_ofPred, Set.ncard_eq_toFinset_card']
    exact card_filter_eq_ncard_manifoldMorseIndex_eq hidx k
  have h := eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian
    o f hkl hφ (fun x ↦ (φ x).isOpenEmbedding_euclideanChart _)
    (fun _ ↦ EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ) (a := fun x ↦ (φ x).weight)
    (x₀ := fun _ ↦ 0) (f₀ := fun x ↦ f x) (fun x ↦ (φ x).zero_mem_euclideanChartDomain _)
    (fun x y ↦ by
      rw [sub_zero, (φ x).eq_quadratic_euclideanChart y]
      refine congrArg (fun z ↦ f x + diagonalQuadratic (φ x).weight z) (funext fun i ↦ ?_)
      simp only [Basis.equivFunL_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]) one_pos
    (fun x i ↦ by rcases (φ x).weight_eq_neg_one_or_eq_one i with h | h <;> simp [h]) hdisj
    (fun x hx ↦ ⟨⟨x, mem_criticalPoints.2 (Manifold.mgradient_eq_zero_iff.1 hx)⟩,
      (φ _).euclideanChart_zero _⟩) hε
  filter_upwards [h] with t ht
  simpa only [hN, mul_one] using ht

/-- **Witten's count for metrics Euclidean in normalized Morse coordinates.** Let `f` be a smooth
function with finitely many critical points on a compact, oriented, Hausdorff Riemannian manifold
`M` of positive dimension, modelled on `E`. Suppose that the metric is Euclidean in the normalized
coordinates near the critical points: each critical point `x` has a Morse chart `φₓ`
(`TauCeti.MorseChart`) in whose normalized coordinates `f = f x - |v⁻|² + |v⁺|²` and the metric is
Euclidean (`TauCeti.MorseChart.IsNormalizedEuclidean`), and the sources of these charts are
pairwise disjoint. Let `N` be the number of critical points of `f` of Morse index `k`
(`TauCeti.manifoldMorseIndex`). Then for every `ε > 0` and all large `t`:

* there is a space of smooth `k`-forms of dimension `N` on which
  `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`;
* every space of smooth `k`-forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ 2 t ∫_M |α|² vol` has dimension
  at most `N`.

In the normalized coordinates the Hessian of `f` has eigenvalues `±2`, so the gap above the
low-lying spectrum is `2 t`, twice the gap `t` of
`TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`, whose
metrics are Euclidean in the half-quadratic coordinates of the Morse charts, with Hessian
eigenvalues `±1`. Such a metric and such charts, with sources of pairwise disjoint closures,
exist for every function with nondegenerate critical points
(`IsCompact.exists_contMDiffRiemannianMetric_isNormalizedEuclidean`). -/
theorem eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian_of_normalized
    [T2Space M] [CompactSpace M] [NeZero (finrank ℝ E)]
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E))) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hkl : k + l = finrank ℝ E) (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, E) f, MorseChart E f x) (hφ : ∀ x, (φ x).IsNormalizedEuclidean)
    (hdisj : Pairwise fun x y ↦ Disjoint (φ x).toChart.source (φ y).toChart.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      (∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℝ k),
        finrank ℝ W = {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = k}.ncard ∧
        ∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
            ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
          ε * integralTopForm o (fun x ↦
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.val x) (α.val x) •
              riemannianVolumeForm o x)) ∧
      ∀ W : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℝ k),
        (∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
            ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
          2 * t * integralTopForm o (fun x ↦
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.val x) (α.val x) •
              riemannianVolumeForm o x)) →
        Module.rank ℝ W ≤
          {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = k}.ncard := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) = finrank ℝ E) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := hfin.fintype
  -- In the normalized coordinates the quadratic model has the weights `-2` on the first `λ`
  -- coordinates and `2` on the others, `λ` the Morse index.
  let a (x : criticalPoints 𝓘(ℝ, E) f) (i : Fin (finrank ℝ E)) : ℝ :=
    if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -2 else 2
  -- The number of normalized charts of Morse index `k` is the number of critical points of index
  -- `k`.
  have hN : (Finset.univ.filter fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (Finset.univ.filter fun i ↦ a x i < 0).card = k).card =
      {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = k}.ncard := by
    have hidx (x : criticalPoints 𝓘(ℝ, E) f) :
        (Finset.univ.filter fun i ↦ a x i < 0).card = manifoldMorseIndex 𝓘(ℝ, E) f x := by
      have ha : (Finset.univ.filter fun i ↦ a x i < 0) =
          Finset.univ.filter fun i : Fin (finrank ℝ E) ↦ i.val < manifoldMorseIndex 𝓘(ℝ, E) f x :=
        Finset.filter_congr fun i _ ↦ by simp only [a]; split_ifs with h <;> norm_num [h]
      rw [ha, Fin.card_filter_val_lt, min_eq_right manifoldMorseIndex_le_finrank]
    exact card_filter_eq_ncard_manifoldMorseIndex_eq hidx k
  have h := eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian
    o f hkl (fun x ↦ (φ x).isLocalRiemannianIsometry_euclideanChart_normalizedCoord_iff.2 (hφ x))
    (fun x ↦ (φ x).isOpenEmbedding_euclideanChart _)
    (fun _ ↦ EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ) (a := a)
    (x₀ := fun _ ↦ 0) (f₀ := fun x ↦ f x) (fun x ↦ (φ x).zero_mem_euclideanChartDomain _)
    (fun x v ↦ by
      rw [sub_zero, (φ x).eq_quadratic_euclideanChart_normalizedCoord v, diagonalQuadratic_apply]
      refine congrArg (f x + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [a, Basis.equivFunL_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      split_ifs <;> ring) two_pos
    (fun x i ↦ by simp only [a]; split_ifs <;> norm_num)
    (fun x y hxy ↦ by
      simpa only [MorseBottChart.range_euclideanChart] using hdisj hxy)
    (fun x hx ↦ ⟨⟨x, mem_criticalPoints.2 (Manifold.mgradient_eq_zero_iff.1 hx)⟩,
      (φ _).euclideanChart_zero _⟩) hε
  filter_upwards [h] with t ht
  simpa only [hN, mul_comm t 2] using ht

end MorseChart

end TauCeti
