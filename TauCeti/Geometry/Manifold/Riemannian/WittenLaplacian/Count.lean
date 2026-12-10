/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.IsometricChart
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.LowEnergy
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Quasimode
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean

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
  (`TauCeti.IsLocalRiemannianIsometry.exists_isOrientationPreservingAt`). Orientation preservation
  and reversal are open conditions, so `φ` does one of them on a ball about `x₀`; in the second case
  it is precomposed with the reflection of `V` about `x₀` in the hyperplane orthogonal to one of the
  basis vectors, which leaves the diagonal quadratic model unchanged.
* **The count for isometric Morse charts.** On a closed manifold, for isometric Morse charts with
  disjoint images centred at all the critical points of `f`, the partition by squares of
  `TauCeti.exists_sum_sq_add_sq_eq_one_of_forall_mgradient_eq_zero` gives the upper bound, and so
  for every `ε > 0` and all large `t` the largest dimension of a space of smooth `k`-forms on which
  the quadratic form of `Δ_t` is at most `λ` times the squared `L²` norm is `N`, for every
  `ε ≤ λ ≤ t c`
  (`TauCeti.eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian`).
* **The count for Morse charts.** When the Euclidean charts of Morse charts
  (`TauCeti.MorseBottChart.euclideanChart`) at the critical points are local Riemannian isometries
  with disjoint images, their weights are `±1` and their numbers of negative weights are the Morse
  indices, so `N` is the number of critical points of `f` of Morse index `k`
  (`TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`).

For a self-adjoint realization of `Δ_t` whose quadratic form is the closure of this one, the
min-max principle turns the count into the statement that `Δ_t` has exactly `N` eigenvalues in
`[0, ε]` and none in `(ε, t c]` in degree `k`, counted with multiplicity.

## Main results

* `TauCeti.IsLocalRiemannianIsometry.exists_isOrientationPreservingAt`: an orientation-preserving
  isometric Morse chart with the same centre and quadratic model inside a given one.
* `TauCeti.eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian`: the low-energy count
  on a closed manifold by the isometric Morse charts of index `k`.
* `TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`: the
  low-energy count on a closed manifold by the critical points of Morse index `k`.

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

/-- The reflection `A` of `V` about `x₀` in the hyperplane orthogonal to a vector `eᵢ₀` of an
orthonormal basis `(eᵢ)` fixes `x₀`, leaves the quadratic model `∑ᵢ aᵢ ⟨eᵢ, y - x₀⟩² / 2`
unchanged, since it only changes the sign of `⟨eᵢ₀, y - x₀⟩`, and has determinant `-1`. -/
private theorem exists_affineIsometryEquiv_det_fderiv_neg (b : OrthonormalBasis ι ℝ V) (i₀ : ι)
    (a : ι → ℝ) (x₀ : V) :
    ∃ A : V ≃ᵃⁱ[ℝ] V, A x₀ = x₀ ∧
      (∀ y, diagonalQuadratic a (b.toBasis.equivFunL (A y - x₀)) =
        diagonalQuadratic a (b.toBasis.equivFunL (y - x₀))) ∧
      ∀ y, (fderiv ℝ A y).det < 0 := by
  set ρ := (ℝ ∙ b i₀)ᗮ.reflection
  let A : V ≃ᵃⁱ[ℝ] V :=
    ρ.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ V (x₀ - ρ x₀))
  have hA (y : V) : A y = (x₀ - ρ x₀) + ρ y := rfl
  have hAsub (y : V) : A y - x₀ = ρ (y - x₀) := by
    rw [hA, map_sub]
    abel
  -- The reflection changes the sign of the coordinate `i₀` only.
  have hρ (w : V) (i : ι) :
      (b.toBasis.equivFunL (ρ w) i) ^ 2 = (b.toBasis.equivFunL w i) ^ 2 := by
    simp only [Basis.equivFunL_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    by_cases hi : i = i₀
    · subst hi
      rw [inner_reflection_orthogonal_singleton, neg_sq]
    · rw [← ρ.inner_map_map, Submodule.reflection_reflection,
        reflection_orthogonal_singleton_eq_self_iff.2 (b.orthonormal.2 (Ne.symm hi))]
  refine ⟨A, by simp [hA], fun y ↦ by simp only [diagonalQuadratic_apply, hAsub, hρ], fun y ↦ ?_⟩
  -- The derivative of `A` is the reflection, of determinant `-1`.
  have hAd : HasFDerivAt A (ρ.toContinuousLinearEquiv : V →L[ℝ] V) y := by
    have : (A : V → V) = fun z ↦ (x₀ - ρ x₀) + ρ z := funext hA
    rw [this]
    exact ρ.toContinuousLinearEquiv.hasFDerivAt.const_add _
  have hρL : ((ρ.toContinuousLinearEquiv : V →L[ℝ] V) : V →ₗ[ℝ] V) = ρ.toLinearEquiv :=
    LinearMap.ext fun _ ↦ rfl
  rw [hAd.fderiv, ContinuousLinearMap.det, hρL, ← LinearEquiv.coe_det,
    linearEquiv_det_reflection_orthogonal_singleton (b.orthonormal.ne_zero i₀)]
  norm_num

namespace IsLocalRiemannianIsometry

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
/-- Precomposing a chart `φ : U → M` with an affine isometry `A` of `V` fixing `x₀` and preserving
the quadratic model about `x₀`, restricted to a ball `B` about `x₀` inside `U`, gives a chart
`φ ∘ R : B → M` with the same properties and the same quadratic model. -/
private theorem exists_comp_affineIsometryEquiv {g : M → ℝ} {U : Opens V} {φ : U → M}
    (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ) (hφ' : Topology.IsOpenEmbedding φ)
    (b : OrthonormalBasis ι ℝ V) {a : ι → ℝ} {x₀ : V} {f₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hf : ∀ y : U, g (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀)))
    (A : V ≃ᵃⁱ[ℝ] V) (hA : A x₀ = x₀)
    (hAQ : ∀ y, diagonalQuadratic a (b.toBasis.equivFunL (A y - x₀)) =
      diagonalQuadratic a (b.toBasis.equivFunL (y - x₀)))
    {r : ℝ} (hr : 0 < r) (hrU : Metric.ball x₀ r ⊆ U) :
    ∃ R : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens V) → U,
      Subtype.val ∘ R = A ∘ Subtype.val ∧ (∀ y, (R y : V) ∈ Metric.ball x₀ r) ∧
      IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ ∘ R) ∧ Topology.IsOpenEmbedding (φ ∘ R) ∧
      (∀ y, g ((φ ∘ R) y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀))) ∧
      range (φ ∘ R) ⊆ range φ ∧ (φ ∘ R) ⟨x₀, Metric.mem_ball_self hr⟩ = φ ⟨x₀, hx₀⟩ := by
  set B : Opens V := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hAB (y : B) : A y ∈ Metric.ball x₀ r := by
    have hy : dist (y : V) x₀ < r := y.property
    calc dist (A y) x₀ = dist (A y) (A x₀) := by rw [hA]
      _ = dist (y : V) x₀ := A.dist_map _ _
      _ < r := hy
  let R : B → U := fun y ↦ ⟨A y, hrU (hAB y)⟩
  have hcomp : Subtype.val ∘ R = A ∘ Subtype.val := rfl
  have hAloc : IsLocalRiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val ∘ R) := by
    simpa only [hcomp, AffineIsometryEquiv.coe_toRiemannianIsometry] using
      A.toRiemannianIsometry.isLocalRiemannianIsometry.comp
        (IsLocalRiemannianIsometry.subtype_val B)
  have hR : IsLocalRiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, V) R :=
    hAloc.of_comp_left (IsLocalRiemannianIsometry.subtype_val U)
      ((ContMDiff.subtypeVal_comp_iff U R).1 hAloc.contMDiff)
  have hRe : Topology.IsOpenEmbedding R :=
    Topology.IsOpenEmbedding.of_comp R U.isOpen.isOpenEmbedding_subtypeVal
      (hcomp ▸ A.toHomeomorph.isOpenEmbedding.comp B.isOpen.isOpenEmbedding_subtypeVal)
  refine ⟨R, hcomp, hAB, hφ.comp hR, hφ'.comp hRe, fun y ↦ ?_, range_comp_subset_range R φ, ?_⟩
  · rw [Function.comp_apply, hf]
    exact congrArg (f₀ + ·) (hAQ y)
  · exact congrArg φ (Subtype.ext hA)

variable [NeZero n]

/-- **An orientation-preserving isometric Morse chart inside a given one.** Let `φ : U → M` be a
local Riemannian isometry and open embedding from an open subset `U` of a Euclidean space `V` of
positive dimension `n`, in which `g ∘ φ` is the quadratic model
`f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - x₀⟩² / 2` for an orthonormal basis `(eᵢ)` of `V`, with `x₀ ∈ U`. Then, for
any orientations of `M` and `V`, there is such a chart `φ' : U' → M` with the same quadratic model,
centred at the same point `x₀ ∈ U'` with `φ' x₀ = φ x₀` and image inside that of `φ`, which
preserves orientation at every point. It is the restriction of `φ` to a ball about `x₀`, after the
reflection of `V` about `x₀` in the hyperplane orthogonal to a basis vector `eᵢ₀` if `φ` reverses
orientation at `x₀`; the quadratic model is invariant under this reflection. -/
theorem exists_isOrientationPreservingAt {g : M → ℝ} {U : Opens V} {φ : U → M}
    (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ) (hφ' : Topology.IsOpenEmbedding φ)
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (b : OrthonormalBasis ι ℝ V) {a : ι → ℝ} {x₀ : V} {f₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hf : ∀ y : U, g (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀))) :
    ∃ (U' : Opens V) (φ' : U' → M) (hx₀' : x₀ ∈ U'), IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ' ∧
      Topology.IsOpenEmbedding φ' ∧
      (∀ y, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U')
          |>.IsOrientationPreservingAt o φ' y) ∧
      (∀ y : U', g (φ' y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀))) ∧
      range φ' ⊆ range φ ∧ φ' ⟨x₀, hx₀'⟩ = φ ⟨x₀, hx₀⟩ := by
  classical
  set oV' := Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
    ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)
  -- A neighbourhood of `x₀` in `U` contains a ball about `x₀`.
  have hball {P : U → Prop} (hP : ∀ᶠ y in 𝓝 (⟨x₀, hx₀⟩ : U), P y) :
      ∃ r > 0, ∃ hrU : Metric.ball x₀ r ⊆ U, ∀ y (hy : y ∈ Metric.ball x₀ r), P ⟨y, hrU hy⟩ := by
    rw [nhds_subtype, Filter.eventually_comap] at hP
    obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff_ball.1 (hP.and (U.isOpen.mem_nhds hx₀))
    exact ⟨r, hr, fun y hy ↦ (hrP y hy).2, fun y hy ↦ (hrP y hy).1 _ rfl⟩
  have hφc (y : U) : ContMDiffAt 𝓘(ℝ, V) I 1 φ y := (hφ.contMDiff y).of_le (by simp)
  obtain ⟨e, he⟩ := hφ.isInvertible_mfderiv ⟨x₀, hx₀⟩
  rcases Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
    (oV'.restrict U) o φ _ e he with h | h
  · -- If `φ` preserves orientation at `x₀`, restrict it to a ball on which it preserves
    -- orientation.
    obtain ⟨r, hr, hrU, hrP⟩ :=
      hball (Manifold.Orientation.eventually_isOrientationPreservingAt (hφc _) h)
    obtain ⟨R, hcomp, hRB, hRφ, hRφ', hRf, hRr, hRx⟩ := exists_comp_affineIsometryEquiv hφ hφ' b
      hx₀ hf (AffineIsometryEquiv.refl ℝ V) rfl (fun _ ↦ rfl) hr hrU
    refine ⟨_, φ ∘ R, Metric.mem_ball_self hr, hRφ, hRφ', fun y ↦ ?_, hRf, hRr, hRx⟩
    have hR := (Manifold.Orientation.isOrientationPreservingAt_restrict_iff_of_comp_eq hcomp oV'
      oV' y).2 (by simp)
    exact (hrP _ (hRB y)).comp hR
  · -- If `φ` reverses orientation at `x₀`, precompose it with a reflection `A` of `V` about `x₀`,
    -- on a ball on which `φ` reverses orientation.
    obtain ⟨r, hr, hrU, hrP⟩ :=
      hball (Manifold.Orientation.eventually_isOrientationReversingAt (hφc _) h)
    have hι : Nonempty ι := by
      rw [← Fintype.card_pos_iff, ← finrank_eq_card_basis b.toBasis, (Fact.out : finrank ℝ V = n)]
      exact Nat.pos_of_ne_zero (NeZero.ne n)
    obtain ⟨A, hA, hAQ, hdet⟩ := exists_affineIsometryEquiv_det_fderiv_neg b hι.some a x₀
    obtain ⟨R, hcomp, hRB, hRφ, hRφ', hRf, hRr, hRx⟩ := exists_comp_affineIsometryEquiv hφ hφ' b
      hx₀ hf A hA hAQ hr hrU
    refine ⟨_, φ ∘ R, Metric.mem_ball_self hr, hRφ, hRφ', fun y ↦ ?_, hRf, hRr, hRx⟩
    have hR := (Manifold.Orientation.isOrientationReversingAt_restrict_iff_of_comp_eq hcomp oV'
      oV' y).2 (Manifold.Orientation.isOrientationReversingAt_of_det_fderiv_neg oV' (hdet y))
    exact (hrP _ (hRB y)).comp hR

end IsLocalRiemannianIsometry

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
(`TauCeti.MorseBottChart.euclideanChart`) is a local Riemannian isometry, and the images of these
charts are pairwise disjoint. Let `N` be the number of critical points of `f` of Morse index `k`
(`TauCeti.manifoldMorseIndex`). Then for every `ε > 0` and all large `t`:

* there is a space of smooth `k`-forms of dimension `N` on which
  `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`;
* every space of smooth `k`-forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ t ∫_M |α|² vol` has dimension at
  most `N`.

Such a metric and such charts exist for every function with nondegenerate critical points
(`IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart`). For a
self-adjoint realization of `Δ_t` whose quadratic form is the closure of this one, the min-max
principle turns this into the statement that `Δ_t` has exactly `N` eigenvalues, counted with
multiplicity, in `[0, ε]` and none in `(ε, t]`, in degree `k`. -/
theorem eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian [T2Space M]
    [CompactSpace M] [NeZero (finrank ℝ E)] (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hkl : k + l = finrank ℝ E)
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, E) f, MorseChart E f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E)
      (φ x).euclideanChart)
    (hdisj : Pairwise fun x y ↦ Disjoint (range (φ x).euclideanChart) (range (φ y).euclideanChart))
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
    simp_rw [hidx]
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp [and_comm]
  have h := eventually_exists_finrank_eq_and_forall_rank_le_wittenLaplacian
    o f hkl hφ (fun x ↦ (φ x).isOpenEmbedding_euclideanChart)
    (fun _ ↦ EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ) (a := fun x ↦ (φ x).weight)
    (x₀ := fun _ ↦ 0) (f₀ := fun x ↦ f x) (fun x ↦ (φ x).zero_mem_euclideanChartDomain)
    (fun x y ↦ by
      rw [sub_zero, (φ x).eq_quadratic_euclideanChart y]
      refine congrArg (fun z ↦ f x + diagonalQuadratic (φ x).weight z) (funext fun i ↦ ?_)
      simp only [Basis.equivFunL_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]) one_pos
    (fun x i ↦ by rcases (φ x).weight_eq_neg_one_or_eq_one i with h | h <;> simp [h]) hdisj
    (fun x hx ↦ ⟨⟨x, mem_criticalPoints.2 (Manifold.mgradient_eq_zero_iff.1 hx)⟩,
      (φ _).euclideanChart_zero⟩) hε
  filter_upwards [h] with t ht
  simpa only [hN, mul_one] using ht

end MorseChart

end TauCeti
