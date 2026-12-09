/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.HarmonicOscillator
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Localization
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Noncritical
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# The linear-in-`t` gap of the Witten Laplacian in isometric Morse charts

Let `f` be a smooth function on an oriented Riemannian manifold `M` of dimension `n`, and
`Δ_t = Δ + t K_f + t² |df|²` its Witten Laplacian (`TauCeti.wittenLaplacian`). Witten's analytic
proof of the Morse inequalities rests on a lower bound for the quadratic form of `Δ_t` which is
linear in `t`. When the metric is Euclidean near each critical point of `f` and `f` is a
nondegenerate quadratic form in an isometric chart there, then in a degree `k` which is not the
Morse index of any critical point,

`(2 t c - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`

for all compactly supported smooth `k`-forms `α` and all large `t`, where `c` bounds the moduli of
the Hessian eigenvalues from below and `C` does not depend on `t`. This file proves this bound for
a partition by squares adapted to such charts, given as a hypothesis, and on a closed manifold
constructs that partition, so that the bound holds whenever the critical points lie in such charts.

An *isometric Morse chart* is an orientation-preserving local Riemannian isometry `φ : U → M`
which is an open embedding, from an open subset `U` of a Euclidean space `V` with its standard
metric, in which `f ∘ φ` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` for an orthonormal
basis `(eᵢ)` of `V`.

* A form `α` on `M` with compact support in the image of such a chart obeys the harmonic-oscillator
  bound `2 t c ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol` for `t ≥ 0`, if `k` is not the Morse index
  `#{i | aᵢ < 0}` of the model and `c ≤ |aᵢ|` for every `i`
  (`IsLocalRiemannianIsometry.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`
  in the `TauCeti` namespace).
  Its pullback to `U` extends by zero to `V`
  (`TauCeti.compactlySupportedForms.exists_mpullback_subtypeVal_eq`), the quadratic form of `Δ_t`
  is transported along `φ` and along the inclusion of `U` in `V`
  (`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback`), and on
  `V` the harmonic-oscillator gap
  (`OrthonormalBasis.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model`)
  applies.
* Given a partition by squares `∑ₚ Jₚ² + ∑_q K_q² = 1` with bounded potential
  `∑ₚ |grad Jₚ|² + ∑_q |grad K_q|² ≤ C`, where each `Jₚ` is supported in the image of an
  isometric Morse chart and each `K_q` is compactly supported away from the critical points of `f`,
  the gap above holds for all large `t`
  (`TauCeti.eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`). The
  chart pieces are estimated by the previous bound, the pieces `K_q` by the potential `t² |df|²`
  (`TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`), which beats
  `2 t c` for large `t`, and the IMS localization formula reassembles them
  (`TauCeti.sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`).
* On a closed manifold whose critical points lie in the images of finitely many isometric Morse
  charts, a smooth partition of unity subordinate to the chart images and to the open set where
  `grad f ≠ 0` gives such a partition by squares, through its normalized square roots
  (`SmoothPartitionOfUnity.sqrtNormalized`), and the potential is bounded by compactness. The gap
  then holds with no partition supplied
  (`TauCeti.exists_eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`).
  When `c > 0` it forces `Δ_t` to have no nonzero harmonic `k`-forms for large `t`
  (`TauCeti.eventually_ker_wittenLaplacian_eq_bot`).

## Main results

* `two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian` (in the
  `TauCeti.IsLocalRiemannianIsometry` namespace): the harmonic-oscillator gap for forms supported in
  an isometric Morse chart.
* `TauCeti.eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: the
  linear-in-`t` gap of the Witten Laplacian in a degree which is not the Morse index of any chart.
* `TauCeti.exists_eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`:
  the same gap on a closed manifold, without a supplied partition by squares.
* `TauCeti.eventually_ker_wittenLaplacian_eq_bot`: on a closed manifold, the Witten Laplacian has
  no nonzero harmonic forms for large `t` in a degree which is not a Morse index.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Filter Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k l : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace IsLocalRiemannianIsometry

/-- **The harmonic-oscillator gap in an isometric Morse chart.** Let `φ : U → M` be an
orientation-preserving local Riemannian isometry which is an open embedding, from an open subset
`U` of a Euclidean space `V` (with its standard metric and the constant orientation `oV`), in
which `f ∘ φ` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` in an orthonormal basis `(eᵢ)`
of `V`, with `c ≤ |aᵢ|` for every `i`. If the degree `k` is not the Morse index `#{i | aᵢ < 0}` of
the model and `t ≥ 0`, then every smooth `k`-form `α` on `M` with compact support in the image of
`φ` satisfies `2 t c ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`. -/
theorem two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (hφ' : Topology.IsOpenEmbedding φ) (o : Manifold.Orientation I M (Fin n))
    (oV : Orientation ℝ V (Fin n))
    (ho : ∀ x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U)
        |>.IsOrientationPreservingAt o φ x)
    (b : OrthonormalBasis ι ℝ V) {f : C^∞⟮I, M; ℝ⟯} {a : ι → ℝ} {p : V} {f₀ : ℝ}
    (hf : ∀ y : U, f (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - p)))
    {t c : ℝ} (ht : 0 ≤ t) (hc : ∀ i, c ≤ |a i|) (hkl : k + l = n)
    (hk : (Finset.univ.filter fun i ↦ a i < 0).card ≠ k) {α : SmoothForm I M ℝ k}
    (hαc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val))
    (hαφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ range φ) :
    2 * t * c * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  set oV' := Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
    ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)
  -- The pullback of `α` to `U` is compactly supported.
  have hγ : SmoothForm.mpullback φ hφ.contMDiff α ∈ compactlySupportedForms 𝓘(ℝ, V) U k := by
    rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
    exact (hφ'.isInducing.isCompact_preimage_iff hαφ |>.2 hαc).of_isClosed_subset
      (isClosed_tsupport _) (RoughForm.tsupport_mpullback_subset_preimage hφ'.continuous _)
  -- It is the restriction of a compactly supported form `β` on `V`, supported in `U`.
  obtain ⟨β, hβ, hβU, hβγ⟩ := compactlySupportedForms.exists_mpullback_subtypeVal_eq U hγ
  -- The quadratic model, as a smooth function on `V`; `f ∘ φ` is its restriction to `U`.
  let g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)),
    (contDiff_const.add ((contDiff_diagonalQuadratic a).comp
      (b.toBasis.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff⟩
  have hfg : f.comp ⟨φ, hφ.contMDiff⟩ = g.comp ⟨Subtype.val, contMDiff_subtypeVal⟩ := by
    ext y
    exact hf y
  have hgβ := b.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model oV
    (f := g) (p := p) (f₀ := f₀) ht hc hkl hk hβ fun _ _ ↦ EventuallyEq.rfl
  -- The top forms `⟨A, α⟩ vol` on `M` are supported in the image of `φ`.
  have hsupp (A : RoughForm I M ℝ k) :
      _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (fun x ↦
        alternatingFormInner (TangentSpace I x) k (A x) (α.val x) • riemannianVolumeForm o x) ⊆
        range φ := by
    simp_rw [alternatingFormInner_comm (A _)]
    exact (RoughForm.tsupport_inner_smul_riemannianVolumeForm_subset o α.val A).trans hαφ
  -- The top forms `⟨A, β⟩ vol` on `V` are supported in `U`.
  have hsuppβ (A : RoughForm 𝓘(ℝ, V) V ℝ k) :
      _root_.tsupport (α := V [⋀^Fin n]→L[ℝ] ℝ) (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (A x) (β.val x) •
          riemannianVolumeForm oV' x) ⊆ range (Subtype.val : U → V) := by
    simp_rw [alternatingFormInner_comm (A _)]
    exact (RoughForm.tsupport_inner_smul_riemannianVolumeForm_subset oV' β.val A).trans
      fun x hx ↦ ⟨⟨x, hβU hx⟩, rfl⟩
  have hι := IsLocalRiemannianIsometry.subtype_val (I := 𝓘(ℝ, V)) U
  have hιo := oV'.isOrientationPreservingAt_restrict U
  -- Transport both integrals from `M` to `U` along `φ`, and then from `U` to `V`.
  rw [← hφ.integralTopForm_inner_wittenLaplacian_mpullback hφ' ho f t hkl (hsupp _),
    ← hφ.integralTopForm_inner_mpullback hφ' ho (hsupp _), hfg,
    ← SmoothForm.coe_mpullback φ hφ.contMDiff α, ← hβγ,
    hι.integralTopForm_inner_wittenLaplacian_mpullback U.isOpenEmbedding' hιo g t hkl (hsuppβ _),
    SmoothForm.coe_mpullback, hι.integralTopForm_inner_mpullback U.isOpenEmbedding' hιo (hsuppβ _)]
  exact hgβ

end IsLocalRiemannianIsometry

/-- **The linear-in-`t` gap of the Witten Laplacian.** Let `f` be a smooth function on an oriented,
Hausdorff, σ-compact, boundaryless Riemannian manifold `M` of positive dimension `n`, and let `Jₚ`,
`K_q` be smooth functions indexed by finite types, forming a partition by squares,
`∑ₚ Jₚ² + ∑_q K_q² = 1`, with potential `∑ₚ |grad Jₚ|² + ∑_q |grad K_q|² ≤ C`. Suppose that

* each `Jₚ` is supported in the image of an isometric Morse chart `φₚ : Uₚ → M`: an
  orientation-preserving local Riemannian isometry and open embedding from an open subset `Uₚ` of a
  Euclidean space `V`, in which `f ∘ φₚ` is the quadratic model
  `f₀ₚ + ∑ᵢ aₚᵢ ⟨eₚᵢ, y - pₚ⟩² / 2`, with `c ≤ |aₚᵢ|` and Morse index `#{i | aₚᵢ < 0} ≠ k`;
* each `K_q` is compactly supported away from the critical points of `f`.

Then for all large `t`, every compactly supported smooth `k`-form `α` satisfies

`(2 t c - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`. -/
theorem eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian
    [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [NeZero n]
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = n) {P Q : Type*} [Fintype P] [Fintype Q]
    {J : P → C^∞⟮I, M; ℝ⟯} {K : Q → C^∞⟮I, M; ℝ⟯}
    (hJK : ∀ x, ∑ p, J p x ^ 2 + ∑ q, K q x ^ 2 = 1) {C : ℝ}
    (hC : ∀ x, ∑ p, ‖Manifold.mgradient I (J p) x‖ ^ 2 +
      ∑ q, ‖Manifold.mgradient I (K q) x‖ ^ 2 ≤ C)
    {U : P → Opens V} {φ : (p : P) → U p → M}
    (hφ : ∀ p, IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ p))
    (hφ' : ∀ p, Topology.IsOpenEmbedding (φ p))
    (ho : ∀ p x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict (U p))
        |>.IsOrientationPreservingAt o (φ p) x)
    (b : P → OrthonormalBasis ι ℝ V) {a : P → ι → ℝ} {x₀ : P → V} {f₀ : P → ℝ}
    (hf : ∀ p (y : U p),
      f (φ p y) = f₀ p + diagonalQuadratic (a p) ((b p).toBasis.equivFunL ((y : V) - x₀ p)))
    {c : ℝ} (hc : ∀ p i, c ≤ |a p i|)
    (hk : ∀ p, (Finset.univ.filter fun i ↦ a p i < 0).card ≠ k)
    (hJφ : ∀ p, _root_.tsupport (J p) ⊆ range (φ p))
    (hKc : ∀ q, IsCompact (_root_.tsupport (K q)))
    (hKf : ∀ q, ∀ x ∈ _root_.tsupport (K q), Manifold.mgradient I f x ≠ 0) :
    ∀ᶠ t in atTop, ∀ α ∈ compactlySupportedForms I M k,
      (2 * t * c - C) * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- On the compact support of `K_q`, `|grad f|²` is bounded below by some `c_q > 0`.
  have hpos (q : Q) : ∃ c' > 0, ∀ x ∈ _root_.tsupport (K q),
      c' ≤ ‖Manifold.mgradient I f x‖ ^ 2 :=
    (hKc q).exists_forall_le'
      (Manifold.continuous_norm_sq_mgradient (f.contMDiff.of_le (by simp))).continuousOn
      fun x hx ↦ by positivity [hKf q x hx]
  choose c' hc' hc'K using hpos
  -- Away from the critical points, the quadratic form of `Δ_t` grows like `t² c_q`.
  have hnc (q : Q) := exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian o f hkl
    (hKc q) (hc'K q)
  choose C' _ hC'K using hnc
  -- For large `t`, `t² c_q - |t| C_q ≥ 2 t c` for every `q`.
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.2 fun q ↦ eventually_ge_atTop ((2 * c + C' q) / c' q)] with t ht htq α hα
  refine sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian (J := Sum.elim J K) o f
    t (by simpa using hJK) (by simpa using hC) hkl (fun i β hβc hβJ ↦ ?_) hα
  rcases i with p | q
  · -- A piece in an isometric Morse chart: the harmonic-oscillator gap.
    exact (hφ p).two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian (hφ' p) o oV
      (ho p) (b p) (hf p) ht (hc p) hkl (hk p) hβc (hβJ.trans (hJφ p))
  · -- A piece away from the critical points: the potential `t² |df|²` dominates.
    refine le_trans ?_ (hC'K q t β hβJ)
    have hN : 0 ≤ integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) • riemannianVolumeForm o x) :=
      integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦
        alternatingFormInner_self_nonneg _
    have hqt := (div_le_iff₀ (hc' q)).1 (htq q)
    refine mul_le_mul_of_nonneg_right ?_ hN
    rw [abs_of_nonneg ht]
    nlinarith

/-- **The linear-in-`t` gap of the Witten Laplacian on a closed manifold.** Let `f` be a smooth
function on a compact, oriented, Hausdorff, boundaryless Riemannian manifold `M` of positive
dimension `n`. Suppose that every critical point of `f` lies in the image of one of finitely many
isometric Morse charts `φₚ : Uₚ → M`: orientation-preserving local Riemannian isometries and open
embeddings from open subsets `Uₚ` of a Euclidean space `V`, in which `f ∘ φₚ` is the quadratic
model `f₀ₚ + ∑ᵢ aₚᵢ ⟨eₚᵢ, y - pₚ⟩² / 2`, with `c ≤ |aₚᵢ|` and Morse index `#{i | aₚᵢ < 0} ≠ k`.
Then there is a constant `C` such that for all large `t`, every smooth `k`-form `α` satisfies

`(2 t c - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`. -/
theorem exists_eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [NeZero n]
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = n) {P : Type*} [Finite P]
    {U : P → Opens V} {φ : (p : P) → U p → M}
    (hφ : ∀ p, IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ p))
    (hφ' : ∀ p, Topology.IsOpenEmbedding (φ p))
    (ho : ∀ p x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict (U p))
        |>.IsOrientationPreservingAt o (φ p) x)
    (b : P → OrthonormalBasis ι ℝ V) {a : P → ι → ℝ} {x₀ : P → V} {f₀ : P → ℝ}
    (hf : ∀ p (y : U p),
      f (φ p y) = f₀ p + diagonalQuadratic (a p) ((b p).toBasis.equivFunL ((y : V) - x₀ p)))
    {c : ℝ} (hc : ∀ p i, c ≤ |a p i|)
    (hk : ∀ p, (Finset.univ.filter fun i ↦ a p i < 0).card ≠ k)
    (hcrit : ∀ x, Manifold.mgradient I f x = 0 → ∃ p, x ∈ range (φ p)) :
    ∃ C, ∀ᶠ t in atTop, ∀ α : SmoothForm I M ℝ k,
      (2 * t * c - C) * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  have := Fintype.ofFinite P
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- Cover `M` by the images of the charts and the open set where `grad f ≠ 0`.
  let W : Option P → Set M := fun i ↦
    i.elim {x | ‖Manifold.mgradient I f x‖ ^ 2 ≠ 0} fun p ↦ range (φ p)
  have hWo (i : Option P) : IsOpen (W i) := by
    rcases i with _ | p
    · exact isOpen_ne_fun (Manifold.continuous_norm_sq_mgradient
        (f.contMDiff.of_le (by simp))) continuous_const
    · exact (hφ' p).isOpen_range
  have hW : (univ : Set M) ⊆ ⋃ i, W i := fun x _ ↦ by
    by_cases hx : Manifold.mgradient I f x = 0
    · obtain ⟨p, hp⟩ := hcrit x hx
      exact mem_iUnion.2 ⟨some p, hp⟩
    · exact mem_iUnion.2 ⟨none, by simpa [W] using hx⟩
  -- The normalized square roots of a subordinate partition of unity form a partition by squares.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W hWo hW
  have hJ (x : M) : ∑ p, ρ.sqrtNormalized (some p) x ^ 2 +
      ∑ _q : Unit, ρ.sqrtNormalized none x ^ 2 = 1 := by
    have := ρ.sum_sq_sqrtNormalized_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, add_comm]
    exact this
  -- On the compact manifold `M` the potential `∑ᵢ |grad Jᵢ|²` is bounded.
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_finsetSum Finset.univ fun i _ ↦
    Manifold.continuous_norm_sq_mgradient
      ((ρ.sqrtNormalized i).contMDiff.of_le (by simp)))).bddAbove
  have hC' (x : M) : ∑ p, ‖Manifold.mgradient I (ρ.sqrtNormalized (some p)) x‖ ^ 2 +
      ∑ _q : Unit, ‖Manifold.mgradient I (ρ.sqrtNormalized none) x‖ ^ 2 ≤ C := by
    have : ∑ i, ‖Manifold.mgradient I (ρ.sqrtNormalized i) x‖ ^ 2 ≤ C := hC ⟨x, rfl⟩
    rw [Fintype.sum_option] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, add_comm]
    exact this
  refine ⟨C, ?_⟩
  filter_upwards [eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian
    o oV f hkl (J := fun p ↦ ρ.sqrtNormalized (some p)) (K := fun _ : Unit ↦ ρ.sqrtNormalized none)
    hJ hC' hφ hφ' ho b hf hc hk (fun p ↦ hρ.tsupport_sqrtNormalized_subset (some p))
    (fun _ ↦ (isClosed_tsupport _).isCompact)
    (fun _ x hx ↦ by simpa [W] using hρ.tsupport_sqrtNormalized_subset none hx)]
    with t ht α
  exact ht α (by simp [compactlySupportedForms_eq_top])

/-- **No Witten-harmonic forms in a degree which is not a Morse index.** Under the hypotheses of
`TauCeti.exists_eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`
with `c > 0`, on a closed manifold, if no critical point of `f` has Morse index `k`, then for all
large `t` the only smooth `k`-form `α` with `Δ_t α = 0` is `α = 0`. -/
theorem eventually_ker_wittenLaplacian_eq_bot
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [NeZero n]
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = n) {P : Type*} [Finite P]
    {U : P → Opens V} {φ : (p : P) → U p → M}
    (hφ : ∀ p, IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ p))
    (hφ' : ∀ p, Topology.IsOpenEmbedding (φ p))
    (ho : ∀ p x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict (U p))
        |>.IsOrientationPreservingAt o (φ p) x)
    (b : P → OrthonormalBasis ι ℝ V) {a : P → ι → ℝ} {x₀ : P → V} {f₀ : P → ℝ}
    (hf : ∀ p (y : U p),
      f (φ p y) = f₀ p + diagonalQuadratic (a p) ((b p).toBasis.equivFunL ((y : V) - x₀ p)))
    {c : ℝ} (hc₀ : 0 < c) (hc : ∀ p i, c ≤ |a p i|)
    (hk : ∀ p, (Finset.univ.filter fun i ↦ a p i < 0).card ≠ k)
    (hcrit : ∀ x, Manifold.mgradient I f x = 0 → ∃ p, x ∈ range (φ p)) :
    ∀ᶠ t in atTop, LinearMap.ker (wittenLaplacian o f t hkl) = ⊥ := by
  obtain ⟨C, hC⟩ :=
    exists_eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian o oV f
      hkl hφ hφ' ho b hf hc hk hcrit
  filter_upwards [hC, eventually_gt_atTop (C / (2 * c))] with t ht htC
  refine LinearMap.ker_eq_bot'.2 fun α hα ↦ ?_
  have hαc : α ∈ compactlySupportedForms I M k := by simp [compactlySupportedForms_eq_top]
  -- `Δ_t α = 0` makes the right side of the gap vanish, while `2 t c - C > 0`.
  have hle := ht α
  simp only [hα, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, LinearMap.zero_apply,
    zero_smul] at hle
  have hpos : 0 < 2 * t * c - C := by
    rw [div_lt_iff₀ (by positivity)] at htC
    linarith
  have hN : 0 ≤ integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) :=
    integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦ alternatingFormInner_self_nonneg _
  exact (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl hαc).1
    (le_antisymm (nonpos_of_mul_nonpos_right (hle.trans_eq (integralTopForm_zero o)) hpos) hN)

end TauCeti
