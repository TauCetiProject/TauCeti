/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.Coordinates
public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.HarmonicOscillator
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Localization
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Noncritical
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# The linear-in-`t` gap of the Witten Laplacian in isometric Morse charts

Let `f` be a smooth function on an oriented Riemannian manifold `M` of dimension `n`, and
`Δ_t = Δ + t K_f + t² |df|²` its Witten Laplacian (`TauCeti.wittenLaplacian`). Witten's analytic
proof of the Morse inequalities rests on a lower bound for the quadratic form of `Δ_t` which is
linear in `t`. When the metric is Euclidean near each critical point of `f` and `f` is a
nondegenerate quadratic form in an isometric chart there, then

`(2 t c - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`

for all large `t` and all compactly supported smooth `k`-forms `α` whose pieces `Jₚ α` in the
charts of Morse index `k` are orthogonal to the ground states of the quadratic models there, where
`c` bounds the moduli of the Hessian eigenvalues from below and `C` does not depend on `t`. In a
degree `k` which is not the Morse index of any chart this holds for all compactly supported
`α`. This file proves these bounds for a partition by squares adapted to such charts, given as a
hypothesis, and on a closed manifold constructs that partition, so that the bound in a degree which
is not a Morse index holds whenever the critical points lie in such charts.

An *isometric Morse chart* is an orientation-preserving local Riemannian isometry `φ : U → M`
which is an open embedding, from an open subset `U` of a Euclidean space `V` with its standard
metric, in which `f ∘ φ` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` for an orthonormal
basis `(eᵢ)` of `V`.

* A form `α` on `M` with compact support in the image of such a chart obeys the harmonic-oscillator
  bound `2 t c ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol` for `t ≥ 0` and `c ≤ |aᵢ|`, if the pullback of
  `α` to `U` is orthogonal, in the coordinates of `(eᵢ)`, to the Gaussian ground state
  `Ψ_{0,s₀}` of the model (`TauCeti.diagonalQuadraticWittenEigenform`) in the degree of its Morse
  index `#{i | aᵢ < 0}`, that is, if their pairing `TauCeti.groundStatePairing` vanishes
  (`two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal` in the
  `TauCeti.IsLocalRiemannianIsometry` namespace). This orthogonality is automatic when `k` is not
  the Morse index (`two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian` in the
  same namespace).
  The pullback of `α` to `U` extends by zero to `V`
  (`TauCeti.compactlySupportedForms.exists_mpullback_subtypeVal_eq_mpullback`), the quadratic form
  of `Δ_t` and the squared `L²` norm are transported along `φ` and along the inclusion of `U` in
  `V` (`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback` and
  `TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_mpullback`; both
  transports are combined in
  `IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_eq_and_inner_eq_of_mpullback_eq`
  in the `TauCeti` namespace), the pairing with the ground state is transported from `U` to `V`
  (`OrthonormalBasis.integral_comap_sum_mul_alternatingFormCoeffs_mpullback_subtypeVal`), and on
  `V` the harmonic-oscillator gap above the ground state (the variant `..._of_orthogonal` of
  `OrthonormalBasis.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model`)
  applies.
* Given a partition by squares `∑ₚ Jₚ² + ∑_q K_q² = 1` with bounded potential
  `∑ₚ |grad Jₚ|² + ∑_q |grad K_q|² ≤ C`, where each `Jₚ` is supported in the image of an
  isometric Morse chart and each `K_q` is compactly supported away from the critical points of `f`,
  the gap above holds for all large `t` and every compactly supported `α` whose pieces `Jₚ α` in
  the charts of Morse index `k` are orthogonal to the ground states
  (`eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal`
  in the `TauCeti` namespace), and so for every compactly supported `α` when no chart has Morse
  index `k`
  (`TauCeti.eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`). The
  chart pieces are estimated by the previous bound, the pieces `K_q` by the potential `t² |df|²`
  (`TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`), which beats
  `2 t c` for large `t`, and the IMS localization formula reassembles them
  (`TauCeti.sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ`).
* On a closed manifold whose critical points lie in the images of finitely many isometric Morse
  charts, a smooth partition of unity subordinate to the chart images and to the open set where
  `grad f ≠ 0` gives such a partition by squares, through its normalized square roots
  (`SmoothPartitionOfUnity.sqrtNormalized`), and the potential is bounded by compactness
  (`TauCeti.exists_sum_sq_add_sq_eq_one_of_forall_mgradient_eq_zero`). In a
  degree which is not the Morse index of any chart, the gap then holds with no partition supplied
  (`TauCeti.exists_eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`).
  When `c > 0` it forces `Δ_t` to have no nonzero harmonic `k`-forms for large `t`
  (`TauCeti.eventually_ker_wittenLaplacian_eq_bot`).

## Main definitions and results

* `TauCeti.groundStatePairing`: the `L²` pairing on the domain of a chart of the pullback of a form
  with the ground state of the quadratic model (`TauCeti.groundStatePairing_eq_integral`),
  additive (`TauCeti.groundStatePairing_add`) and homogeneous (`TauCeti.groundStatePairing_smul`)
  in the form, and zero outside the degree of the Morse index
  (`TauCeti.groundStatePairing_eq_zero_of_card_ne`).
* `two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal` (in the
  `TauCeti.IsLocalRiemannianIsometry` namespace): the harmonic-oscillator gap above the ground
  state for forms supported in an isometric Morse chart, and its special case
  `two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian` in a degree which is not
  the Morse index.
* `eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal` (in
  the `TauCeti` namespace): the linear-in-`t` gap of the Witten Laplacian above the ground states
  of the charts.
* `TauCeti.eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: the
  linear-in-`t` gap of the Witten Laplacian in a degree which is not the Morse index of any chart.
* `TauCeti.exists_sum_sq_add_sq_eq_one_of_forall_mgradient_eq_zero`: on a closed manifold, a
  partition by squares with bounded potential, adapted to open sets covering the critical points.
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

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k l : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The pairing with the ground state of an isometric Morse chart -/

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The pairing with the ground state of a chart.** For a smooth map `φ : U → M` from an open
subset `U` of a Euclidean space `V`, an orthonormal basis `(eᵢ)` of `V`, and the quadratic model
`∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2`, the `L²` pairing on `U`, in the coordinates of `(eᵢ)`, of the pullback
along `φ` of a smooth `k`-form `α` on `M` with the Gaussian ground state `Ψ_{0,s₀}` of the model at
`t` (`TauCeti.diagonalQuadraticWittenEigenform`), centred at `p`, in the degree
`s₀ = {i | aᵢ < 0}` of its Morse index. -/
def groundStatePairing [MeasurableSpace V] [BorelSpace V] {U : Opens V} (φ : U → M)
    (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (b : OrthonormalBasis ι ℝ V) (a : ι → ℝ) (t : ℝ) (p : V)
    (α : SmoothForm I M ℝ k) : ℝ :=
  ∫ y : U, ∑ s, diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
      (b.toBasis.equivFunL ((y : V) - p)) s *
    b.alternatingFormCoeffs k ((SmoothForm.mpullback φ hφ α).val y) s ∂(volume.comap Subtype.val)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing with the ground state of a chart is the `L²` pairing on `U`, in the coordinates
of `(eᵢ)`, of the pullback of the form with the ground state. -/
theorem groundStatePairing_eq_integral [MeasurableSpace V] [BorelSpace V] {U : Opens V}
    (φ : U → M) (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (b : OrthonormalBasis ι ℝ V) (a : ι → ℝ) (t : ℝ)
    (p : V) (α : SmoothForm I M ℝ k) :
    groundStatePairing φ hφ b a t p α =
      ∫ y : U, ∑ s, diagonalQuadraticWittenEigenform a t 0
          (Finset.univ.filter fun i ↦ a i < 0) (b.toBasis.equivFunL ((y : V) - p)) s *
        b.alternatingFormCoeffs k ((SmoothForm.mpullback φ hφ α).val y) s
        ∂(volume.comap Subtype.val) :=
  (rfl)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing with the ground state of a chart vanishes in a degree `k` other than the Morse
index `#{i | aᵢ < 0}` of the model, in which the ground state lives. -/
theorem groundStatePairing_eq_zero_of_card_ne [MeasurableSpace V] [BorelSpace V] {U : Opens V}
    (φ : U → M) (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (b : OrthonormalBasis ι ℝ V) {a : ι → ℝ} (t : ℝ)
    (p : V) (hk : (Finset.univ.filter fun i ↦ a i < 0).card ≠ k) (α : SmoothForm I M ℝ k) :
    groundStatePairing φ hφ b a t p α = 0 := by
  rw [groundStatePairing_eq_integral]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [diagonalQuadraticWittenEigenform_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s = Finset.univ.filter fun i ↦ a i < 0
  · rw [hs]
    exact mul_eq_zero_of_right _ (b.alternatingFormCoeffs_apply_of_card_ne _ hk)
  · rw [Pi.single_eq_of_ne hs, mul_zero, zero_mul]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing with the ground state of a chart is homogeneous. -/
theorem groundStatePairing_smul [MeasurableSpace V] [BorelSpace V] {U : Opens V} (φ : U → M)
    (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (b : OrthonormalBasis ι ℝ V) (a : ι → ℝ) (t : ℝ) (p : V)
    (r : ℝ) (α : SmoothForm I M ℝ k) :
    groundStatePairing φ hφ b a t p (r • α) = r * groundStatePairing φ hφ b a t p α := by
  rw [groundStatePairing_eq_integral, groundStatePairing_eq_integral,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [map_smul, SetLike.val_smul, Pi.smul_apply, Finset.mul_sum, mul_left_comm r]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg _ (congrFun (LinearMap.map_smul _ _ _) s)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For a smooth open embedding `φ : U → M` and a compactly supported smooth form `α` supported in
the image of `φ`, the integrand of the pairing with the ground state of the chart is integrable. -/
private theorem integrable_groundStatePairing_integrand [MeasurableSpace V] [BorelSpace V]
    {U : Opens V} {φ : U → M} (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ)
    (hφ' : Topology.IsOpenEmbedding φ) (b : OrthonormalBasis ι ℝ V) {a : ι → ℝ} {t : ℝ} {p : V}
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k)
    (hαφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ range φ) :
    Integrable (fun y : U ↦ ∑ s, diagonalQuadraticWittenEigenform a t 0
      (Finset.univ.filter fun i ↦ a i < 0) (b.toBasis.equivFunL ((y : V) - p)) s *
        b.alternatingFormCoeffs k ((SmoothForm.mpullback φ hφ α).val y) s)
      (volume.comap Subtype.val) := by
  -- The pullback of `α` is the restriction of a compactly supported form on `V`.
  obtain ⟨β, hβ, -, hβγ⟩ :=
    compactlySupportedForms.exists_mpullback_subtypeVal_eq_mpullback hφ hφ' hα hαφ
  rw [← hβγ]
  exact b.integrable_comap_sum_mul_alternatingFormCoeffs_mpullback_subtypeVal
    ((contDiff_diagonalQuadraticWittenEigenform (n := 0) _ _ _ _).continuous.comp
      (b.toBasis.equivFunL.continuous.comp (continuous_id.sub continuous_const))) hβ

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing with the ground state of a chart is additive on the compactly supported smooth
forms supported in the image of a smooth open embedding `φ`. -/
theorem groundStatePairing_add [MeasurableSpace V] [BorelSpace V] {U : Opens V} {φ : U → M}
    (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hφ' : Topology.IsOpenEmbedding φ)
    (b : OrthonormalBasis ι ℝ V) (a : ι → ℝ) (t : ℝ) (p : V) {α β : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k)
    (hαφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ range φ)
    (hβ : β ∈ compactlySupportedForms I M k)
    (hβφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ range φ) :
    groundStatePairing φ hφ b a t p (α + β) =
      groundStatePairing φ hφ b a t p α + groundStatePairing φ hφ b a t p β := by
  rw [groundStatePairing_eq_integral, groundStatePairing_eq_integral,
    groundStatePairing_eq_integral,
    ← integral_add (integrable_groundStatePairing_integrand hφ hφ' b hα hαφ)
      (integrable_groundStatePairing_integrand hφ hφ' b hβ hβφ)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [map_add, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg _ (congrFun (LinearMap.map_add _ _ _) s)

/-! ### The gap in an isometric Morse chart -/

namespace IsLocalRiemannianIsometry

/-- **The harmonic-oscillator gap above the ground state in an isometric Morse chart.** Let
`φ : U → M` be an orientation-preserving local Riemannian isometry which is an open embedding, from
an open subset `U` of a Euclidean space `V` (with its standard metric and the constant orientation
`oV`), in which `f ∘ φ` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` in an orthonormal
basis `(eᵢ)` of `V`, with `c ≤ |aᵢ|` for every `i`. Let `α` be a smooth `k`-form on `M` with
compact support in the image of `φ`, whose pullback to `U` is orthogonal, in the coordinates of
`(eᵢ)`, to the Gaussian ground state `Ψ_{0,s₀}` of the model, centred at `p`, in the degree
`s₀ = {i | aᵢ < 0}` of its Morse index (`TauCeti.groundStatePairing`). Then for `t ≥ 0`,
`2 t c ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`. -/
theorem two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal
    [MeasurableSpace V] [BorelSpace V]
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (hφ' : Topology.IsOpenEmbedding φ) (o : Manifold.Orientation I M (Fin n))
    (oV : Orientation ℝ V (Fin n))
    (ho : ∀ x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U)
        |>.IsOrientationPreservingAt o φ x)
    (b : OrthonormalBasis ι ℝ V) {f : C^∞⟮I, M; ℝ⟯} {a : ι → ℝ} {p : V} {f₀ : ℝ}
    (hf : ∀ y : U, f (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - p)))
    {t c : ℝ} (ht : 0 ≤ t) (hc : ∀ i, c ≤ |a i|) (hkl : k + l = n) {α : SmoothForm I M ℝ k}
    (hαc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val))
    (hαφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ range φ)
    (horth : groundStatePairing φ hφ.contMDiff b a t p α = 0) :
    2 * t * c * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  -- The pullback of `α` to `U` is the restriction of a compactly supported form `β` on `V`,
  -- supported in `U` and orthogonal to the ground state.
  obtain ⟨β, hβ, hβU, hβγ⟩ := compactlySupportedForms.exists_mpullback_subtypeVal_eq_mpullback
    hφ.contMDiff hφ' ((mem_compactlySupportedForms I).2 hαc) hαφ
  rw [groundStatePairing_eq_integral, ← hβγ] at horth
  replace horth := (b.integral_comap_sum_mul_alternatingFormCoeffs_mpullback_subtypeVal
    (μ := volume) (fun x ↦ diagonalQuadraticWittenEigenform a t 0
      (Finset.univ.filter fun i ↦ a i < 0) (b.toBasis.equivFunL (x - p))) hβU).symm.trans horth
  -- The quadratic model, as a smooth function on `V`; `f ∘ φ` is its restriction to `U`.
  let g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)),
    (contDiff_const.add ((contDiff_diagonalQuadratic a).comp
      (b.toBasis.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff⟩
  -- Transport both integrals from `M` to `V`.
  obtain ⟨hE, hN⟩ := hφ.integralTopForm_inner_wittenLaplacian_eq_and_inner_eq_of_mpullback_eq hφ'
    o oV ho (g := g) hf t hkl hαφ hβU hβγ.symm
  rw [hE, hN]
  exact b.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model_of_orthogonal
    oV (f := g) (p := p) (f₀ := f₀) ht hc hkl hβ (fun _ _ ↦ EventuallyEq.rfl) horth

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
  borelize V
  exact hφ.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal hφ'
    o oV ho b hf ht hc hkl hαc hαφ (groundStatePairing_eq_zero_of_card_ne _ _ b t p hk α)

end IsLocalRiemannianIsometry

/-- **The linear-in-`t` gap of the Witten Laplacian above the ground states.** Let `f` be a smooth
function on an oriented, Hausdorff, σ-compact, boundaryless Riemannian manifold `M` of positive
dimension `n`, and let `Jₚ`, `K_q` be smooth functions indexed by finite types, forming a partition
by squares, `∑ₚ Jₚ² + ∑_q K_q² = 1`, with potential `∑ₚ |grad Jₚ|² + ∑_q |grad K_q|² ≤ C`. Suppose
that

* each `Jₚ` is supported in the image of an isometric Morse chart `φₚ : Uₚ → M`: an
  orientation-preserving local Riemannian isometry and open embedding from an open subset `Uₚ` of a
  Euclidean space `V`, in which `f ∘ φₚ` is the quadratic model
  `f₀ₚ + ∑ᵢ aₚᵢ ⟨eₚᵢ, y - xₚ⟩² / 2`, with `c ≤ |aₚᵢ|`;
* each `K_q` is compactly supported away from the critical points of `f`.

Then for all large `t`, every compactly supported smooth `k`-form `α` satisfies

`(2 t c - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`

provided that, for each chart of Morse index `#{i | aₚᵢ < 0} = k`, the pullback of the piece
`Jₚ α` to `Uₚ` is orthogonal, in the coordinates of `(eₚᵢ)`, to the Gaussian ground state
`Ψ_{0,s₀}` of the model, centred at `xₚ` (`TauCeti.groundStatePairing`). -/
theorem eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal
    [MeasurableSpace V] [BorelSpace V] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
    [NeZero n]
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
    (hJφ : ∀ p, _root_.tsupport (J p) ⊆ range (φ p))
    (hKc : ∀ q, IsCompact (_root_.tsupport (K q)))
    (hKf : ∀ q, ∀ x ∈ _root_.tsupport (K q), Manifold.mgradient I f x ≠ 0) :
    ∀ᶠ t in atTop, ∀ α ∈ compactlySupportedForms I M k,
      (∀ p, (Finset.univ.filter fun i ↦ a p i < 0).card = k →
        groundStatePairing (φ p) (hφ p).contMDiff (b p) (a p) t (x₀ p)
          (SmoothForm.funSMulₗ (J p) α) = 0) →
      (2 * t * c - C) * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- On the compact support of `K_q`, `|grad f|²` is bounded below by some `c_q > 0`, and there
  -- the quadratic form of `Δ_t` grows like `t² c_q`.
  have hpos (q : Q) : ∃ c' > 0, ∀ x ∈ _root_.tsupport (K q),
      c' ≤ ‖Manifold.mgradient I f x‖ ^ 2 :=
    (hKc q).exists_forall_le'
      (Manifold.continuous_norm_sq_mgradient (f.contMDiff.of_le (by simp))).continuousOn
      fun x hx ↦ by positivity [hKf q x hx]
  choose c' hc' hc'K using hpos
  choose C' _ hC'K using fun q ↦
    exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian o f hkl (hKc q) (hc'K q)
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.2 fun q ↦ eventually_ge_atTop ((2 * c + C' q) / c' q)] with t ht htq α hα horth
  refine sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ
    (J := Sum.elim J K) o f t (by simpa using hJK) (by simpa using hC) hkl hα fun i ↦ ?_
  -- Each piece `Jᵢ α` is compactly supported in the support of `Jᵢ`.
  have hβc := (mem_compactlySupportedForms I).1
    (SmoothForm.funSMulₗ_mem_compactlySupportedForms (Sum.elim J K i) hα)
  have hβJ := SmoothForm.tsupport_funSMulₗ_subset_left (Sum.elim J K i) α
  rcases i with p | q
  · -- A piece in an isometric Morse chart: the harmonic-oscillator gap, above the ground state
    -- when the chart has Morse index `k`.
    by_cases hpk : (Finset.univ.filter fun i ↦ a p i < 0).card = k
    · exact
        (hφ p).two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal
          (hφ' p) o oV (ho p) (b p) (hf p) ht (hc p) hkl hβc (hβJ.trans (hJφ p)) (horth p hpk)
    · exact (hφ p).two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian (hφ' p) o
        oV (ho p) (b p) (hf p) ht (hc p) hkl hpk hβc (hβJ.trans (hJφ p))
  · -- A piece away from the critical points: the potential `t² |df|²` dominates.
    refine le_trans ?_ (hC'K q t _ hβJ)
    have hN : 0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.funSMulₗ (K q) α).val x) ((SmoothForm.funSMulₗ (K q) α).val x) •
          riemannianVolumeForm o x) :=
      integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦ alternatingFormInner_self_nonneg _
    have hqt := (div_le_iff₀ (hc' q)).1 (htq q)
    refine mul_le_mul_of_nonneg_right ?_ hN
    rw [abs_of_nonneg ht]
    nlinarith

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
  borelize V
  filter_upwards [
    eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal o
      oV f hkl hJK hC hφ hφ' ho b hf hc hJφ hKc hKf] with t ht α hα
  exact ht α hα fun p hp ↦ absurd hp (hk p)

omit [Fact (finrank ℝ V = n)] in
/-- **A partition by squares adapted to a cover of the critical points.** On a compact Hausdorff
Riemannian manifold `M`, let `f` be smooth and let `Wₚ`, indexed by a finite type, be open sets
covering the critical points of `f`. Then there are smooth functions `Jₚ` and `K` forming a
partition by squares, `∑ₚ Jₚ² + K² = 1`, with each `Jₚ` supported in `Wₚ` and `K` supported where
`grad f ≠ 0`, together with a bound `C` on the potential `∑ₚ |grad Jₚ|² + |grad K|²`. These are
the normalized square roots (`SmoothPartitionOfUnity.sqrtNormalized`) of a smooth partition of
unity subordinate to the `Wₚ` and to the open set where `grad f ≠ 0`. -/
theorem exists_sum_sq_add_sq_eq_one_of_forall_mgradient_eq_zero [T2Space M] [CompactSpace M]
    (f : C^∞⟮I, M; ℝ⟯) {P : Type*} [Fintype P] {W : P → Set M}
    (hW : ∀ p, IsOpen (W p)) (hcrit : ∀ x, Manifold.mgradient I f x = 0 → ∃ p, x ∈ W p) :
    ∃ (J : P → C^∞⟮I, M; ℝ⟯) (K : C^∞⟮I, M; ℝ⟯) (C : ℝ),
      (∀ x, ∑ p, J p x ^ 2 + K x ^ 2 = 1) ∧
      (∀ x, ∑ p, ‖Manifold.mgradient I (J p) x‖ ^ 2 + ‖Manifold.mgradient I K x‖ ^ 2 ≤ C) ∧
      (∀ p, _root_.tsupport (J p) ⊆ W p) ∧
      ∀ x ∈ _root_.tsupport K, Manifold.mgradient I f x ≠ 0 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- Cover `M` by the `Wₚ` and the open set where `grad f ≠ 0`.
  let W' : Option P → Set M := fun i ↦ i.elim {x | ‖Manifold.mgradient I f x‖ ^ 2 ≠ 0} W
  have hWo (i : Option P) : IsOpen (W' i) := by
    rcases i with _ | p
    · exact isOpen_ne_fun (Manifold.continuous_norm_sq_mgradient
        (f.contMDiff.of_le (by simp))) continuous_const
    · exact hW p
  have hW' : (univ : Set M) ⊆ ⋃ i, W' i := fun x _ ↦ by
    by_cases hx : Manifold.mgradient I f x = 0
    · obtain ⟨p, hp⟩ := hcrit x hx
      exact mem_iUnion.2 ⟨some p, hp⟩
    · exact mem_iUnion.2 ⟨none, by simpa [W'] using hx⟩
  -- The normalized square roots of a subordinate partition of unity form a partition by squares.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W' hWo hW'
  -- On the compact manifold `M` the potential `∑ᵢ |grad Jᵢ|²` is bounded.
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_finsetSum Finset.univ fun i _ ↦
    Manifold.continuous_norm_sq_mgradient
      ((ρ.sqrtNormalized i).contMDiff.of_le (by simp)))).bddAbove
  refine ⟨fun p ↦ ρ.sqrtNormalized (some p), ρ.sqrtNormalized none, C, fun x ↦ ?_, fun x ↦ ?_,
    fun p ↦ hρ.tsupport_sqrtNormalized_subset (some p),
    fun x hx ↦ by simpa [W'] using hρ.tsupport_sqrtNormalized_subset none hx⟩
  · simpa [finsum_eq_sum_of_fintype, Fintype.sum_option, add_comm] using
      ρ.sum_sq_sqrtNormalized_eq_one (mem_univ x)
  · simpa [Fintype.sum_option, add_comm] using hC ⟨x, rfl⟩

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
  obtain ⟨J, K, C, hJK, hC, hJ, hK⟩ := exists_sum_sq_add_sq_eq_one_of_forall_mgradient_eq_zero f
    (fun p ↦ (hφ' p).isOpen_range) hcrit
  refine ⟨C, ?_⟩
  filter_upwards [eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian
    o oV f hkl (K := fun _ : Unit ↦ K) (fun x ↦ by simpa using hJK x) (fun x ↦ by simpa using hC x)
    hφ hφ' ho b hf hc hk hJ (fun _ ↦ (isClosed_tsupport _).isCompact) (fun _ ↦ hK)]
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
