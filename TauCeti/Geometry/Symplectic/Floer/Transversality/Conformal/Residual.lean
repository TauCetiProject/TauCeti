/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Universal
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Generic regularity of conformal Floer solutions

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` a connected open set with
a conformal weight `ρ` of bounded geometry, such as the pair of pants `ℂ ∖ {0, 1}` with its
cylindrical weight, and `(J, K_s, K_t)` Floer data. This file proves that a generic smooth
perturbation `δK` of `K_s`, supported in a fixed compact set `C ⊆ U × V`, makes all the solutions of
the Floer equation of `(J, K_s + δK, K_t)` in a class regular at once, with no compactness
assumption on the solutions: the linearized operator `D_u : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)`,
`2 < p < ∞`, is onto along every solution `u` which has finite `W^{1,p}` distance from a reference
map `w`, whose graph meets the interior of `C`, and along which `D_u` is Fredholm of bounded index.
The file `TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Generic` treats the solutions
near a compact set, with finitely many parameters.

The proof is the Sard–Smale argument over the separable Banach carrier of smooth Hamiltonians
supported in `C`.

* **Cokernel detection.** The Hamiltonian variations supported near a point of the graph of `u` span
  `Lᵖ` together with the range of `D_u`, by unique continuation
  (`range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top`, in the
  namespace `TauCeti.SymplecticForm`). As the range is closed of finite codimension and the carrier
  is dense, the variations from the carrier suffice.
* **The universal operator is onto.** The partial derivatives of the universal conformal Floer
  section (`TauCeti.SymplecticForm.universalFloerConformalSection`) at a solution are `D_u` and the
  Hamiltonian variations along `u`, so its derivative is onto.
* **Sard–Smale.** The theorem `TauCeti.mem_residual_setOf_isRegularParameterOn` gives a residual set
  of perturbations at which every zero with these properties is regular, when the section is
  `C^(n+1)` and the index is at most `n`. For `n = 0` the `C¹` regularity
  `TauCeti.SymplecticForm.contDiff_floerConformalSection` is enough, and for `n = 1` one can use
  `TauCeti.SymplecticForm.contDiff_two_floerConformalSection`.

Residual sets are stable under countable intersections and dense in the carrier, so one arbitrarily
small perturbation serves countably many classes of solutions.

## Main definitions

* `TauCeti.SymplecticForm.IsConformalFloerSolution`: the solutions of the Floer equation on `U` at
  finite `W^{1,p}` distance from a reference map.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `fderiv_universalFloerConformalSection_comp_inl`: the partial derivative of the universal section
  in the increment is `D_u`.
* `surjective_fderiv_universalFloerConformalSection`: the derivative of the universal section is
  onto.
* `mem_residual_setOf_forall_surjective_floerConformalW1pOperator`: for residually many
  perturbations every solution of index at most `n` is regular.
* `mem_residual_setOf_forall_bijective_floerConformalW1pOperator`: for residually many
  perturbations every solution of index at most `0` is nondegenerate.
* `frequently_nhds_zero_forall_surjective_floerConformalW1pOperator`: arbitrarily `C^∞`-small
  perturbations make the solutions of bounded index of countably many classes regular.
* `frequently_nhds_zero_forall_bijective_floerConformalW1pOperator`: arbitrarily `C^∞`-small
  perturbations make the solutions of index at most `0` of countably many classes nondegenerate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space), Section 8.1 (perturbed
  pseudoholomorphic curves) and Appendix A.5 (the Sard–Smale theorem).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open MeasureTheory Set Function Filter Topology TopologicalSpace TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction Distributions

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w u : ℝ × ℝ → V}
  {C : Compacts ((ℝ × ℝ) × V)}

variable (ω U ρ p J Ks Kt w u) in
/-- **Conformal Floer solutions of finite `W^{1,p}` distance from a reference map.** The map `u` is
`C²` on `U` and solves the Floer equation of `(J, K_s, K_t)` there, its difference from the
reference map `w` has its orthonormal jet in `W^{1,p}_0(U, V)`, for the conformal metric
`ρ (ds² + dt²)`, and `ρ^(-1/2) ∂t u` is bounded on `U`. -/
structure IsConformalFloerSolution : Prop where
  /-- The solution is `C²` on `U`. -/
  contDiffAt : ∀ z ∈ U, ContDiffAt ℝ 2 u z
  /-- The orthonormal jet of `u - w` represents an element of `W^{1,p}_0(U, V)`. -/
  exists_ae_eq_orthonormalJet : ∃ x : ConformalSobolev.W1p V U ρ p,
    (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w)
  /-- The derivative `ρ^(-1/2) ∂t u` in the orthonormal frame is bounded on `U`. -/
  exists_bound : ∃ B : ℝ, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B
  /-- The map solves the Floer equation on `U`. -/
  floerOperator_eq_zero : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0

/-- The Hamiltonian vector fields of `K_s(z)` perturbed by a smooth Hamiltonian supported in `C`
stay differentiable. -/
private theorem differentiable_hamiltonianVectorField_add_slice
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Ks z)))
    (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (z : ℝ × ℝ) :
    Differentiable ℝ (ω.hamiltonianVectorField fun y ↦ Ks z y + h (z, y)) := by
  have h₂ : ContDiff ℝ 2 (uncurry fun z y ↦ h (z, y)) :=
    h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hd : Differentiable ℝ fun y ↦ h (z, y) :=
    (h₂.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have hX : (ω.hamiltonianVectorField fun y ↦ Ks z y + h (z, y)) =
      ω.hamiltonianVectorField (Ks z) + ω.hamiltonianVectorField fun y ↦ h (z, y) :=
    funext fun y ↦ ω.hamiltonianVectorField_add (hKs z y) (hd y)
  rw [hX]
  exact (hXs z).add (ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry h₂ z)

/-- The controls of `TauCeti.SymplecticForm.contDiff_floerConformalSection` on the zeroth-order
term survive a smooth perturbation supported in `C`. -/
private theorem exists_hasFDerivAt_floerConformalZerothOrder_add_slice (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ)) {L : ℝ≥0}
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) :
    ∃ (G₁ : ℝ × ℝ → V → V →L[ℝ] V) (L₁ : ℝ≥0),
      ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + h (z, y)) Kt))
        (U ×ˢ univ) ∧ ContinuousOn (uncurry G₁) (U ×ˢ univ) ∧
      (∀ z y, HasFDerivAt
        (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + h (z, y)) Kt z) (G₁ z y) y) ∧
      (∀ z y, ‖G₁ z y‖ ≤ L₁) ∧ UniformEquicontinuous G₁ :=
  exists_hasFDerivAt_floerConformalZerothOrder_add (δK := fun z y ↦ h (z, y)) hρ hGc hG'c hG hG'K
    hG'u hKs (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) h.hasCompactSupport
    (h.tsupport_subset.trans hCU)

/-- The conformal Floer section on `W^{1,p}_0(U, V)`, `2 < p < ∞`, with the continuous
representatives of the values as embedding, is `C¹` under the hypotheses of
`TauCeti.SymplecticForm.contDiff_floerConformalSection` for the area measure. -/
private theorem contDiff_floerConformalSection_continuousValue (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : ContinuousOn w U) {B M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') :
    ContDiff ℝ 1 (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w) :=
  contDiff_floerConformalSection (fst_ae_eq_continuousValue (V := V) hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c
    hρ.isWeight.aemeasurable ((hw.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous) hwB hJC hJ hJ'K hJ'u hG hG'K hG'u

/-- Under the hypotheses of
`TauCeti.SymplecticForm.contDiff_floerConformalSection_continuousValue`, the universal conformal
Floer section is differentiable. -/
private theorem differentiable_universalFloerConformalSection (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : ContinuousOn w U) {B M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (c : Lp V p (areaMeasure U ρ)) :
    Differentiable ℝ
      (ω.universalFloerConformalSection hρ.isWeight hCU (continuousValue p hρ) J Ks Kt hw c) := by
  have hS := contDiff_floerConformalSection_continuousValue hρ hp hpt hJc hGc hJ'c hG'c hw hwB hJC
    hJ hJ'K hJ'u hG hG'K hG'u
  exact (contDiff_universalFloerConformalSection hρ.isWeight hCU hw
    (by exact_mod_cast hS)).differentiable (by simp)

/-- If `x` is the class of the orthonormal jet of `u - w`, then `w + ξ = u` on `U`, for the
continuous representative `ξ` of the value of `x`. -/
private theorem eqOn_add_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hw : ContinuousOn w U) (hu : ContinuousOn u U) {x : ConformalSobolev.W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w)) :
    EqOn (w + ⇑(continuousValue p hρ x)) u U := fun z hz ↦ by
  have := eqOn_continuousValue_of_ae_eq hρ hp hpt (ξ := u - w) (hu.sub hw)
    (hx.mono fun z hz ↦ by rw [hz, orthonormalJet_apply]) hz
  rw [Pi.add_apply, this, Pi.sub_apply, add_sub_cancel]

/-- **The derivative of the universal section in the increment is the linearized operator.** Let
`2 < p < ∞`, let `ρ` have bounded geometry and let the data and the reference map `w` satisfy the
hypotheses of `TauCeti.SymplecticForm.contDiff_floerConformalSection`, with `K_s(z)` and the
Hamiltonian vector fields of `K_s(z)`, `K_t(z)` differentiable. Let `u` be differentiable on `U`
with `ρ^(-1/2) ∂t u` bounded, and let `x ∈ W^{1,p}_0(U, V)` be the class of the orthonormal jet of
`u - w`. Then the partial derivative of the universal conformal Floer section at `(x, δK)` in the
increment is the linearized Floer operator `D_u` of the perturbed data `(J, K_s + δK, K_t)`. -/
theorem fderiv_universalFloerConformalSection_comp_inl (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Ks z)))
    (hXt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt z)))
    {c : Lp V p (areaMeasure U ρ)} (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) {B' : ℝ}
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B') {x : ConformalSobolev.W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w))
    (q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    (fderiv ℝ (ω.universalFloerConformalSection hρ.isWeight hCU (continuousValue p hρ) J Ks Kt
        (fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt) c) (x, q)).comp
        (ContinuousLinearMap.inl ℝ (ConformalSobolev.W1p V U ρ p)
          (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C)) =
      ω.floerConformalW1pOperator U ρ p J
        (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u := by
  have hwc : ContinuousOn w U := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  have hUo := hρ.isWeight.isOpen
  have hUm := ae_areaMeasure_mem (ρ := ρ) hUo.measurableSet
  have hwm : AEStronglyMeasurable w (areaMeasure U ρ) :=
    (hwc.aestronglyMeasurable hUo.measurableSet).mono_ac areaMeasure_absolutelyContinuous
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  -- The continuous representative of the value of `x` is `u - w` on `U`.
  have hξ := eqOn_add_continuousValue hρ hp hpt hwc
    (fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt) hx
  have hξ' : ∀ z ∈ U, fderiv ℝ (w + ⇑(continuousValue p hρ x)) z = fderiv ℝ u z := fun z hz ↦
    (hξ.eventuallyEq_of_mem (hUo.mem_nhds hz)).fderiv_eq
  -- The section of the perturbed data has derivative `D_u` at `x`.
  obtain ⟨G₁, L₁, h₁, h₂, h₃, h₄, h₅⟩ := exists_hasFDerivAt_floerConformalZerothOrder_add_slice
    hρ.isWeight hCU hGc hG'c hG hG'K hG'u hKs (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q)
  have hD := (hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator hρ hp hpt hJc h₁
    hJ'c h₂ hwm hwB hJC hJ hJ'K hJ'u h₃ h₄ h₅ x
    (fun z ↦ differentiable_hamiltonianVectorField_add_slice hKs hXs _ z _) (fun z ↦ hXt z _)
    (by
      filter_upwards [hUm, hx] with z hz hxz
      rw [hξ' z hz, hxz, orthonormalJet_apply, fderiv_sub (hu z hz) (hw z hz)]
      simp [smul_sub])
    (B' := B') (by
      filter_upwards [hUm] with z hz
      rw [hξ' z hz]
      exact huB z hz)).hasFDerivAt
  rw [ω.floerConformalW1pOperator_congr_of_eqOn hUo J _ Kt hξ] at hD
  -- The universal section at `q` is that section up to a constant, and it is differentiable.
  have hΦ := differentiable_universalFloerConformalSection hρ hp hpt hJc hGc hJ'c hG'c hwc hwB
    hJC hJ hJ'K hJ'u hG hG'K hG'u hCU c (x, q)
  refine (hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x q)).unique
    ((hD.const_add _).congr_of_eventuallyEq (.of_forall fun x' ↦
      universalFloerConformalSection_eq_add_floerConformalSection hρ.isWeight hCU hwc he hJc hGc hwB
        hJC (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)) hG hG'K hKs x' q))

/-- **The carrier sees the cokernel.** Let `R` be a closed subspace of `Lᵖ(U, ρ ds dt; V)` of finite
codimension that spans it together with the Hamiltonian variations along `u` supported in the
interior of `C`. Then `R` also spans it together with the variations from the separable Banach
carrier of smooth Hamiltonians supported in `C`, which is dense among these. -/
theorem sup_range_conformalHamiltonianVariationL_comp_supportedInCarrierMap_eq_top
    (hρ : IsWeight U ρ) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hu : ContinuousOn u U)
    {R : Submodule ℝ (Lp V p (areaMeasure U ρ))}
    (hRc : IsClosed (R : Set (Lp V p (areaMeasure U ρ)))) (hRf : R.CoFG)
    (hR : R ⊔ Submodule.span ℝ (ω.conformalHamiltonianVariationsOn U ρ p u (interior C)) = ⊤) :
    R ⊔ ((ω.conformalHamiltonianVariationL p hρ hCU hu).comp
      (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C)).range = ⊤ := by
  set T := ω.conformalHamiltonianVariationL p hρ hCU hu
  set D := R ⊔ (T.comp (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C)).range
  -- The closure of `D` contains `R` and, the carrier being dense, every variation.
  have hD : D.topologicalClosure = ⊤ := by
    refine top_le_iff.1 (hR ▸ sup_le (le_sup_left.trans D.le_topologicalClosure)
      (Submodule.span_le.2 fun g hg ↦ ?_))
    obtain ⟨h, rfl⟩ := ω.conformalHamiltonianVariationsOn_interior_subset_range hρ hCU hu hg
    exact map_mem_closure T.continuous (denseRange_supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h)
      (t := (D : Set _)) fun _ ⟨q, hq⟩ ↦ hq ▸ Submodule.mem_sup_right ⟨q, rfl⟩
  -- `R` is closed of finite codimension, so its sum with the dense subspace `D` is everything.
  have : FiniteDimensional ℝ (_ ⧸ R) := hRf
  exact top_le_iff.1 ((Submodule.sup_eq_top_of_dense hRc
    (Submodule.dense_iff_topologicalClosure_eq_top.2 hD)).ge.trans (sup_le le_sup_left le_rfl))

/-- **The linearized operator and the perturbations of the carrier span `Lᵖ`.** Let `V` be uniformly
convex, let `U` be connected with a conformal weight `ρ`, and let `1 < p < ∞`. Let `u` be `C²` on
`U`, let `J` be `C²` with `J(z, u z)² = -1` and `K_s`, `K_t` be `C³` near the graph of `u`, let the
coefficient field of the linearized operator be essentially bounded, and let the range of
`D_u : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` be closed of finite codimension. If the graph of `u`
meets the interior of the compact set `C`, every element of `Lᵖ(U, ρ ds dt; V)` is
`D_u ξ - ρ^(-1/2) X_{δK}(u)` for some `ξ` and one `δK` in the separable Banach carrier of smooth
Hamiltonians supported in `C`. -/
theorem range_floerConformalW1pOperator_sup_range_conformalHamiltonianVariationL_eq_top
    [UniformConvexSpace V] (hρ : IsWeight U ρ) (hUc : IsPreconnected U) (hp : 1 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ U, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (hDc : IsClosed ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).range :
      Set (Lp V p (areaMeasure U ρ))))
    (hDf : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range.CoFG)
    (hC : ∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) :
    (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range ⊔
      ((ω.conformalHamiltonianVariationL p hρ hCU
        fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt).comp
          (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C)).range = ⊤ := by
  have huc : ContinuousOn u U := fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt
  -- The graph of `u` lies in the interior of `C` over a nonempty open subset of `U`.
  have hO : IsOpen (U ∩ (fun z ↦ (z, u z)) ⁻¹' interior (C : Set ((ℝ × ℝ) × V))) :=
    (continuousOn_id.prodMk huc).isOpen_inter_preimage hρ.isOpen isOpen_interior
  exact sup_range_conformalHamiltonianVariationL_comp_supportedInCarrierMap_eq_top hρ hCU huc hDc
    hDf (range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top hp hpt hρ
      hUc hJ hJJ hKs hKt hu hM hDc hDf hO hC inter_subset_left
      fun z hz ↦ isOpen_interior.mem_nhds hz.2)

/-- For data of class `C²` and `C³` over `U`, the structure, the zeroth-order term in the
orthonormal frame and their derivatives in the value are continuous on `U × V`. -/
private theorem continuousOn_data (hρ : IsWeight U ρ)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₂ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ))
    (hKs₃ : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt₃ : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ))
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y) :
    ContinuousOn (uncurry J) (U ×ˢ univ) ∧
      ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ) ∧
      ContinuousOn (uncurry J') (U ×ˢ univ) ∧ ContinuousOn (uncurry G') (U ×ˢ univ) := by
  have hJ₁ := hJ₂.of_le one_le_two
  have hs := hKs₃.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have ht := hKt₃.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  refine ⟨hJ₁.continuousOn, ω.continuousOn_floerConformalZerothOrder hρ.continuousOn hρ.pos
    (ω.contDiffOn_uncurry_floerZerothOrder hρ.isOpen hJ₁ ?_ ?_).continuousOn,
    ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder hρ.isOpen hρ.continuousOn hρ.pos
      hJ₁ hs ht (fun z _ ↦ hJ z) fun z _ ↦ hG z⟩
  · rwa [one_add_one_eq_two]
  · rwa [one_add_one_eq_two]

/-- **The derivative of the universal section is onto.** Let `V` be uniformly convex, let `U` be
connected with a weight `ρ` of bounded geometry, let `2 < p < ∞`, and let the data and the reference
map be as in `TauCeti.SymplecticForm.fderiv_universalFloerConformalSection_comp_inl`, with `J` of
class `C²`, `J² = -1` and `K_s`, `K_t` of class `C³` on `U × V`. Let `u` be `C²` on `U` with
`ρ^(-1/2) ∂t u` bounded and with graph meeting the interior of `C`, and let `x` be the class of the
orthonormal jet of `u - w`. If the linearized operator `D_u` of the perturbed data
`(J, K_s + δK, K_t)` is Fredholm, the derivative of the universal conformal Floer section at
`(x, δK)` is onto. -/
theorem surjective_fderiv_universalFloerConformalSection
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₂ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ))
    (hJJ : ∀ z ∈ U, ∀ y, J z y ∘L J z y = -ContinuousLinearMap.id ℝ V)
    (hKs₃ : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt₃ : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ))
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Ks z)))
    (hXt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt z)))
    {c : Lp V p (areaMeasure U ρ)} (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z) {B' : ℝ}
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B') {x : ConformalSobolev.W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w))
    (hC : ∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    {q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (hD : (ω.floerConformalW1pOperator U ρ p J
      (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u).IsFredholm) :
    Surjective (fderiv ℝ (ω.universalFloerConformalSection hρ.isWeight hCU (continuousValue p hρ)
      J Ks Kt (fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt) c) (x, q)) := by
  obtain ⟨hJc, hGc, hJ'c, hG'c⟩ := continuousOn_data hρ.isWeight hJ₂ hKs₃ hKt₃ hJ hG
  have hwc : ContinuousOn w U := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  have huc : ContinuousOn u U := fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt
  have hUo := hρ.isWeight.isOpen
  have hUm := ae_areaMeasure_mem (ρ := ρ) hUo.measurableSet
  have hm {v : ℝ × ℝ → V} (hv : ContinuousOn v U) : AEStronglyMeasurable v (areaMeasure U ρ) :=
    (hv.aestronglyMeasurable hUo.measurableSet).mono_ac areaMeasure_absolutelyContinuous
  have hnhds {z : ℝ × ℝ} (hz : z ∈ U) : U ×ˢ (univ : Set V) ∈ 𝓝 (z, u z) :=
    (hUo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  -- The range of `D_u` and the variations along `u` span `Lᵖ`.
  obtain ⟨G₁, L₁, -, h₂, h₃, h₄, -⟩ := exists_hasFDerivAt_floerConformalZerothOrder_add_slice
    hρ.isWeight hCU hGc hG'c hG hG'K hG'u hKs (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q)
  have hM := ω.memLp_top_floerConformalJetCoeff hUm hJc hJ'c h₂ hρ.isWeight.aemeasurable (hm huc)
    hJC hJ'K h₄ (fun z ↦ hJ z _) (fun z ↦ h₃ z _)
    (fun z ↦ differentiable_hamiltonianVectorField_add_slice hKs hXs _ z _) (fun z ↦ hXt z _)
    (hUm.mono huB)
  have hspan := range_floerConformalW1pOperator_sup_range_conformalHamiltonianVariationL_eq_top
    (Ks := fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y))
    hρ.isWeight hUc (ENNReal.one_lt_two.trans hp) hpt hCU
    (fun z hz ↦ hJ₂.contDiffAt (hnhds hz)) (fun z hz ↦ hJJ z hz _)
    (fun z hz ↦ (hKs₃.contDiffAt (hnhds hz)).add
      ((supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q).contDiff.of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffAt)
    (fun z hz ↦ hKt₃.contDiffAt (hnhds hz)) hu hM hD.isClosed_range hD.finite_coker hC
  -- The variations along `u` are those along `w + ξ`, the derivatives in the perturbation.
  have hξ := eqOn_add_continuousValue hρ hp hpt hwc huc hx
  have hΦ := differentiable_universalFloerConformalSection hρ hp hpt hJc hGc hJ'c hG'c hwc hwB
    hJC hJ hJ'K hJ'u hG hG'K hG'u hCU c (x, q)
  have hinl := fderiv_universalFloerConformalSection_comp_inl (c := c) hρ hp hpt hCU hJc hGc hJ'c
    hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hXs hXt
    (fun z hz ↦ (hu z hz).differentiableAt two_ne_zero) huB hx q
  intro g
  obtain ⟨_, ⟨y, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top (x := g))
  refine ⟨(y, k), ?_⟩
  have hyk : ((y, k) : ConformalSobolev.W1p V U ρ p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) =
      ContinuousLinearMap.inl ℝ _ _ y + ContinuousLinearMap.inr ℝ _ _ k := by
    simp
  rw [hyk, map_add, ← ContinuousLinearMap.comp_apply _ (ContinuousLinearMap.inl ℝ _ _), hinl,
    ContinuousLinearMap.inr_apply, fderiv_universalFloerConformalSection_apply_inr hρ.isWeight hCU
      hwc hΦ]
  refine congrArg (_ + ·) (Lp.ext ?_)
  filter_upwards [ω.coeFn_conformalHamiltonianVariationL (p := p) hρ.isWeight hCU
      (hwc.add (continuousValue p hρ x).continuous.continuousOn)
      (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k),
    ω.coeFn_conformalHamiltonianVariationL (p := p) hρ.isWeight hCU huc
      (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k), hUm] with z e₁ e₂ hz
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  rw [hξ hz]

/-- **Solutions are zeros of the universal section.** Let the data and the reference map `w` be as
in `TauCeti.SymplecticForm.universalFloerConformalSection_eq_zero_iff`, with `c` the class of
`ρ^(-1/2) F(w)`. If `u` is differentiable on `U` and solves the Floer equation of
`(J, K_s + δK, K_t)` there, and `x ∈ W^{1,p}_0(U, V)` is the class of the orthonormal jet of
`u - w`, then the universal conformal Floer section vanishes at `(x, δK)`. -/
theorem universalFloerConformalSection_eq_zero_of_floerOperator_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ M) (hJL : ∀ z, LipschitzWith K (J z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hKs : ∀ z, Differentiable ℝ (Ks z))
    {c : Lp V p (areaMeasure U ρ)}
    (hc : c =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z)
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) {x : ConformalSobolev.W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w))
    {q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (huF : ∀ z ∈ U, ω.floerOperator J
      (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u z = 0) :
    ω.universalFloerConformalSection hρ.isWeight hCU (continuousValue p hρ) J Ks Kt
      (fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt) c (x, q) = 0 := by
  have hwc : ContinuousOn w U := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  have hξ := eqOn_add_continuousValue hρ hp hpt hwc
    (fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt) hx
  refine (universalFloerConformalSection_eq_zero_iff hρ.isWeight hCU hwc
    (fst_ae_eq_continuousValue hρ hp hpt) hJc hGc hwB hJC hJL hG hG'K hKs hc x q).2 ?_
  filter_upwards [ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet, hx] with z hz hxz
  have h := congrArg ((√(ρ z))⁻¹ • ·) (huF z hz)
  rw [floerOperator_eq_add_floerZerothOrder] at h
  rw [← Pi.add_apply w, hξ hz, hxz, orthonormalJet_apply, fderiv_sub (hu z hz) (hw z hz),
    floerConformalZerothOrder_def]
  simpa [smul_add, smul_sub] using h

/-- **Generic Hamiltonian perturbations are regular.** Let `V` be uniformly convex, let `U` be
connected with a weight `ρ` of bounded geometry, let `2 < p < ∞`, and let `C ⊆ U × V` be compact.
Let `J` be of class `C²` with `J² = -1` and `K_s`, `K_t` of class `C³` on `U × V`. Let `J` be
bounded, let `J` and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame have derivatives in
the value that are bounded and uniformly equicontinuous, and let `K_s(z)` and the Hamiltonian vector
fields of `K_s(z)`, `K_t(z)` be differentiable. Let `w` be a reference map, differentiable on `U`
with `ρ^(-1/2) ∂t w` bounded, whose Floer operator `ρ^(-1/2) F(w)` lies in `Lᵖ`, and let the
conformal Floer section around `w` be of class `C^(n+1)`.

Then for all perturbations `δK` in a residual subset of the separable Banach carrier of smooth
Hamiltonians supported in `C`, every solution `u` of the Floer equation of `(J, K_s + δK, K_t)` with
`u - w` in `W^{1,p}_0(U, V)` (`TauCeti.SymplecticForm.IsConformalFloerSolution`), whose graph meets
the interior of `C` and whose linearized operator `D_u` is Fredholm of index at most `n`, is
regular: `D_u` is onto. -/
theorem mem_residual_setOf_forall_surjective_floerConformalW1pOperator
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₂ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ))
    (hJJ : ∀ z ∈ U, ∀ y, J z y ∘L J z y = -ContinuousLinearMap.id ℝ V)
    (hKs₃ : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt₃ : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ))
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Ks z)))
    (hXt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt z)))
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ)) {n : ℕ}
    (hS : ContDiff ℝ (n + 1) (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w)) :
    {q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C | ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p J
        (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt w u →
        (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
        (ω.floerConformalW1pOperator U ρ p J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt
            u).IsFredholm →
        (ω.floerConformalW1pOperator U ρ p J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u).index ≤ n →
        Surjective (ω.floerConformalW1pOperator U ρ p J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u)} ∈
      residual (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) := by
  obtain ⟨hJc, hGc, hJ'c, hG'c⟩ := continuousOn_data hρ.isWeight hJ₂ hKs₃ hKt₃ hJ hG
  have hwc : ContinuousOn w U := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  -- `W^{1,p}_0(U, V)` for `p < ∞` and the carrier are second countable, as Sard–Smale needs.
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  have : SecondCountableTopology (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :=
    UniformSpace.secondCountable_of_separable _
  set Φ := ω.universalFloerConformalSection hρ.isWeight hCU (continuousValue p hρ) J Ks Kt hwc
    (hwF.toLp _)
  have hΦ : ContDiff ℝ (n + 1 : ℕ) Φ := by
    exact_mod_cast contDiff_universalFloerConformalSection (n := (n + 1 : ℕ)) hρ.isWeight hCU hwc
      (by exact_mod_cast hS)
  -- Apply Sard–Smale on the pairs where the universal operator is onto and its restriction to the
  -- increments is Fredholm of index at most `n`.
  let D (r : ConformalSobolev.W1p V U ρ p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :=
    (fderiv ℝ Φ r).comp (ContinuousLinearMap.inl ℝ _ _)
  refine Filter.mem_of_superset (mem_residual_setOf_isRegularParameterOn (f := Φ) (c := 0)
    (U := {r | Surjective (fderiv ℝ Φ r) ∧ (D r).IsFredholm ∧ (D r).index ≤ n})
    (n := (n + 1 : ℕ)) (fun _ _ _ ↦ hΦ.contDiffAt) (fun _ hr _ ↦ hr.2.1) (fun _ hr _ ↦ hr.1)
    fun r hr _ ↦ ?_) fun q hq u ⟨hu, ⟨x, hx⟩, ⟨B', hB'⟩, huF⟩ hC hD hind ↦ ?_
  · have := hr.2.2
    exact_mod_cast (show (D r).index.toNat + 1 ≤ n + 1 by omega)
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ U) := (hu z hz).differentiableAt two_ne_zero
  have hinl : D (x, q) = _ := fderiv_universalFloerConformalSection_comp_inl hρ hp hpt hCU hJc hGc
    hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hXs hXt hu₁ hB' hx q
  rw [← hinl] at hD hind ⊢
  refine isRegularParameterOn_iff.1 hq x ⟨?_, hD, hind⟩
    (universalFloerConformalSection_eq_zero_of_floerOperator_eq_zero hρ hp hpt hCU hJc hGc hw hwB
      hJC (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)) hG hG'K hKs hwF.coeFn_toLp
      hu₁ hx huF)
  exact surjective_fderiv_universalFloerConformalSection hρ hUc hp hpt hCU hJ₂ hJJ hKs₃ hKt₃ hw hwB
    hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hXs hXt hu hB' hx hC (hinl ▸ hD)

/-- **Generic Hamiltonian perturbations make rigid solutions nondegenerate.** Under the hypotheses
of `mem_residual_setOf_forall_surjective_floerConformalW1pOperator`, in the namespace
`TauCeti.SymplecticForm`, which make the conformal Floer section `C¹`, for all perturbations `δK` in
a residual subset of the separable Banach carrier of smooth Hamiltonians supported in `C`, every
solution `u` of the Floer equation of `(J, K_s + δK, K_t)` with `u - w` in `W^{1,p}_0(U, V)`, whose
graph meets the interior of `C` and whose linearized operator `D_u` is Fredholm of index at most
`0`, is nondegenerate: `D_u` is bijective. -/
theorem mem_residual_setOf_forall_bijective_floerConformalW1pOperator
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₂ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ))
    (hJJ : ∀ z ∈ U, ∀ y, J z y ∘L J z y = -ContinuousLinearMap.id ℝ V)
    (hKs₃ : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt₃ : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ))
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Ks z)))
    (hXt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt z)))
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ)) :
    {q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C | ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p J
        (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt w u →
        (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
        (ω.floerConformalW1pOperator U ρ p J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u).IsFredholm →
        (ω.floerConformalW1pOperator U ρ p J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u).index ≤ 0 →
        Bijective (ω.floerConformalW1pOperator U ρ p J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt u)} ∈
      residual (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) := by
  obtain ⟨hJc, hGc, hJ'c, hG'c⟩ := continuousOn_data hρ.isWeight hJ₂ hKs₃ hKt₃ hJ hG
  have hS := contDiff_floerConformalSection_continuousValue hρ hp hpt hJc hGc hJ'c hG'c
    (fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt) hwB hJC hJ hJ'K hJ'u hG hG'K hG'u
  refine Filter.mem_of_superset (mem_residual_setOf_forall_surjective_floerConformalW1pOperator
    (n := 0) hρ hUc hp hpt hCU hJ₂ hJJ hKs₃ hKt₃ hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hXs hXt
    hwF (by simpa using hS)) fun q hq u hu hC hD hind ↦ ?_
  -- A surjective operator has index the dimension of its kernel.
  have hs := hq u hu hC hD (by exact_mod_cast hind)
  refine ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hD.finite_ker hs
    (le_antisymm hind ?_)
  rw [ContinuousLinearMap.index_of_surjective _ hs]
  exact Int.natCast_nonneg _

omit [FiniteDimensional ℝ V] in
/-- A property of the smooth Hamiltonians supported in `C` which holds on a residual subset of the
separable Banach carrier holds for Hamiltonians arbitrarily close to `0` in the `C^∞` topology, as
residual subsets are dense. -/
private theorem frequently_nhds_zero_of_mem_residual {P : 𝓓_{C}((ℝ × ℝ) × V, ℝ) → Prop}
    (hP : {q | P (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q)} ∈
      residual (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C)) :
    ∃ᶠ h in 𝓝 0, P h :=
  frequently_iff.2 fun hN ↦ by
    obtain ⟨q, hq, hqN⟩ := (dense_of_mem_residual hP).inter_nhds_nonempty
      ((supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C).continuous.continuousAt.preimage_mem_nhds
        (x := 0) (by rwa [map_zero]))
    exact ⟨_, hqN, hq⟩

/-- **One small perturbation for countably many classes of solutions.** Let the data satisfy the
hypotheses of `mem_residual_setOf_forall_surjective_floerConformalW1pOperator`, in the namespace
`TauCeti.SymplecticForm`, for each of countably many reference maps `wᵢ`, such as one for each
choice of asymptotic orbits and each homotopy class, with the conformal Floer section of `wᵢ` of
class `C^(nᵢ+1)`. Then every neighbourhood of `0` in the space of smooth Hamiltonians supported in
the compact set `C ⊆ U × V`, for the `C^∞` topology, contains an `h` such that for every `i` every
solution `u` of the Floer equation of `(J, K_s + h, K_t)` with `u - wᵢ` in `W^{1,p}_0(U, V)`, whose
graph meets the interior of `C` and whose linearized operator `D_u` is Fredholm of index at most
`nᵢ`, is regular: `D_u` is onto. -/
theorem frequently_nhds_zero_forall_surjective_floerConformalW1pOperator
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₂ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ))
    (hJJ : ∀ z ∈ U, ∀ y, J z y ∘L J z y = -ContinuousLinearMap.id ℝ V)
    (hKs₃ : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt₃ : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ))
    {ι : Type*} [Countable ι] {w : ι → ℝ × ℝ → V} (hw : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (w i) z)
    {B : ι → ℝ} {M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ i z, ‖(√(ρ z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ B i) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Ks z)))
    (hXt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt z)))
    (hwF : ∀ i, MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt (w i) z) p (areaMeasure U ρ))
    {n : ι → ℕ}
    (hS : ∀ i, ContDiff ℝ (n i + 1)
      (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt (w i))) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × V, ℝ)), ∀ (i : ι) (u : ℝ × ℝ → V),
      ω.IsConformalFloerSolution U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt (w i) u →
        (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
        (ω.floerConformalW1pOperator U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt u).IsFredholm →
        (ω.floerConformalW1pOperator U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt u).index ≤ n i →
        Surjective (ω.floerConformalW1pOperator U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt u) :=
  frequently_nhds_zero_of_mem_residual <| (eventually_countable_forall (l := residual _)).2 fun i ↦
    mem_residual_setOf_forall_surjective_floerConformalW1pOperator hρ hUc hp hpt hCU hJ₂ hJJ hKs₃
      hKt₃ (hw i) (hwB i) hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hXs hXt (hwF i) (hS i)

/-- **One small perturbation for countably many classes of rigid solutions.** Let the data satisfy
the hypotheses of `mem_residual_setOf_forall_surjective_floerConformalW1pOperator`, in the namespace
`TauCeti.SymplecticForm`, for each of countably many reference maps `wᵢ`. Then every neighbourhood
of `0` in the space of smooth Hamiltonians supported in the compact set `C ⊆ U × V`, for the `C^∞`
topology, contains an `h` such that for every `i` every solution `u` of the Floer equation of
`(J, K_s + h, K_t)` with `u - wᵢ` in `W^{1,p}_0(U, V)`, whose graph meets the interior of `C` and
whose linearized operator `D_u` is Fredholm of index at most `0`, is nondegenerate: `D_u` is
bijective. -/
theorem frequently_nhds_zero_forall_bijective_floerConformalW1pOperator
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₂ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ))
    (hJJ : ∀ z ∈ U, ∀ y, J z y ∘L J z y = -ContinuousLinearMap.id ℝ V)
    (hKs₃ : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt₃ : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ))
    {ι : Type*} [Countable ι] {w : ι → ℝ × ℝ → V} (hw : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (w i) z)
    {B : ι → ℝ} {M : ℝ} {K L : ℝ≥0}
    (hwB : ∀ i z, ‖(√(ρ z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ B i) (hJC : ∀ z y, ‖J z y‖ ≤ M)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Ks z)))
    (hXt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt z)))
    (hwF : ∀ i, MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt (w i) z) p (areaMeasure U ρ)) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × V, ℝ)), ∀ (i : ι) (u : ℝ × ℝ → V),
      ω.IsConformalFloerSolution U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt (w i) u →
        (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
        (ω.floerConformalW1pOperator U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt u).IsFredholm →
        (ω.floerConformalW1pOperator U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt u).index ≤ 0 →
        Bijective (ω.floerConformalW1pOperator U ρ p J (fun z y ↦ Ks z y + h (z, y)) Kt u) :=
  frequently_nhds_zero_of_mem_residual <| (eventually_countable_forall (l := residual _)).2 fun i ↦
    mem_residual_setOf_forall_bijective_floerConformalW1pOperator hρ hUc hp hpt hCU hJ₂ hJJ hKs₃
      hKt₃ (hw i) (hwB i) hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hXs hXt (hwF i)

end TauCeti.SymplecticForm
