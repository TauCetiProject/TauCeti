/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.FreeEndpoint
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Gauge
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Changing the trivialization of free endpoint variables over a common domain

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, and let `A(s) : D →L[ℝ] H`
be a family of operators. The extended trajectory operator of
`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.FreeEndpoint`,

`D_extended (ξ, v) = D_{A - w' ι} ξ + ∑ i, exp w • D_A (χ i • v i)`,

adjoins free endpoint variables `v i ∈ K i ⊆ D`, extended into the line by cutoffs `χ i`, to the
trajectory operator on the space weighted by `exp w`. This file shows how it transforms under a
change of trivialization `(U, V)` in the sense of
`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Gauge`: a `C¹` path `U : ℝ → H →L[ℝ] H'`
and an essentially bounded path `V` of operators `D →L[ℝ] D'` with `ι' ∘ V = U ∘ ι`, for an
embedding `ι' : D' →L[ℝ] H'`, carrying `A` to a family `B(s) : D' →L[ℝ] H'` with
`B V + U' ι = U A`.

In Floer theory the trivializations along a cylindrical end are pulled back from the asymptotic
orbit, so an admissible change of trivialization does not depend on `s` far out on the ends. We
require this on the cutoffs: `U' = 0` on the support of `χ i`, and on the closed support of `χ i`
the operator `V(s)` sends each `v ∈ K i` to `f i v`, for a fixed map `f i : K i →L[ℝ] K' i` into
the free variables `K' i ⊆ D'` of `B`. Multiplication by `exp w` commutes with `V`, so the weighted
coefficients `A - w' ι` and `B - w' ι'` are again related by `(U, V)`. Then:

* `U` carries the end tails of `v` for `A` to those of `f v` for `B`
  (`TauCeti.WeakDerivStep.holder_endTailL`);
* the extended operator for `B`, composed with `(ξ, v) ↦ (V ξ, f v)`, is `U` composed with the
  extended operator for `A`
  (`TauCeti.WeakDerivStep.coprod_endTailL_comp_prodMap_domainGaugeL`).

When `U` and `V` are pointwise invertible and the maps `f i` are isomorphisms `e i`, the map
`(ξ, v) ↦ (V ξ, e v)` is an isomorphism of the domains, and the extended operator for `B` is the
conjugate `U ∘ D_extended ∘ (V, e)⁻¹` of the one for `A`. So the kernel of the extended operator for
`B` is the image of the one for `A`, one is Fredholm exactly when the other is, and their indices
agree.

## Main declarations

* `TauCeti.WeakDerivStep.holder_endTailL`: the end tails transform under the change of
  trivialization.
* `TauCeti.WeakDerivStep.coprod_endTailL_comp_prodMap_domainGaugeL`: the change of trivialization
  intertwines the extended operators.
* `TauCeti.WeakDerivStep.coprod_endTailL_eq_holderL_comp_comp_prodCongr_symm`: for invertible data,
  the extended operator for `B` is conjugate to the one for `A`.
* `TauCeti.WeakDerivStep.ker_coprod_endTailL_eq_map_prodCongr`,
  `TauCeti.WeakDerivStep.isFredholm_coprod_endTailL_iff_of_domainGauge` and
  `TauCeti.WeakDerivStep.index_coprod_endTailL_eq_of_domainGauge`: the kernels correspond, and the
  Fredholm property and the index do not depend on the trivialization.

## References

* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
* D. Salamon, *Lectures on Floer homology*, IAS/Park City Math. Ser. **7** (1999), Lecture 2
  (changes of trivialization of `∂ₛ + A(s)`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.WeakDerivStep

variable {D D' H H' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D']
  [NormedSpace ℝ D'] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H'] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : D →L[ℝ] H} {ι' : D' →L[ℝ] H'} {U : ℝ → H →L[ℝ] H'} {w : ℝ → ℝ}
  {A : ℝ → D →L[ℝ] H} {B : ℝ → D' →L[ℝ] H'} {κ : Type*} [Fintype κ] {χ : κ → ℝ → ℝ}
  {K : κ → Submodule ℝ D} {K' : κ → Submodule ℝ D'} [∀ i, FiniteDimensional ℝ (K i)]
  [∀ i, FiniteDimensional ℝ (K' i)]

local notation "μ⊤" => volume.restrict ((⊤ : Opens ℝ) : Set ℝ)

section EndTail

variable {VL : Lp (D →L[ℝ] D') ∞ μ⊤} {f : Π i, K i →L[ℝ] K' i}

omit [CompleteSpace H] [CompleteSpace H'] [Fintype κ] [∀ i, FiniteDimensional ℝ (K i)]
  [∀ i, FiniteDimensional ℝ (K' i)] in
/-- At almost every point, `U` carries the end tail of `v ∈ K i` for `A` to the end tail of `f i v`
for `B`. Off the closed support of the cutoff both end tails vanish; on it `V = f i` on `K i`, and
the term `U' ι v` of `U A v = B V v + U' ι v` is only seen where the cutoff does not vanish, where
`U' = 0`. -/
private theorem ae_apply_endTail_eq (hUV : ∀ᵐ s ∂μ⊤, ι' ∘L VL s = U s ∘L ι)
    (hAB : ∀ᵐ s ∂μ⊤, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s)
    (hV : ∀ i, ∀ᵐ s ∂μ⊤, s ∈ tsupport (χ i) → ∀ v : K i, VL s v = f i v)
    (hU' : ∀ i, ∀ s ∈ Function.support (χ i), deriv U s = 0) (i : κ) (v : K i) :
    ∀ᵐ s ∂μ⊤, U s (endTail w (χ i) ι A v s) = endTail w (χ i) ι' B (f i v) s := by
  filter_upwards [hUV, hAB, hV i] with s hUVs hABs hVs
  by_cases hs : s ∈ tsupport (χ i)
  · have hι : U s (ι v) = ι' (f i v) := by
      rw [← hVs hs v, ← ContinuousLinearMap.comp_apply ι', hUVs, ContinuousLinearMap.comp_apply]
    have hA : χ i s • U s (A s v) = χ i s • B s (f i v) := by
      by_cases hχ : χ i s = 0
      · rw [hχ, zero_smul, zero_smul]
      rw [hU' i s hχ, ContinuousLinearMap.zero_comp, add_zero] at hABs
      rw [← ContinuousLinearMap.comp_apply (U s), ← hABs, ContinuousLinearMap.comp_apply, hVs hs v]
    simp only [endTail_apply, map_smul, map_add, hι, hA]
  · have hχ : χ i s = 0 := image_eq_zero_of_notMem_tsupport hs
    have hχ' : deriv (χ i) s = 0 :=
      Function.notMem_support.mp fun h ↦ hs (support_deriv_subset h)
    simp [endTail_apply, hχ, hχ']

omit [CompleteSpace H] [CompleteSpace H'] in
/-- **The end tails under a change of trivialization.** Let `(U, V)` be a change of trivialization
with `B V + U' ι = U A`, with `U' = 0` on the support of each cutoff `χ i` and with `V = f i` on
`K i` over its closed support. Multiplication by `U` sends the end tails of `v` for `A` to the end
tails of `(f i (v i))ᵢ` for `B`. -/
theorem holder_endTailL {UL : Lp (H →L[ℝ] H') ∞ μ⊤} (hUL : UL =ᵐ[μ⊤] U)
    (hUV : ∀ᵐ s ∂μ⊤, ι' ∘L VL s = U s ∘L ι)
    (hAB : ∀ᵐ s ∂μ⊤, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s)
    (hV : ∀ i, ∀ᵐ s ∂μ⊤, s ∈ tsupport (χ i) → ∀ v : K i, VL s v = f i v)
    (hU' : ∀ i, ∀ s ∈ Function.support (χ i), deriv U s = 0)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
    (hmem' : ∀ i, ∀ v ∈ K' i, MemLp (endTail w (χ i) ι' B v) p) (v : Π i, K i) :
    (ContinuousLinearMap.id ℝ (H →L[ℝ] H')).holder p UL (endTailL w χ ι A hmem v) =
      endTailL w χ ι' B hmem' (ContinuousLinearMap.piMap f v) := by
  refine Lp.ext ?_
  filter_upwards [(ContinuousLinearMap.id ℝ (H →L[ℝ] H')).coeFn_holder (r := p) UL
      (endTailL w χ ι A hmem v), endTailL_apply_ae hmem v,
    endTailL_apply_ae hmem' (ContinuousLinearMap.piMap f v), hUL,
    ae_all_iff.mpr fun i ↦ ae_apply_endTail_eq hUV hAB hV hU' i (v i)] with s h₁ h₂ h₃ hUs hs
  rw [h₁, h₃, ContinuousLinearMap.id_apply, h₂, hUs, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hs i

end EndTail

omit [Fact (1 ≤ p)] [CompleteSpace H] [CompleteSpace H'] in
/-- The weighted coefficients `A - w' ι` and `B - w' ι'` are related by the change of trivialization
`(U, V)` when `A` and `B` are: multiplication by the scalar weight commutes with `V`. -/
private theorem ae_weighted_comp_add_deriv_comp_eq {VL : Lp (D →L[ℝ] D') ∞ μ⊤}
    {AL : Lp (D →L[ℝ] H) ∞ μ⊤} {BL : Lp (D' →L[ℝ] H') ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι) (hBL : BL =ᵐ[μ⊤] fun s ↦ B s - deriv w s • ι')
    (hUV : ∀ᵐ s ∂μ⊤, ι' ∘L VL s = U s ∘L ι)
    (hAB : ∀ᵐ s ∂μ⊤, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s) :
    ∀ᵐ s ∂μ⊤, BL s ∘L VL s + deriv U s ∘L ι = U s ∘L AL s := by
  filter_upwards [hAL, hBL, hUV, hAB] with s hALs hBLs hUVs hABs
  rw [hALs, hBLs, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hUVs, ← hABs]
  abel

variable {VL : Lp (D →L[ℝ] D') ∞ μ⊤} {UL U'L : Lp (H →L[ℝ] H') ∞ μ⊤}
  {AL : Lp (D →L[ℝ] H) ∞ μ⊤} {BL : Lp (D' →L[ℝ] H') ∞ μ⊤}

/-- **The extended operator under a change of trivialization.** Let `AL` and `BL` be the classes
of `A - w' ι` and `B - w' ι'`, and let `(U, V)` be a change of trivialization with
`B V + U' ι = U A`, with `U' = 0` on the support of each cutoff `χ i` and with `V = f i` on `K i`
over its closed support. The extended operator for `B`, composed with `(ξ, v) ↦ (V ξ, f v)`, is the
extended operator for `A` followed by multiplication by `U`. -/
theorem coprod_endTailL_comp_prodMap_domainGaugeL
    (hU : ContDiffOn ℝ 1 U ((⊤ : Opens ℝ) : Set ℝ)) (hUL : UL =ᵐ[μ⊤] U)
    (hU'L : U'L =ᵐ[μ⊤] deriv U) (hUV : ∀ᵐ s ∂μ⊤, ι' ∘L VL s = U s ∘L ι)
    (hAB : ∀ᵐ s ∂μ⊤, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s)
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι) (hBL : BL =ᵐ[μ⊤] fun s ↦ B s - deriv w s • ι')
    {f : Π i, K i →L[ℝ] K' i}
    (hV : ∀ i, ∀ᵐ s ∂μ⊤, s ∈ tsupport (χ i) → ∀ v : K i, VL s v = f i v)
    (hU' : ∀ i, ∀ s ∈ Function.support (χ i), deriv U s = 0)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
    (hmem' : ∀ i, ∀ v ∈ K' i, MemLp (endTail w (χ i) ι' B v) p) :
    ((familyDomainTrajectoryOperator ι' BL).coprod (endTailL w χ ι' B hmem')).comp
        ((domainGaugeL hU hUL hU'L hUV).prodMap (ContinuousLinearMap.piMap f)) =
      ((ContinuousLinearMap.id ℝ (H →L[ℝ] H')).holderL μ⊤ ∞ p p UL).comp
        ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_fst,
    Prod.map_snd, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.holderL_apply_apply,
    map_add, familyDomainTrajectoryOperator_domainGaugeL hU hUL hU'L hUV
      (ae_weighted_comp_add_deriv_comp_eq hAL hBL hUV hAB),
    holder_endTailL hUL hUV hAB hV hU' hmem hmem']

section Invertible

variable {Ψ : ℝ → H' →L[ℝ] H} {ΨL : Lp (H' →L[ℝ] H) ∞ μ⊤} {WL : Lp (D' →L[ℝ] D) ∞ μ⊤}
  {e : Π i, K i ≃L[ℝ] K' i}
  (hU : ContDiffOn ℝ 1 U ((⊤ : Opens ℝ) : Set ℝ)) (hUL : UL =ᵐ[μ⊤] U)
  (hU'L : U'L =ᵐ[μ⊤] deriv U) (hUV : ∀ᵐ s ∂μ⊤, ι' ∘L VL s = U s ∘L ι)
  (hΨL : ΨL =ᵐ[μ⊤] Ψ)
  (hΨU : ∀ s ∈ ((⊤ : Opens ℝ) : Set ℝ), Ψ s ∘L U s = ContinuousLinearMap.id ℝ H)
  (hUΨ : ∀ s ∈ ((⊤ : Opens ℝ) : Set ℝ), U s ∘L Ψ s = ContinuousLinearMap.id ℝ H')
  (hWV : ∀ᵐ s ∂μ⊤, WL s ∘L VL s = ContinuousLinearMap.id ℝ D)
  (hVW : ∀ᵐ s ∂μ⊤, VL s ∘L WL s = ContinuousLinearMap.id ℝ D')
  (hAB : ∀ᵐ s ∂μ⊤, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s)
  (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι) (hBL : BL =ᵐ[μ⊤] fun s ↦ B s - deriv w s • ι')
  (hV : ∀ i, ∀ᵐ s ∂μ⊤, s ∈ tsupport (χ i) → ∀ v : K i, VL s v = e i v)
  (hU' : ∀ i, ∀ s ∈ Function.support (χ i), deriv U s = 0)
  (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
  (hmem' : ∀ i, ∀ v ∈ K' i, MemLp (endTail w (χ i) ι' B v) p)
include hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW hAB hAL hBL hV hU'

/-- **The extended operators for two trivializations are conjugate.** For an invertible change of
trivialization `(U, V)`, with pointwise inverses `Ψ` of `U` and `W` of `V`, which on the closed
support of each cutoff `χ i` restricts to an isomorphism `e i` from `K i` onto `K' i`, the extended
operator for `B` is `U ∘ D_extended ∘ (V, e)⁻¹`, where `D_extended` is the extended operator for
`A`. -/
theorem coprod_endTailL_eq_holderL_comp_comp_prodCongr_symm :
    (familyDomainTrajectoryOperator ι' BL).coprod (endTailL w χ ι' B hmem') =
      ((ContinuousLinearMap.id ℝ (H →L[ℝ] H')).holderL μ⊤ ∞ p p UL).comp
        (((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).comp
          (((domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).prodCongr
            (ContinuousLinearEquiv.piCongrRight e)).symm :
              (WeakDerivStep volume ⊤ p (ι'.compLpL p μ⊤) × Π i, K' i) →L[ℝ]
                (WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) × Π i, K i))) := by
  have hcomp := coprod_endTailL_comp_prodMap_domainGaugeL (f := fun i ↦ (e i : K i →L[ℝ] K' i))
    hU hUL hU'L hUV hAB hAL hBL hV hU' hmem hmem'
  set G := (domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).prodCongr
    (ContinuousLinearEquiv.piCongrRight e)
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := G.surjective x
  have hy := ContinuousLinearMap.ext_iff.mp hcomp y
  have hGy : G y = ((domainGaugeL hU hUL hU'L hUV).prodMap
      (ContinuousLinearMap.piMap fun i ↦ (e i : K i →L[ℝ] K' i))) y :=
    Prod.ext (domainGaugeEquiv_apply hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW y.1) (by ext i; simp [G])
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    G.symm_apply_apply, hGy, ← ContinuousLinearMap.comp_apply, hy, ContinuousLinearMap.comp_apply]

/-- The extended operator for `B` as the conjugate of the one for `A`, with multiplication by `U`
written as the isomorphism `MeasureTheory.Lp.pointwiseApplyEquiv`. -/
private theorem coprod_endTailL_eq_pointwiseApplyEquiv_comp :
    (familyDomainTrajectoryOperator ι' BL).coprod (endTailL w χ ι' B hmem') =
      (Lp.pointwiseApplyEquiv p
          (Lp.ae_comp_eq_id_of_ae_eq hUL hΨL
            (ae_restrict_of_forall_mem (⊤ : Opens ℝ).isOpen.measurableSet hΨU))
          (Lp.ae_comp_eq_id_of_ae_eq hΨL hUL
            (ae_restrict_of_forall_mem (⊤ : Opens ℝ).isOpen.measurableSet hUΨ)) :
          Lp H p μ⊤ →L[ℝ] Lp H' p μ⊤).comp
        (((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).comp
          (((domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).prodCongr
            (ContinuousLinearEquiv.piCongrRight e)).symm :
              (WeakDerivStep volume ⊤ p (ι'.compLpL p μ⊤) × Π i, K' i) →L[ℝ]
                (WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) × Π i, K i))) := by
  rw [Lp.coe_pointwiseApplyEquiv]
  exact coprod_endTailL_eq_holderL_comp_comp_prodCongr_symm hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW
    hAB hAL hBL hV hU' hmem hmem'

/-- **The kernel under a change of trivialization**: the kernel of the extended operator for `B`
is the image of the kernel of the extended operator for `A` under `(ξ, v) ↦ (V ξ, e v)`. -/
theorem ker_coprod_endTailL_eq_map_prodCongr :
    LinearMap.ker
        ((familyDomainTrajectoryOperator ι' BL).coprod (endTailL w χ ι' B hmem')).toLinearMap =
      (LinearMap.ker
          ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).toLinearMap).map
        (((domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).prodCongr
          (ContinuousLinearEquiv.piCongrRight e) :
            (WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) × Π i, K i) →L[ℝ]
              (WeakDerivStep volume ⊤ p (ι'.compLpL p μ⊤) × Π i, K' i))).toLinearMap := by
  rw [coprod_endTailL_eq_pointwiseApplyEquiv_comp hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW hAB hAL
    hBL hV hU' hmem hmem', ContinuousLinearMap.ker_equiv_comp_comp_symm]

/-- **The Fredholm property of the extended operator does not depend on the trivialization**: the
extended operator for `B` is Fredholm exactly when the one for `A` is. -/
theorem isFredholm_coprod_endTailL_iff_of_domainGauge :
    ((familyDomainTrajectoryOperator ι' BL).coprod (endTailL w χ ι' B hmem')).IsFredholm ↔
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).IsFredholm := by
  rw [coprod_endTailL_eq_pointwiseApplyEquiv_comp hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW hAB hAL
      hBL hV hU' hmem hmem',
    ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

/-- **The index of the extended operator does not depend on the trivialization**: the extended
operators for `A` and `B` have the same index. -/
theorem index_coprod_endTailL_eq_of_domainGauge :
    ((familyDomainTrajectoryOperator ι' BL).coprod (endTailL w χ ι' B hmem')).index =
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).index := by
  rw [coprod_endTailL_eq_pointwiseApplyEquiv_comp hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW hAB hAL
      hBL hV hU' hmem hmem',
    ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

end Invertible

end TauCeti.WeakDerivStep
