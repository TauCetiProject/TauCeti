/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.RestrictedProduct.IntegralOpenSubgroup
public import TauCeti.Topology.LocallyConstant.CompactSupport.RestrictedProduct
import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Update
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution

/-!
# Integrals of factorizable test functions on a restricted product

Let `U i` be compact open subgroups of Hausdorff topological groups `G i`, let `A` be a commutative
semiring, and let `ν i` be `A`-valued Haar measures on the `G i` giving every `U i` an invertible
volume. For an `A`-valued Haar measure `μ` on the restricted product `Πʳ i, [G i, U i]` and test
functions `f i` on the factors, almost all of them the indicators `1_{U i}`,
`∫ ∏ᶠ i, f i (x i) dμ(x) = μ(∏ i, U i) ∏ᶠ i, ν i (U i)⁻¹ ∫ f i dν i`
(`TauCeti.HaarMeasureWithValues.integral_restrictedTensorHom_tprod`).

No relation between `μ` and the `ν i` is assumed: by uniqueness of Haar measures they are related by
their volumes of the compact open subgroups. In particular no infinite product of measures is
needed. The formula is proved by changing one coordinate at a time, using that a functional on the
test functions of a factor which is invariant under translation is a multiple of the integral.

## Main results

* `LocallyConstant.compactlySupported.restrictedTensorHom_tprod_unitIndicator`: the reference pure
  tensor is the indicator of `∏ i, U i`.
* `LocallyConstant.compactlySupported.compactlySupportedRep_restrictedTensorHom_tprod`: translation
  of a factorizable function is translation of its factors.
* `TauCeti.HaarMeasureWithValues.integral_restrictedTensorHom_tprod`: the integral of a factorizable
  function.
* `TauCeti.HaarMeasureWithValues.ofMeasureRCLike_restrictedHaar_integralOpenSubgroup`: the volume of
  `∏ i, U i` for the restricted product of real-valued Haar measures.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §3.3, for integrals of
  factorizable functions on restricted products.
-/

public section

open Filter Function MeasureTheory LocallyConstant LocallyConstant.compactlySupported
  TopologicalSpace TauCeti
open scoped RestrictedProduct

variable {ι : Type*} [DecidableEq ι] {A : Type*} [CommSemiring A] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
  {U : ∀ i, OpenSubgroup (G i)} (hU : ∀ i, IsCompact (U i : Set (G i)))

namespace LocallyConstant.compactlySupported

/-- The indicator `1_V` of a compact open subgroup in terms of `OpenSubgroup.toCompactOpens`, the
form in which Haar measures are evaluated. -/
theorem unitIndicator_eq_compactOpenIndicator_toCompactOpens {H : Type*} [Group H]
    [TopologicalSpace H] [T2Space H] {V : OpenSubgroup H} (hV : IsCompact (V : Set H)) :
    unitIndicator A V.isOpen hV = ⟨compactOpenIndicator (V.toCompactOpens hV) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩ := by
  ext x
  rw [unitIndicator_apply, coe_compactOpenIndicator, OpenSubgroup.coe_toCompactOpens]
  rfl

/-- The restricted pure tensor of the indicators `1_{U i}` is the indicator of `∏ i, U i`. -/
theorem restrictedTensorHom_tprod_unitIndicator :
    restrictedTensorHom A (fun i ↦ (U i).isOpen) hU
        (RestrictedTensor.tprod A _ (fun i ↦ unitIndicator A (U i).isOpen (hU i)) (by simp)) =
      unitIndicator A (integralOpenSubgroup U).isOpen (isCompact_integralOpenSubgroup hU) := by
  ext x
  rw [restrictedTensorHom_tprod_apply, unitIndicator_apply]
  by_cases hx : x ∈ integralOpenSubgroup U
  · rw [Set.indicator_of_mem hx]
    exact finprod_eq_one_of_forall_eq_one fun i ↦ by simp [mem_integralOpenSubgroup.1 hx i]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i, hi⟩ := not_forall.1 (mt mem_integralOpenSubgroup.2 hx)
    exact finprod_eq_zero _ i (by simp [hi]) (hasFiniteMulSupport_apply
      (hKo := fun i ↦ (U i).isOpen) (hKc := hU) (by simp) x)

variable [∀ i, IsTopologicalGroup (G i)]

/-- Translation by an element of `V` fixes the indicator `1_V`. -/
theorem compactlySupportedRep_unitIndicator {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    [ContinuousConstSMul H H] {V : OpenSubgroup H} (hV : IsCompact (V : Set H)) {h : H}
    (hh : h ∈ V) :
    compactlySupportedRep A H H A h (unitIndicator A V.isOpen hV) =
      unitIndicator A V.isOpen hV := by
  ext x
  rw [compactlySupportedRep_apply_coe, unitIndicator_apply, unitIndicator_apply]
  exact Set.indicator_const_eq_indicator_const ((V : Subgroup H).mul_mem_cancel_left (V.inv_mem hh))

/-- **Translation of a factorizable test function is translation of its factors.** -/
theorem compactlySupportedRep_restrictedTensorHom_tprod (x : Πʳ i, [G i, U i])
    (f : ∀ i, compactlySupported A (G i) A)
    (hf : {i | f i ≠ unitIndicator A (U i).isOpen (hU i)}.Finite) :
    compactlySupportedRep A _ _ A x
        (restrictedTensorHom A (fun i ↦ (U i).isOpen) hU (RestrictedTensor.tprod A _ f hf)) =
      restrictedTensorHom A (fun i ↦ (U i).isOpen) hU
        (RestrictedTensor.tprod A _ (fun i ↦ compactlySupportedRep A (G i) (G i) A (x i) (f i))
          ((hf.union (eventually_cofinite.1 x.eventually)).subset fun i hi ↦ by
            by_contra h
            simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
            exact hi (by rw [h.1, compactlySupportedRep_unitIndicator (hU i) h.2]))) := by
  ext y
  simp [compactlySupportedRep_apply_coe]

end LocallyConstant.compactlySupported

namespace TauCeti.HaarMeasureWithValues

variable [∀ i, IsTopologicalGroup (G i)] {ν : ∀ i, HaarMeasureWithValues A (G i)}
  (μ : HaarMeasureWithValues A (Πʳ i, [G i, U i]))

/-- The effect on the integral of changing the factor of a factorizable test function at `j` to
`1_{U j}`. -/
private theorem integral_restrictedTensorHom_tprod_mul (j : ι)
    (f : ∀ i, compactlySupported A (G i) A)
    (hf : {i | f i ≠ unitIndicator A (U i).isOpen (hU i)}.Finite) :
    μ.integral (restrictedTensorHom A (fun i ↦ (U i).isOpen) hU (RestrictedTensor.tprod A _ f hf)) *
        ν j ((U j).toCompactOpens (hU j)) =
      μ.integral (restrictedTensorHom A (fun i ↦ (U i).isOpen) hU (RestrictedTensor.tprod A _
        (update f j (unitIndicator A (U j).isOpen (hU j))) (hf.setOf_update_ne j _))) *
          (ν j).integral (f j) := by
  have key := apply_mul_apply_toCompactOpens_eq_apply_mul_integral (hU j)
    (L := μ.integral ∘ₗ restrictedTensorHom A (fun i ↦ (U i).isOpen) hU ∘ₗ
      RestrictedTensor.tprodUpdate A f hf j) (fun g φ ↦ ?_) (ν j) (f j)
  · simpa [RestrictedTensor.tprodUpdate_apply,
      unitIndicator_eq_compactOpenIndicator_toCompactOpens (hU j)] using key
  · -- Translation of the `j`-th factor by `g` is translation by the element `g` of `G j`.
    symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      RestrictedTensor.tprodUpdate_apply, RestrictedTensor.tprodUpdate_apply,
      ← μ.integral_compactlySupportedRep (RestrictedProduct.mulSingle U j g),
      compactlySupportedRep_restrictedTensorHom_tprod]
    congr! 5 with i
    obtain rfl | hi := eq_or_ne i j
    · simp
    · simp [hi, RestrictedProduct.mulSingle_eq_of_ne _ _ hi]

/-- **The integral of a factorizable test function.** For Haar measures `ν i` giving the compact
open subgroups `U i` invertible volumes, a Haar measure `μ` on `Πʳ i, [G i, U i]`, and test
functions `f i`, almost all of them equal to `1_{U i}`,
`∫ ∏ᶠ i, f i (x i) dμ(x) = μ(∏ i, U i) ∏ᶠ i, ν i (U i)⁻¹ ∫ f i dν i`. -/
theorem integral_restrictedTensorHom_tprod
    (hν : ∀ i, IsUnit (ν i ((U i).toCompactOpens (hU i)))) (f : ∀ i, compactlySupported A (G i) A)
    (hf : {i | f i ≠ unitIndicator A (U i).isOpen (hU i)}.Finite) :
    μ.integral (restrictedTensorHom A (fun i ↦ (U i).isOpen) hU (RestrictedTensor.tprod A _ f hf)) =
      μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) *
        ∏ᶠ i, ↑(hν i).unit⁻¹ * (ν i).integral (f i) := by
  have h1 (i) : ↑(hν i).unit⁻¹ * (ν i).integral (unitIndicator A (U i).isOpen (hU i)) = 1 := by
    rw [unitIndicator_eq_compactOpenIndicator_toCompactOpens,
      CompactOpensAddContent.integral_compactOpenIndicator, smul_eq_mul, mul_one]
    exact (hν i).val_inv_mul
  suffices H : ∀ (S : Finset ι) (f : ∀ i, compactlySupported A (G i) A)
      (hf : {i | f i ≠ unitIndicator A (U i).isOpen (hU i)}.Finite),
      (∀ i ∉ S, f i = unitIndicator A (U i).isOpen (hU i)) →
      μ.integral (restrictedTensorHom A (fun i ↦ (U i).isOpen) hU
        (RestrictedTensor.tprod A _ f hf)) =
        μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) *
          ∏ i ∈ S, ↑(hν i).unit⁻¹ * (ν i).integral (f i) by
    rw [H hf.toFinset f hf (by simp), finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ ?_]
    by_contra h
    exact hi (by simpa [show f i = _ by simpa using h] using h1 i)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f hf h
    obtain rfl : f = _ := funext fun i ↦ h i (Finset.notMem_empty i)
    rw [restrictedTensorHom_tprod_unitIndicator]
    simp [unitIndicator_eq_compactOpenIndicator_toCompactOpens,
      CompactOpensAddContent.integral_compactOpenIndicator]
  | insert j S hj ih =>
    intro f hf h
    have hjS : ∀ i ∉ S, update f j (unitIndicator A (U j).isOpen (hU j)) i =
        unitIndicator A (U i).isOpen (hU i) := fun i hi ↦ by
      obtain rfl | hij := eq_or_ne i j
      · simp
      · simp [hij, h i (by simp [hij, hi])]
    refine (hν j).mul_right_cancel
      ((integral_restrictedTensorHom_tprod_mul hU μ j f hf).trans ?_)
    rw [ih _ _ hjS, Finset.prod_insert hj, Finset.prod_congr rfl fun i hi ↦ by
      rw [update_of_ne (ne_of_mem_of_not_mem hi hj)]]
    calc _ = _ * (∏ i ∈ S, ↑(hν i).unit⁻¹ * (ν i).integral (f i)) * (ν j).integral (f j) *
          (↑(hν j).unit⁻¹ * ν j ((U j).toCompactOpens (hU j))) := by
            rw [(hν j).val_inv_mul, mul_one]
      _ = _ := by ring

section Measure

variable [Countable ι] [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]

omit [DecidableEq ι] [∀ i, T2Space (G i)] in
/-- The restricted product Haar measure of local Haar measures `m i`, almost all of which give `U i`
volume `1`, gives `∏ i, U i` the product of the volumes of the `U i`. -/
theorem ofMeasureRCLike_restrictedHaar_integralOpenSubgroup (𝕜 : Type*) [RCLike 𝕜]
    (m : ∀ i, Measure (G i)) [∀ i, (m i).IsHaarMeasure] (hm : ∀ᶠ i in cofinite, m i (U i) = 1) :
    ofMeasureRCLike 𝕜 (restrictedHaar U m hm) ((integralOpenSubgroup U).toCompactOpens
      (isCompact_integralOpenSubgroup hU)) =
      ∏ᶠ i, ofMeasureRCLike 𝕜 (m i) ((U i).toCompactOpens (hU i)) := by
  simp only [ofMeasureRCLike_apply, OpenSubgroup.coe_toCompactOpens,
    coe_integralOpenSubgroup_eq_box, Measure.real, restrictedHaar_box_self]
  exact MonoidHom.map_finprod ((algebraMap ℝ 𝕜 : ℝ →* 𝕜).comp ENNReal.toRealHom.toMonoidHom) hm

end Measure

end TauCeti.HaarMeasureWithValues
