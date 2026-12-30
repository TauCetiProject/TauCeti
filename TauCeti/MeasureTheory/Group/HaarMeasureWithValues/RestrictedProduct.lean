/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport.RestrictedProduct
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Update
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution
import TauCeti.RepresentationTheory.Smooth.CompactSupport.RestrictedProduct
import TauCeti.Topology.Algebra.RestrictedProduct.Finprod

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

* `TauCeti.HaarMeasureWithValues.integral_restrictedTensorHom_tprod`: the integral of a factorizable
  function.
* `TauCeti.HaarMeasureWithValues.integral_eq_smul_multilinearMap`: the integral of a vector-valued
  function which is a multilinear expression in functions of finitely many coordinates.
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

namespace TauCeti.HaarMeasureWithValues

variable [∀ i, IsTopologicalGroup (G i)] {ν : ∀ i, HaarMeasureWithValues A (G i)}
  (μ : HaarMeasureWithValues A (Πʳ i, [G i, U i]))

/-- The effect on the integral of changing the factor of a factorizable test function at `j` to
`1_{U j}`. -/
private theorem integral_restrictedTensorHom_tprod_mul (j : ι)
    (f : ∀ i, compactlySupported A (G i) A)
    (hf : {i | f i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite) :
    μ.integral (restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _ f hf)) *
        ν j ((U j).toCompactOpens (hU j)) =
      μ.integral (restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _
          (update f j ⟨compactOpenIndicator ((U j).toCompactOpens (hU j)) 1,
            compactOpenIndicator_mem_compactlySupported _ 1⟩) (hf.setOf_update_ne j _))) *
          (ν j).integral (f j) := by
  have key := apply_mul_apply_toCompactOpens_eq_apply_mul_integral (hU j)
    (L := μ.integral ∘ₗ restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i)) ∘ₗ
      RestrictedTensor.tprodUpdate A f hf j) (fun g φ ↦ ?_) (ν j) (f j)
  · simpa [RestrictedTensor.tprodUpdate_apply] using key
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
    (hf : {i | f i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite) :
    μ.integral (restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _ f hf)) =
      μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) *
        ∏ᶠ i, ↑(hν i).unit⁻¹ * (ν i).integral (f i) := by
  suffices H : ∀ (S : Finset ι) (f : ∀ i, compactlySupported A (G i) A)
      (hf : {i | f i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite),
      (∀ i ∉ S, f i = ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩) →
      μ.integral (restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _ f hf)) =
        μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) *
          ∏ i ∈ S, ↑(hν i).unit⁻¹ * (ν i).integral (f i) by
    rw [H hf.toFinset f hf (by simp), finprod_eq_prod_of_mulSupport_subset _
      (mulSupport_subset_iff'.2 fun i hi ↦ ?_)]
    simp [show f i = _ by simpa using hi]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f hf h
    obtain rfl : f = _ := funext fun i ↦ h i (Finset.notMem_empty i)
    rw [restrictedTensorHom_tprod_compactOpenIndicator]
    simp [CompactOpensAddContent.integral_compactOpenIndicator]
  | insert j S hj ih =>
    intro f hf h
    have hjS : ∀ i ∉ S, update f j ⟨compactOpenIndicator ((U j).toCompactOpens (hU j)) 1,
          compactOpenIndicator_mem_compactlySupported _ 1⟩ i =
        ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
          compactOpenIndicator_mem_compactlySupported _ 1⟩ := fun i hi ↦ by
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

omit [DecidableEq ι] in
/-- The indicator of the set of points of `Πʳ i, [G i, U i]` with coordinate in `K i` for `i` in a
finite set `S` and in `U i` for `i ∉ S`, and its integral. -/
private theorem exists_compactlySupported_integral_eq
    (hν : ∀ i, IsUnit (ν i ((U i).toCompactOpens (hU i)))) {S : Finset ι}
    (K : ∀ i : S, CompactOpens (G i)) :
    ∃ B : compactlySupported A (Πʳ i, [G i, U i]) A,
      (∀ x : Πʳ i, [G i, U i], (∀ i ∉ S, x i ∈ U i) →
        B.val x = ∏ i : S, compactOpenIndicator (K i) (1 : A) (x i)) ∧
      (∀ x : Πʳ i, [G i, U i], (∃ i ∉ S, x i ∉ U i) → B.val x = 0) ∧
      μ.integral B =
        μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) *
          ∏ i : S, (↑(hν i).unit⁻¹ : A) * ν i (K i) := by
  classical
  let φ (i : ι) : compactlySupported A (G i) A :=
    ⟨compactOpenIndicator (if h : i ∈ S then K ⟨i, h⟩ else (U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩
  have hφS (i : S) : φ i = ⟨compactOpenIndicator (K i) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩ := by simp [φ]
  have hφ {i : ι} (hi : i ∉ S) : φ i = ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩ := by simp [φ, hi]
  have hfin : {i | φ i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite :=
    S.finite_toSet.subset fun i hi ↦ by_contra fun h ↦ hi (hφ h)
  refine ⟨restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
    (RestrictedTensor.tprod A _ φ hfin), fun x hx ↦ ?_, fun x ⟨i, hi, hxi⟩ ↦ ?_, ?_⟩
  · rw [restrictedTensorHom_tprod_apply, finprod_eq_prod_of_mulSupport_subset (s := S) _
      (mulSupport_subset_iff'.2 fun i hi ↦ ?_), ← Finset.prod_coe_sort]
    · simp only [hφS]
    · rw [hφ (by simpa using hi)]
      exact compactOpenIndicator_of_mem (OpenSubgroup.mem_toCompactOpens.2
        (hx i (by simpa using hi))) 1
  · rw [restrictedTensorHom_tprod_apply]
    refine finprod_eq_zero _ i ?_ ?_
    · rw [hφ hi]
      exact compactOpenIndicator_of_notMem (mt OpenSubgroup.mem_toCompactOpens.1 hxi) 1
    · exact RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator
        (f := fun i ↦ ⇑(φ i).val) ((eventually_cofinite.2 hfin).mono fun i h ↦ by
          rw [h, coe_compactOpenIndicator, OpenSubgroup.coe_toCompactOpens, Pi.one_def]) x
  · rw [integral_restrictedTensorHom_tprod hU μ hν, finprod_eq_prod_of_mulSupport_subset (s := S) _
      (mulSupport_subset_iff'.2 fun i hi ↦ ?_), ← Finset.prod_coe_sort]
    · simp [hφS, CompactOpensAddContent.integral_compactOpenIndicator]
    · simp [hφ (by simpa using hi), CompactOpensAddContent.integral_compactOpenIndicator]

omit [DecidableEq ι] in
/-- **Integration of a multilinear expression in the coordinates.** Let `S` be a finite set of
indices, `ψ i` test functions on `G i` with values in modules `W i`, for `i ∈ S`, and `Θ` a
multilinear map on the `W i`. Let `F` be the function on `Πʳ i, [G i, U i]` with value
`Θ (ψ i (x i))_i` at the points `x` with `x i ∈ U i` for all `i ∉ S`, and `0` at the others. Then
`∫ F dμ = μ(∏ i, U i) Θ (ν i (U i)⁻¹ ∫ ψ i dν i)_i`. -/
theorem integral_eq_smul_multilinearMap
    (hν : ∀ i, IsUnit (ν i ((U i).toCompactOpens (hU i)))) {S : Finset ι} {W : S → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module A (W i)] {V : Type*} [AddCommMonoid V] [Module A V]
    (Θ : (Π i, W i) →ₘₗ[A] V) (ψ : ∀ i : S, compactlySupported A (G i) (W i))
    (F : compactlySupported A (Πʳ i, [G i, U i]) V)
    (hF : ∀ x : Πʳ i, [G i, U i], (∀ i ∉ S, x i ∈ U i) → F.val x = Θ fun i ↦ (ψ i).val (x i))
    (hF0 : ∀ x : Πʳ i, [G i, U i], (∃ i ∉ S, x i ∉ U i) → F.val x = 0) :
    μ.integral F = μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) •
      Θ fun i ↦ (↑(hν i).unit⁻¹ : A) • (ν i).integral (ψ i) := by
  classical
  -- Expand the `ψ i` into indicators `1_{K i m} • m`, and `F` accordingly.
  choose s K hK using fun i : S ↦
    exists_eq_sum_compactOpenIndicator (mem_compactlySupported.1 (ψ i).property)
  choose B hB hB0 hBint using fun p : ∀ i : S, W i ↦
    exists_compactlySupported_integral_eq hU μ hν fun i ↦ K i (p i)
  have hψx (i : S) (g : G i) :
      (ψ i).val g = ∑ m ∈ s i, compactOpenIndicator (K i m) (1 : A) g • m := by
    rw [hK, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : g ∈ K i m <;> simp [h]
  have key : F = ∑ p ∈ Fintype.piFinset s,
      compactlySupported.map (LinearMap.toSpanSingleton A V (Θ p)) (B p) := by
    ext x
    simp only [Submodule.coe_sum, FunLike.coe_sum, Finset.sum_apply, compactlySupported.map_apply,
      LinearMap.toSpanSingleton_apply]
    by_cases hx : ∀ i ∉ S, x i ∈ U i
    · simp_rw [hF x hx, hψx, hB _ x hx, Θ.map_sum_finset, MultilinearMap.map_smul_univ,
        RingHom.id_apply]
    · push Not at hx
      simp [hF0 x hx, hB0 _ x hx]
  have hψ (i : S) : (ν i).integral (ψ i) = ∑ m ∈ s i, ν i (K i m) • m :=
    CompactOpensAddContent.integral_eq_sum_smul_of_eq_sum_compactOpenIndicator _ _ _ _ _ (hK i)
  simp_rw [key, map_sum, CompactOpensAddContent.integral_comp_comm, hBint, hψ, Finset.smul_sum,
    smul_smul, Θ.map_sum_finset, Finset.smul_sum, MultilinearMap.map_smul_univ]
  simp [smul_smul]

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
  let φ : ENNReal →* 𝕜 := (algebraMap ℝ 𝕜 : ℝ →* 𝕜).comp (ENNReal.toRealHom : ENNReal →* ℝ)
  -- Mathlib has no lemma evaluating `ENNReal.toRealHom`; it is `ENNReal.toReal` by definition.
  have hφ (c : ENNReal) : φ c = (c.toReal : 𝕜) := rfl
  simpa only [hφ] using map_finprod φ (hasFiniteMulSupport_iff_eventually_eq_one.2 hm)

end Measure

end TauCeti.HaarMeasureWithValues
