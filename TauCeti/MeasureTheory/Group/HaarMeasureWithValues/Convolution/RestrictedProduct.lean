/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RestrictedProduct
public import TauCeti.RingTheory.PiTensorProduct.Restricted
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.Finprod

/-!
# The Hecke algebra of a restricted product is a restricted tensor product

Let `U i` be compact open subgroups of Hausdorff topological groups `G i`, and let `A` be a
commutative semiring. Let `ν i` be `A`-valued Haar measures on the `G i` giving every `U i` an
invertible volume, and `μ` an `A`-valued Haar measure on `Πʳ i, [G i, U i]` giving `∏ i, U i` an
invertible volume. Then the Hecke algebra of the restricted product is the restricted tensor
product of the Hecke algebras of the factors with respect to the idempotents `e_{U i}`:
`TauCeti.HeckeAlgebra.restrictedTensorEquiv` is an isomorphism of nonunital `A`-algebras.

The isomorphism sends a restricted pure tensor `⨂ₜ i, f i` to the function
`x ↦ μ(∏ i, U i)⁻¹ ∏ᶠ i, ν i (U i) f i (x i)`. When `μ` is the product of the `ν i`, that is
`μ(∏ i, U i) = ∏ᶠ i, ν i (U i)` with almost all `ν i (U i)` equal to `1`, this is
`x ↦ ∏ᶠ i, f i (x i)`. For the finite places of a global field and the points of a reductive group,
this is the factorization of the finite adelic Hecke algebra over the places.

## Main definitions

* `TauCeti.HeckeAlgebra.restrictedTensorEquiv`: the isomorphism.

## Main results

* `TauCeti.HaarMeasureWithValues.convolution_restrictedTensorHom_tprod_apply`: the convolution of
  factorizable functions is computed in the factors.
* `TauCeti.HeckeAlgebra.restrictedTensorEquiv_tprod_apply`,
  `TauCeti.HeckeAlgebra.restrictedTensorEquiv_tprod_apply_of_eq_finprod`: the isomorphism on
  restricted pure tensors.
* `TauCeti.HeckeAlgebra.restrictedTensorEquiv_restrictedHaar_tprod_apply`: the case of the
  restricted product `TauCeti.restrictedHaar` of real-valued Haar measures.
* `TauCeti.HeckeAlgebra.restrictedTensorEquiv_tprod_normalizedIndicator`: the reference pure tensor
  corresponds to the idempotent of `∏ i, U i`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

open Filter Function MeasureTheory LocallyConstant LocallyConstant.compactlySupported
  TopologicalSpace TauCeti
open scoped RestrictedProduct

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {A : Type*} [CommSemiring A] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, IsTopologicalGroup (G i)] {U : ∀ i, OpenSubgroup (G i)}
  {hU : ∀ i, IsCompact (U i : Set (G i))} {ν : ∀ i, HaarMeasureWithValues A (G i)}
  {μ : HaarMeasureWithValues A (Πʳ i, [G i, U i])}

namespace HaarMeasureWithValues

omit [DecidableEq ι] in
/-- The integrand of the convolution of two factorizable functions is factorizable, for almost all
factors the reference function. -/
private theorem finite_setOf_sliceRight_convolutionKernel_ne
    {f g : ∀ i, compactlySupported A (G i) A}
    (hf : {i | f i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite)
    (hg : {i | g i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite) (x : Πʳ i, [G i, U i]) :
    {i | sliceRight A A (x i) (convolutionKernel (f i) (g i)) ≠
      ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite :=
  eventually_cofinite.1 (((eventually_cofinite.2 hf).and
    ((eventually_cofinite.2 hg).and x.eventually)).mono fun i h ↦ by
      rw [h.1, h.2.1, sliceRight_convolutionKernel_compactOpenIndicator_of_mem (hU i) h.2.2])

/-- **Convolution of factorizable test functions.** If the Haar measures `ν i` give the `U i`
invertible volumes, then for test functions `f i`, `g i`, almost all of them equal to `1_{U i}`,
`((∏ᶠ i, f i) ⋆ (∏ᶠ i, g i)) (x) = μ(∏ i, U i) ∏ᶠ i, ν i (U i)⁻¹ (f i ⋆ g i) (x i)`. -/
theorem convolution_restrictedTensorHom_tprod_apply
    (hν : ∀ i, IsUnit (ν i ((U i).toCompactOpens (hU i)))) {f g : ∀ i, compactlySupported A (G i) A}
    (hf : {i | f i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite)
    (hg : {i | g i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite) (x : Πʳ i, [G i, U i]) :
    (μ.convolution
      (restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _ f hf))
      (restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _ g hg))).val x =
      μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) *
        ∏ᶠ i, ↑(hν i).unit⁻¹ * ((ν i).convolution (f i) (g i)).val (x i) := by
  have h {φ : ∀ i, compactlySupported A (G i) A}
      (hφ : {i | φ i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite) :
      ∀ᶠ i in cofinite, ⇑(φ i).val = (U i : Set (G i)).indicator 1 :=
    (eventually_cofinite.2 hφ).mono fun i h ↦ by
      rw [h, coe_compactOpenIndicator, OpenSubgroup.coe_toCompactOpens, Pi.one_def]
  simp only [convolution_apply]
  rw [← integral_restrictedTensorHom_tprod hU μ hν _
    (finite_setOf_sliceRight_convolutionKernel_ne hf hg x)]
  congr 1
  ext y
  rw [sliceRight_apply, convolutionKernel_apply, restrictedTensorHom_tprod_apply,
    restrictedTensorHom_tprod_apply, restrictedTensorHom_tprod_apply,
    ← finprod_mul_distrib
      (RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator (h hf) _)
      (RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator (h hg) _)]
  simp

end HaarMeasureWithValues

namespace HeckeAlgebra

variable (hν : ∀ i, IsUnit (ν i ((U i).toCompactOpens (hU i))))
  (hμ : IsUnit (μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU))))

/-- The factor `f i ↦ ν i (U i) f i`, rescaled so that `e_{U i}` becomes `1_{U i}`. -/
private noncomputable def rescaleEquiv (i : ι) :
    HeckeAlgebra (ν i) ≃ₗ[A] compactlySupported A (G i) A :=
  (linearEquiv (ν i)).trans (LinearEquiv.smulOfUnit (hν i).unit)

omit [DecidableEq ι] [∀ i, T2Space (G i)] in
private theorem rescaleEquiv_apply (i : ι) (f : HeckeAlgebra (ν i)) :
    rescaleEquiv hν i f = ν i ((U i).toCompactOpens (hU i)) • f.toCompactlySupported := by
  rw [rescaleEquiv, LinearEquiv.trans_apply, linearEquiv_apply, LinearEquiv.smulOfUnit_apply,
    IsUnit.unit_spec]

omit [DecidableEq ι] in
private theorem rescaleEquiv_normalizedIndicator (i : ι) :
    rescaleEquiv hν i (normalizedIndicator (ν i) (U i) (hU i) (hν i)) =
      ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩ := by
  rw [rescaleEquiv_apply, normalizedIndicator_eq_smul, toCompactlySupported_smul, smul_smul,
    (hν i).mul_val_inv, one_smul]

omit [DecidableEq ι] in
private theorem finite_setOf_rescaleEquiv_ne {f : ∀ i, HeckeAlgebra (ν i)}
    (hf : {i | f i ≠ normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite) :
    {i | rescaleEquiv hν i (f i) ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite :=
  hf.subset fun i hi h ↦ hi (by rw [h, rescaleEquiv_normalizedIndicator])

/-- The isomorphism `restrictedTensorEquiv` as a linear equivalence. -/
private noncomputable def restrictedTensorLinearEquiv :
    RestrictedTensorAlgebra A (fun i ↦ HeckeAlgebra (ν i))
      (fun i ↦ normalizedIndicator (ν i) (U i) (hU i) (hν i))
      (fun i ↦ isIdempotentElem_normalizedIndicator (hν i)) ≃ₗ[A] HeckeAlgebra μ :=
  (RestrictedTensorAlgebra.linearEquiv _).trans <|
    (RestrictedTensor.congr (rescaleEquiv hν) (rescaleEquiv_normalizedIndicator hν)).trans <|
    (compactlySupported.restrictedTensorEquiv A (fun i ↦ (U i).coe_toCompactOpens (hU i))).trans <|
    (LinearEquiv.smulOfUnit hμ.unit⁻¹).trans (linearEquiv μ).symm

private theorem toCompactlySupported_restrictedTensorLinearEquiv_tprod (f : ∀ i, HeckeAlgebra (ν i))
    (hf : {i | f i ≠ normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite) :
    (restrictedTensorLinearEquiv hν hμ
      (RestrictedTensorAlgebra.tprod A _ f hf)).toCompactlySupported =
      (↑hμ.unit⁻¹ : A) • restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _ _ (finite_setOf_rescaleEquiv_ne hν hf)) := by
  rw [← linearEquiv_apply, restrictedTensorLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.smulOfUnit_apply,
    RestrictedTensorAlgebra.linearEquiv_tprod, RestrictedTensor.congr_tprod,
    restrictedTensorEquiv_apply]

private theorem restrictedTensorLinearEquiv_tprod_apply (f : ∀ i, HeckeAlgebra (ν i))
    (hf : {i | f i ≠ normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite) (x : Πʳ i, [G i, U i]) :
    (restrictedTensorLinearEquiv hν hμ
      (RestrictedTensorAlgebra.tprod A _ f hf)).toCompactlySupported.val x =
      ↑hμ.unit⁻¹ * ∏ᶠ i, ν i ((U i).toCompactOpens (hU i)) *
        (f i).toCompactlySupported.val (x i) := by
  rw [toCompactlySupported_restrictedTensorLinearEquiv_tprod, Submodule.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, restrictedTensorHom_tprod_apply]
  simp [rescaleEquiv_apply]

private theorem restrictedTensorLinearEquiv_tprod_mul_tprod (f g : ∀ i, HeckeAlgebra (ν i))
    (hf : {i | f i ≠ normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite)
    (hg : {i | g i ≠ normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite) :
    restrictedTensorLinearEquiv hν hμ (RestrictedTensorAlgebra.tprod A _ f hf *
        RestrictedTensorAlgebra.tprod A _ g hg) =
      restrictedTensorLinearEquiv hν hμ (RestrictedTensorAlgebra.tprod A _ f hf) *
        restrictedTensorLinearEquiv hν hμ (RestrictedTensorAlgebra.tprod A _ g hg) := by
  rw [RestrictedTensorAlgebra.tprod_mul_tprod]
  ext x
  rw [restrictedTensorLinearEquiv_tprod_apply, toCompactlySupported_mul,
    toCompactlySupported_restrictedTensorLinearEquiv_tprod,
    toCompactlySupported_restrictedTensorLinearEquiv_tprod, map_smul, map_smul,
    LinearMap.smul_apply]
  simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [HaarMeasureWithValues.convolution_restrictedTensorHom_tprod_apply hν,
    ← mul_assoc _ (μ _), hμ.val_inv_mul, one_mul]
  -- In each factor, `ν i (U i) (f ⋆ g) = ν i (U i)⁻¹ ((ν i (U i) f) ⋆ (ν i (U i) g))`.
  congr! 3 with i
  simp [rescaleEquiv_apply, ← mul_assoc, (hν i).val_inv_mul]

/-- **The Hecke algebra of a restricted product is a restricted tensor product.** For Haar measures
`ν i` giving the compact open subgroups `U i` of `G i` invertible volumes, and a Haar measure `μ`
giving `∏ i, U i` an invertible volume, the Hecke algebra of `Πʳ i, [G i, U i]` with respect to `μ`
is the restricted tensor product of the Hecke algebras of the `G i` with respect to the idempotents
`e_{U i}`, as a nonunital `A`-algebra. A restricted pure tensor `⨂ₜ i, f i` corresponds to the
function `x ↦ μ(∏ i, U i)⁻¹ ∏ᶠ i, ν i (U i) f i (x i)`. -/
noncomputable def restrictedTensorEquiv :
    RestrictedTensorAlgebra A (fun i ↦ HeckeAlgebra (ν i))
      (fun i ↦ normalizedIndicator (ν i) (U i) (hU i) (hν i))
      (fun i ↦ isIdempotentElem_normalizedIndicator (hν i)) ≃ₐ[A] HeckeAlgebra μ :=
  { restrictedTensorLinearEquiv hν hμ with
    map_mul' := LinearMap.congr_fun₂
      (f := (LinearMap.mul A _).compr₂ (restrictedTensorLinearEquiv hν hμ).toLinearMap)
      (g := (LinearMap.mul A _).compl₁₂ (restrictedTensorLinearEquiv hν hμ).toLinearMap
        (restrictedTensorLinearEquiv hν hμ).toLinearMap) <|
      RestrictedTensorAlgebra.linearMap_ext_tprod fun f hf ↦
        RestrictedTensorAlgebra.linearMap_ext_tprod fun g hg ↦
          restrictedTensorLinearEquiv_tprod_mul_tprod hν hμ f g hf hg }

private theorem restrictedTensorEquiv_eq_restrictedTensorLinearEquiv
    (t : RestrictedTensorAlgebra A (fun i ↦ HeckeAlgebra (ν i))
      (fun i ↦ normalizedIndicator (ν i) (U i) (hU i) (hν i))
      (fun i ↦ isIdempotentElem_normalizedIndicator (hν i))) :
    restrictedTensorEquiv hν hμ t = restrictedTensorLinearEquiv hν hμ t :=
  (rfl)

/-- The function on `Πʳ i, [G i, U i]` of a restricted pure tensor `⨂ₜ i, f i` is
`x ↦ μ(∏ i, U i)⁻¹ ∏ᶠ i, ν i (U i) f i (x i)`. -/
@[simp]
theorem restrictedTensorEquiv_tprod_apply (f : ∀ i, HeckeAlgebra (ν i))
    (hf : {i | f i ≠ normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite) (x : Πʳ i, [G i, U i]) :
    (restrictedTensorEquiv hν hμ
      (RestrictedTensorAlgebra.tprod A _ f hf)).toCompactlySupported.val x =
      ↑hμ.unit⁻¹ * ∏ᶠ i, ν i ((U i).toCompactOpens (hU i)) *
        (f i).toCompactlySupported.val (x i) := by
  rw [restrictedTensorEquiv_eq_restrictedTensorLinearEquiv, restrictedTensorLinearEquiv_tprod_apply]

/-- The reference pure tensor `⨂ₜ i, e_{U i}` corresponds to the idempotent `e_{∏ i, U i}`. -/
@[simp]
theorem restrictedTensorEquiv_tprod_normalizedIndicator :
    restrictedTensorEquiv hν hμ (RestrictedTensorAlgebra.tprod A _
      (fun i ↦ normalizedIndicator (ν i) (U i) (hU i) (hν i)) (by simp)) =
      normalizedIndicator μ (integralOpenSubgroup U) (isCompact_integralOpenSubgroup hU) hμ := by
  refine toCompactlySupported_injective μ ?_
  rw [restrictedTensorEquiv_eq_restrictedTensorLinearEquiv,
    toCompactlySupported_restrictedTensorLinearEquiv_tprod]
  simp only [rescaleEquiv_normalizedIndicator, restrictedTensorHom_tprod_compactOpenIndicator]
  rw [normalizedIndicator_eq_smul, toCompactlySupported_smul]

/-- If `μ` is the product of the `ν i`, that is, almost all `ν i (U i)` are `1` and
`μ(∏ i, U i) = ∏ᶠ i, ν i (U i)`, then the function on `Πʳ i, [G i, U i]` of a restricted pure tensor
`⨂ₜ i, f i` is `x ↦ ∏ᶠ i, f i (x i)`. -/
theorem restrictedTensorEquiv_tprod_apply_of_eq_finprod
    (hν1 : ∀ᶠ i in cofinite, ν i ((U i).toCompactOpens (hU i)) = 1)
    (hμν : μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) =
      ∏ᶠ i, ν i ((U i).toCompactOpens (hU i))) (f : ∀ i, HeckeAlgebra (ν i))
    (hf : {i | f i ≠ normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite) (x : Πʳ i, [G i, U i]) :
    (restrictedTensorEquiv hν hμ
      (RestrictedTensorAlgebra.tprod A _ f hf)).toCompactlySupported.val x =
      ∏ᶠ i, (f i).toCompactlySupported.val (x i) := by
  rw [restrictedTensorEquiv_tprod_apply,
    finprod_mul_distrib (hasFiniteMulSupport_iff_eventually_eq_one.2 hν1) ?_, ← hμν,
    ← mul_assoc, hμ.val_inv_mul, one_mul]
  refine RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator
    (f := fun i ↦ ⇑(f i).toCompactlySupported.val)
    (((eventually_cofinite.2 hf).and hν1).mono fun i h ↦ funext fun y ↦ ?_) x
  have h1 : (hν i).unit = 1 := Units.ext ((hν i).unit_spec.trans h.2)
  rw [h.1, normalizedIndicator_apply, h1, inv_one, Units.val_one, Pi.one_def]

/-- **The Hecke algebra of a restricted product for the restricted product Haar measure.** For Haar
measures `m i` on the `G i` with `m i (U i) = 1` for almost all `i`, the isomorphism
`restrictedTensorEquiv` for the measure `restrictedHaar U m hm` sends a restricted pure tensor
`⨂ₜ i, f i` to the function `x ↦ ∏ᶠ i, f i (x i)`. -/
theorem restrictedTensorEquiv_restrictedHaar_tprod_apply [Countable ι]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] (𝕜 : Type*) [RCLike 𝕜]
    (hU : ∀ i, IsCompact (U i : Set (G i))) (m : ∀ i, Measure (G i)) [∀ i, (m i).IsHaarMeasure]
    (hm : ∀ᶠ i in cofinite, m i (U i) = 1)
    (f : ∀ i, HeckeAlgebra (HaarMeasureWithValues.ofMeasureRCLike 𝕜 (m i)))
    (hf : {i | f i ≠ normalizedIndicator _ (U i) (hU i)
      (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 (m i) (U i) (hU i))}.Finite)
    (x : Πʳ i, [G i, U i]) :
    (restrictedTensorEquiv (μ := HaarMeasureWithValues.ofMeasureRCLike 𝕜 (restrictedHaar U m hm))
      (fun i ↦ HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 (m i) (U i) (hU i))
      (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 _ _ (isCompact_integralOpenSubgroup hU))
      (RestrictedTensorAlgebra.tprod 𝕜 _ f hf)).toCompactlySupported.val x =
      ∏ᶠ i, (f i).toCompactlySupported.val (x i) := by
  have h1 : ∀ᶠ i in cofinite, HaarMeasureWithValues.ofMeasureRCLike 𝕜 (m i)
      ((U i).toCompactOpens (hU i)) = 1 := hm.mono fun i h ↦ by simp [Measure.real, h]
  have h2 := HaarMeasureWithValues.ofMeasureRCLike_restrictedHaar_integralOpenSubgroup hU 𝕜 m hm
  exact restrictedTensorEquiv_tprod_apply_of_eq_finprod
    (fun i ↦ HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 (m i) (U i) (hU i))
    (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 _ _ (isCompact_integralOpenSubgroup hU))
    h1 h2 f hf x

end HeckeAlgebra

end TauCeti
