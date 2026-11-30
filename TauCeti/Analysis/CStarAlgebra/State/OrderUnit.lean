/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.Normed.Order.OrderUnit.StateSpace
import TauCeti.Analysis.Convex.Combination
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Topology.Algebra.Module.Star

/-!
# C⋆-algebra states and order-unit states

For a unital C⋆-algebra `A` equipped with a compatible star order (`PartialOrder A` and
`StarOrderedRing A`), the C⋆-algebra state space `TauCeti.stateSpace A` is weak-* homeomorphic
to the real order-unit state space `TauCeti.OrderUnit.stateSpace (1 : selfAdjoint A)` via
restriction to `selfAdjoint A` and unique complex-linear extension along the Cartesian
decomposition `a = ℜ a + I • ℑ a`.

## Main definitions

* `TauCeti.OrderUnit.cstarStateSpaceHomeomorph`: the weak-* homeomorphism
  `TauCeti.stateSpace A ≃ₜ TauCeti.OrderUnit.stateSpace (1 : selfAdjoint A)`.

## Main results

* `TauCeti.OrderUnit.cstarStateSpaceHomeomorph_smul_add_smul`,
  `TauCeti.OrderUnit.cstarStateSpaceHomeomorph_centerMass` (and `_symm_` variants): preservation
  of real linear and barycentric (in particular convex) combinations.
* `TauCeti.OrderUnit.cstarStateSpaceHomeomorph_pullback`,
  `TauCeti.OrderUnit.cstarStateSpaceHomeomorph_symm_pullback`: naturality of the dictionary
  with respect to pulling back states along a unital star homomorphism and its real restriction
  to self-adjoint parts.

## References

* R. V. Kadison, *A representation theory for commutative topological algebra*, Mem. Amer. Math.
  Soc. **7** (1951).
* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. **4** (1999), 559–600, §1.
-/

public section

noncomputable section

open Set Topology
open scoped ComplexOrder ComplexStarModule

namespace TauCeti

namespace OrderUnit

section CStarStates

variable (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def cstarStateRestrictLinear : WeakDual ℂ A →ₗ[ℝ] WeakDual ℝ (selfAdjoint A) where
  toFun ψ := StrongDual.toWeakDual
    { toFun := fun a => (ψ a).re
      map_add' := fun a b => by simp
      map_smul' := fun r a => by
        simp [selfAdjoint.val_smul, ← Complex.coe_smul]
      cont := Complex.continuous_re.comp ((WeakDual.toStrongDual ψ).continuous.comp
        continuous_subtypeVal) }
  map_add' _ _ := DFunLike.ext _ _ fun _ => by simp
  map_smul' _ _ := DFunLike.ext _ _ fun _ => by simp [Complex.real_smul]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem cstarStateRestrictLinear_apply (ψ : WeakDual ℂ A) (a : selfAdjoint A) :
    cstarStateRestrictLinear A ψ a = (ψ a).re := rfl

private def cstarStateRestrict (ψ : TauCeti.stateSpace A) :
    OrderUnit.stateSpace (1 : selfAdjoint A) :=
  ⟨cstarStateRestrictLinear A ψ.val,
    OrderUnit.mem_stateSpace_iff.2 ⟨fun a b hab => by
      have hle : ψ.val (a : A) ≤ ψ.val (b : A) :=
        WeakDual.monotone_toStrongDual_of_map_nonneg
          (fun _ => TauCeti.map_nonneg_of_mem_stateSpace ψ.property) hab
      rw [← ofReal_re_apply_of_mem_stateSpace ψ.property a.property,
        ← ofReal_re_apply_of_mem_stateSpace ψ.property b.property, Complex.real_le_real] at hle
      simpa [cstarStateRestrictLinear_apply] using hle,
    by simp [cstarStateRestrictLinear_apply, TauCeti.map_one_of_mem_stateSpace ψ.property]⟩⟩

private theorem cstarStateRestrict_apply (ψ : TauCeti.stateSpace A) (a : selfAdjoint A) :
    (cstarStateRestrict A ψ).val a = (ψ.val a).re := (rfl)

omit [PartialOrder A] [StarOrderedRing A] in
private noncomputable def cstarStateExtendCLM (φ : WeakDual ℝ (selfAdjoint A)) : A →L[ℂ] ℂ where
  toFun a := (φ (ℜ a) : ℂ) + Complex.I * (φ (ℑ a) : ℂ)
  map_add' a b := by simp [map_add]; ring
  map_smul' z a := by
    have hre : φ (ℜ (z • a)) = z.re * φ (ℜ a) - z.im * φ (ℑ a) := by
      simp [realPart_smul, map_sub, map_smul]
    have him : φ (ℑ (z • a)) = z.re * φ (ℑ a) + z.im * φ (ℜ a) := by
      simp [imaginaryPart_smul, map_add, map_smul]
    apply Complex.ext <;> simp [hre, him]
  cont :=
    (Complex.continuous_ofReal.comp
      ((WeakDual.toStrongDual φ).continuous.comp (continuous_realPart A))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((WeakDual.toStrongDual φ).continuous.comp (continuous_imaginaryPart A))))

omit [PartialOrder A] [StarOrderedRing A] in
private theorem cstarStateExtendCLM_apply (φ : WeakDual ℝ (selfAdjoint A)) (a : A) :
    cstarStateExtendCLM A φ a = (φ (ℜ a) : ℂ) + Complex.I * (φ (ℑ a) : ℂ) := rfl

private def cstarStateExtendLinear : WeakDual ℝ (selfAdjoint A) →ₗ[ℝ] WeakDual ℂ A where
  toFun φ := StrongDual.toWeakDual (cstarStateExtendCLM A φ)
  map_add' _ _ := DFunLike.ext _ _ fun _ => by simp [cstarStateExtendCLM_apply]; ring
  map_smul' _ _ := DFunLike.ext _ _ fun _ => by
    simp [cstarStateExtendCLM_apply, Complex.real_smul]; ring

omit [PartialOrder A] [StarOrderedRing A] in
private theorem cstarStateExtendLinear_apply (φ : WeakDual ℝ (selfAdjoint A)) (a : A) :
    cstarStateExtendLinear A φ a = (φ (ℜ a) : ℂ) + Complex.I * (φ (ℑ a) : ℂ) := rfl

private def cstarStateExtend (φ : OrderUnit.stateSpace (1 : selfAdjoint A)) :
    TauCeti.stateSpace A :=
  ⟨cstarStateExtendLinear A φ.val,
    TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha => by
      have hsa : IsSelfAdjoint a := ha.isSelfAdjoint
      have him : ℑ a = 0 := hsa.imaginaryPart
      have hre : 0 ≤ ℜ a := by
        rw [← Subtype.coe_le_coe, hsa.coe_realPart, ZeroMemClass.coe_zero]
        exact ha
      have hre_nonneg : 0 ≤ φ.val (ℜ a) := map_nonneg_of_mem_stateSpace φ.property hre
      simpa [cstarStateExtendLinear_apply, him, Complex.le_def] using hre_nonneg,
    by
      have hre : ℜ (1 : A) = (1 : selfAdjoint A) :=
        selfAdjoint.realPart_coe (x := (1 : selfAdjoint A))
      have him : ℑ (1 : A) = 0 := selfAdjoint.imaginaryPart_coe (x := (1 : selfAdjoint A))
      simp [cstarStateExtendLinear_apply, hre, him,
        OrderUnit.apply_eq_one_of_mem_stateSpace φ.property]⟩⟩

private theorem cstarStateExtend_apply (φ : OrderUnit.stateSpace (1 : selfAdjoint A)) (a : A) :
    (cstarStateExtend A φ).val a = (φ.val (ℜ a) : ℂ) + Complex.I * (φ.val (ℑ a) : ℂ) := (rfl)

/-- Restriction to `selfAdjoint A` and unique complex-linear extension via `a = ℜ a + I • ℑ a`
form a weak-* homeomorphism between the C⋆-states `TauCeti.stateSpace A` of a unital
C⋆-algebra `A` (equipped with a compatible star order, supplied as `PartialOrder A` and
`StarOrderedRing A`) and the real order-unit states
`TauCeti.OrderUnit.stateSpace (1 : selfAdjoint A)`. -/
def cstarStateSpaceHomeomorph :
    TauCeti.stateSpace A ≃ₜ OrderUnit.stateSpace (1 : selfAdjoint A) where
  toFun := cstarStateRestrict A
  invFun := cstarStateExtend A
  left_inv ψ := by
    apply Subtype.ext
    apply DFunLike.ext
    intro a
    have hdecomp : ψ.val a = ψ.val (ℜ a) + Complex.I * ψ.val (ℑ a) := by
      simpa only [map_add, map_smul, smul_eq_mul] using
        congrArg ψ.val (realPart_add_I_smul_imaginaryPart a).symm
    simp only [cstarStateExtend_apply, cstarStateRestrict_apply,
      ofReal_re_apply_of_mem_stateSpace ψ.property (ℜ a).property,
      ofReal_re_apply_of_mem_stateSpace ψ.property (ℑ a).property, hdecomp]
  right_inv φ := Subtype.ext <| DFunLike.ext _ _ fun _ => by
    simp [cstarStateRestrict_apply, cstarStateExtend_apply]
  continuous_toFun := continuous_induced_rng.mpr <|
    WeakDual.continuous_of_continuous_eval fun a => by
      simpa only [Function.comp_def, cstarStateRestrict_apply] using
        Complex.continuous_re.comp ((WeakDual.eval_continuous (a : A)).comp continuous_subtypeVal)
  continuous_invFun := continuous_induced_rng.mpr <|
    WeakDual.continuous_of_continuous_eval fun a => by
      simpa only [Function.comp_def, Pi.add_def, Pi.mul_def, cstarStateExtend_apply] using
        (Complex.continuous_ofReal.comp (continuous_eval_stateSpace (ℜ a))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_eval_stateSpace (ℑ a))))

private theorem cstarStateSpaceHomeomorph_val (ψ : TauCeti.stateSpace A) :
    (cstarStateSpaceHomeomorph A ψ).val = cstarStateRestrictLinear A ψ.val :=
  rfl

private theorem cstarStateSpaceHomeomorph_symm_val
    (φ : OrderUnit.stateSpace (1 : selfAdjoint A)) :
    ((cstarStateSpaceHomeomorph A).symm φ).val = cstarStateExtendLinear A φ.val :=
  rfl

@[simp]
theorem cstarStateSpaceHomeomorph_apply (ψ : TauCeti.stateSpace A) (a : selfAdjoint A) :
    (cstarStateSpaceHomeomorph A ψ).val a = (ψ.val a).re :=
  cstarStateRestrict_apply A ψ a

@[simp]
theorem cstarStateSpaceHomeomorph_symm_apply (φ : OrderUnit.stateSpace (1 : selfAdjoint A))
    (a : A) :
    ((cstarStateSpaceHomeomorph A).symm φ).val a =
      (φ.val (ℜ a) : ℂ) + Complex.I * (φ.val (ℑ a) : ℂ) :=
  cstarStateExtend_apply A φ a

/-- `cstarStateSpaceHomeomorph A` preserves real linear combinations (and in particular convex
combinations) that remain in `TauCeti.stateSpace A`. -/
theorem cstarStateSpaceHomeomorph_smul_add_smul {ψ₁ ψ₂ : TauCeti.stateSpace A} {s t : ℝ}
    (h : s • ψ₁.val + t • ψ₂.val ∈ TauCeti.stateSpace A) :
    (cstarStateSpaceHomeomorph A ⟨s • ψ₁.val + t • ψ₂.val, h⟩).val =
      s • (cstarStateSpaceHomeomorph A ψ₁).val + t • (cstarStateSpaceHomeomorph A ψ₂).val := by
  simp [cstarStateSpaceHomeomorph_val]

/-- `cstarStateSpaceHomeomorph A` preserves finite barycentric (and in particular convex)
combinations that remain in `TauCeti.stateSpace A`. -/
theorem cstarStateSpaceHomeomorph_centerMass {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (ψ : ι → TauCeti.stateSpace A)
    (h : t.centerMass w (fun i => (ψ i).val) ∈ TauCeti.stateSpace A) :
    (cstarStateSpaceHomeomorph A ⟨t.centerMass w (fun i => (ψ i).val), h⟩).val =
      t.centerMass w (fun i => (cstarStateSpaceHomeomorph A (ψ i)).val) := by
  simp [cstarStateSpaceHomeomorph_val, LinearMap.map_centerMass]

/-- `(cstarStateSpaceHomeomorph A).symm` preserves real linear combinations (and in particular
convex combinations) that remain in `OrderUnit.stateSpace (1 : selfAdjoint A)`. -/
theorem cstarStateSpaceHomeomorph_symm_smul_add_smul
    {φ₁ φ₂ : OrderUnit.stateSpace (1 : selfAdjoint A)} {s t : ℝ}
    (h : s • φ₁.val + t • φ₂.val ∈ OrderUnit.stateSpace (1 : selfAdjoint A)) :
    ((cstarStateSpaceHomeomorph A).symm ⟨s • φ₁.val + t • φ₂.val, h⟩).val =
      s • ((cstarStateSpaceHomeomorph A).symm φ₁).val +
        t • ((cstarStateSpaceHomeomorph A).symm φ₂).val := by
  simp [cstarStateSpaceHomeomorph_symm_val]

/-- `(cstarStateSpaceHomeomorph A).symm` preserves finite barycentric (and in particular convex)
combinations that remain in `OrderUnit.stateSpace (1 : selfAdjoint A)`. -/
theorem cstarStateSpaceHomeomorph_symm_centerMass {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (φ : ι → OrderUnit.stateSpace (1 : selfAdjoint A))
    (h : t.centerMass w (fun i => (φ i).val) ∈ OrderUnit.stateSpace (1 : selfAdjoint A)) :
    ((cstarStateSpaceHomeomorph A).symm ⟨t.centerMass w (fun i => (φ i).val), h⟩).val =
      t.centerMass w (fun i => ((cstarStateSpaceHomeomorph A).symm (φ i)).val) := by
  simp [cstarStateSpaceHomeomorph_symm_val, LinearMap.map_centerMass]

/-- **Naturality of the C⋆/order-unit state dictionary:** `cstarStateSpaceHomeomorph` commutes
with pulling back states along a unital star homomorphism `f : A → B` and its real restriction
`NonUnitalStarAlgHom.selfAdjointContinuousLinearMap f`. -/
theorem cstarStateSpaceHomeomorph_pullback {B F : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [FunLike F A B] [AlgHomClass F ℂ A B] [StarHomClass F A B]
    (f : F) (ψ : TauCeti.stateSpace B) :
    cstarStateSpaceHomeomorph A
        ⟨pullbackFunctional A f ψ.val,
          (by exact mapsTo_pullbackFunctional_stateSpace f ψ.property)⟩ =
      OrderUnit.statePullback (NonUnitalStarAlgHom.selfAdjointContinuousLinearMap f)
        (NonUnitalStarAlgHom.monotone_selfAdjointContinuousLinearMap f)
        (NonUnitalStarAlgHom.selfAdjointContinuousLinearMap_one f)
        (cstarStateSpaceHomeomorph B ψ) := by
  refine Subtype.ext <| DFunLike.ext _ _ fun a => ?_
  simp [pullbackFunctional_apply]

/-- Inverse form of `cstarStateSpaceHomeomorph_pullback`: `(cstarStateSpaceHomeomorph _).symm`
intertwines `OrderUnit.statePullback` along
`NonUnitalStarAlgHom.selfAdjointContinuousLinearMap f` with `pullbackFunctional` along `f`. -/
theorem cstarStateSpaceHomeomorph_symm_pullback {B F : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [FunLike F A B] [AlgHomClass F ℂ A B] [StarHomClass F A B]
    (f : F) (φ : OrderUnit.stateSpace (1 : selfAdjoint B)) :
    (cstarStateSpaceHomeomorph A).symm
        (OrderUnit.statePullback (NonUnitalStarAlgHom.selfAdjointContinuousLinearMap f)
          (NonUnitalStarAlgHom.monotone_selfAdjointContinuousLinearMap f)
          (NonUnitalStarAlgHom.selfAdjointContinuousLinearMap_one f) φ) =
      ⟨pullbackFunctional A f ((cstarStateSpaceHomeomorph B).symm φ).val,
        (by
          exact mapsTo_pullbackFunctional_stateSpace f
            ((cstarStateSpaceHomeomorph B).symm φ).property)⟩ := by
  symm
  rw [(cstarStateSpaceHomeomorph A).eq_symm_apply]
  simpa using cstarStateSpaceHomeomorph_pullback A f ((cstarStateSpaceHomeomorph B).symm φ)

end CStarStates

end OrderUnit

end TauCeti
