/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.HomogeneousComponent
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Multiplication
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective

/-!
# Exterior powers as comodules

The homogeneous exterior powers of a right comodule over a commutative bialgebra are
comodules in their own right. The grading splits their inclusions into the exterior
algebra, so no flatness assumption on the bialgebra is needed. Mathlib's finite-generation
instance makes these finite comodules whenever the original module is finite.

The inclusion, the exterior multiplication and maps induced by comodule morphisms are
equivariant. The wedge formula for the point action describes this finite representation inside
the scalar extension of the exterior algebra. It is the homogeneous representation used to
replace a subspace stabilizer by the stabilizer of its top exterior line.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 4.27 and Lemma 4.28.

The construction is `TauCeti.Comodule.homogeneousComponent` for the exterior grading, which replaces
the flatness used in `TauCeti.Algebra.Coalgebra.Subcomodule.Induced`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H M N P : Type*} [CommRing R] [CommSemiring H] [Bialgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]
  [AddCommGroup N] [Module R N] [Comodule R H N]
  [AddCommGroup P] [Module R P] [Comodule R H P]

attribute [local instance] exteriorAlgebra

variable (R H M) in
/-- The coaction on the `n`th exterior power, obtained by restricting the multiplicative
coaction on the exterior algebra to its homogeneous degree `n`. -/
noncomputable def exteriorPowerCoact (n : ℕ) :
    (⋀[R]^n M) →ₗ[R] (⋀[R]^n M) ⊗[R] H :=
  homogeneousComponentCoact (fun i : ℕ ↦ ⋀[R]^i M) n fun _ hx ↦
    exteriorAlgebraCoact_mem_decomposeTensor hx

/-- Including the exterior-power coaction recovers the coaction on the exterior algebra. -/
@[simp]
theorem subtype_rTensor_exteriorPowerCoact (n : ℕ) (x : ⋀[R]^n M) :
    (⋀[R]^n M).subtype.rTensor H (exteriorPowerCoact R H M n x) =
      exteriorAlgebraCoact R H M x :=
  subtype_rTensor_homogeneousComponentCoact (fun i : ℕ ↦ ⋀[R]^i M) n _ x

/-- The coaction on the zeroth exterior power is trivial. -/
@[simp]
theorem exteriorPowerCoact_zero (x : ⋀[R]^0 M) : exteriorPowerCoact R H M 0 x = x ⊗ₜ 1 := by
  apply DirectSum.subtype_rTensor_injective (fun i : ℕ ↦ ⋀[R]^i M) H 0
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp
    ((pow_zero (LinearMap.range (ExteriorAlgebra.ι (M := M) R))).le x.property)
  simp [← hr, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul']

variable (R H M) in
/-- The `n`th exterior power of a comodule. This is not a global instance: select it
explicitly, as with `Comodule.exteriorAlgebra`. No flatness hypothesis on `H` is needed. -/
@[implicit_reducible]
noncomputable def exteriorPower (n : ℕ) : Comodule R H (⋀[R]^n M) :=
  homogeneousComponent (fun i : ℕ ↦ ⋀[R]^i M) n fun _ hx ↦
    exteriorAlgebraCoact_mem_decomposeTensor hx

attribute [local instance] exteriorPower

/-- The exterior-power comodule has the homogeneous restriction coaction. -/
@[simp]
theorem exteriorPower_coact (n : ℕ) :
    coact (R := R) (C := H) (M := ⋀[R]^n M) = exteriorPowerCoact R H M n :=
  homogeneousComponent_coact (fun i : ℕ ↦ ⋀[R]^i M) n _

namespace Hom

variable (R H M) in
/-- The inclusion of a homogeneous exterior power into the exterior algebra, as a
comodule morphism. -/
noncomputable def exteriorPowerSubtype (n : ℕ) : Hom R H (⋀[R]^n M) (ExteriorAlgebra R M) :=
  homogeneousComponentSubtype (fun i : ℕ ↦ ⋀[R]^i M) n _

@[simp]
theorem exteriorPowerSubtype_toLinearMap (n : ℕ) :
    (exteriorPowerSubtype R H M n).toLinearMap = (⋀[R]^n M).subtype :=
  homogeneousComponentSubtype_toLinearMap (fun i : ℕ ↦ ⋀[R]^i M) n _

@[simp]
theorem exteriorPowerSubtype_apply (n : ℕ) (x : ⋀[R]^n M) :
    exteriorPowerSubtype R H M n x = (x : ExteriorAlgebra R M) :=
  homogeneousComponentSubtype_apply (fun i : ℕ ↦ ⋀[R]^i M) n _ x

/-- The map of exterior powers induced by a comodule morphism, with Mathlib's
`exteriorPower.map` as its underlying linear map. -/
noncomputable def exteriorPowerMap (n : ℕ) (f : Hom R H M N) :
    Hom R H (⋀[R]^n M) (⋀[R]^n N) where
  toLinearMap := _root_.exteriorPower.map n f.toLinearMap
  map_coact := map_coact_of_comp_eq ((exteriorAlgebraMap f).comp (exteriorPowerSubtype R H M n))
    (exteriorPowerSubtype R H N n)
    (by simpa using DirectSum.subtype_rTensor_injective (fun i : ℕ ↦ ⋀[R]^i N) H n)
    (by simp [_root_.exteriorPower.subtype_comp_map_eq])

@[simp]
theorem exteriorPowerMap_toLinearMap (n : ℕ) (f : Hom R H M N) :
    (exteriorPowerMap n f).toLinearMap = _root_.exteriorPower.map n f.toLinearMap :=
  (rfl)

@[simp]
theorem exteriorPowerMap_apply (n : ℕ) (f : Hom R H M N) (x : ⋀[R]^n M) :
    exteriorPowerMap n f x = _root_.exteriorPower.map n f.toLinearMap x :=
  (rfl)

/-- Exterior-power maps preserve identity morphisms. -/
theorem exteriorPowerMap_id (n : ℕ) : exteriorPowerMap n (id R H M) = id R H (⋀[R]^n M) := by
  apply Hom.toLinearMap_injective
  simp

/-- Exterior-power maps preserve composition. -/
@[simp]
theorem exteriorPowerMap_comp (n : ℕ) (g : Hom R H N P) (f : Hom R H M N) :
    exteriorPowerMap n (g.comp f) = (exteriorPowerMap n g).comp (exteriorPowerMap n f) := by
  apply Hom.toLinearMap_injective
  simp

/-- Exterior-power maps commute with their homogeneous inclusions. -/
@[simp]
theorem exteriorPowerSubtype_comp_exteriorPowerMap (n : ℕ) (f : Hom R H M N) :
    (exteriorPowerSubtype R H N n).comp (exteriorPowerMap n f) =
      (exteriorAlgebraMap f).comp (exteriorPowerSubtype R H M n) := by
  apply Hom.toLinearMap_injective
  simpa only [comp_toLinearMap, exteriorPowerSubtype_toLinearMap,
    exteriorPowerMap_toLinearMap, exteriorAlgebraMap_toLinearMap] using
    _root_.exteriorPower.subtype_comp_map_eq f.toLinearMap

section Wedge

attribute [local instance] tensor

variable (R H M) in
/-- Exterior multiplication `M ⊗ ⋀ⁿ M → ⋀ⁿ⁺¹ M`, `m ⊗ x ↦ m ∧ x`, as a comodule morphism. -/
noncomputable def exteriorPowerWedge (n : ℕ) : Hom R H (M ⊗[R] ⋀[R]^n M) (⋀[R]^(n + 1) M) where
  toLinearMap := TensorProduct.lift (ExteriorAlgebra.wedgeLeftₗ R M n)
  map_coact := by
    -- In the exterior algebra, exterior multiplication is the multiplication of a comodule algebra.
    have h :=
      letI c := (isRightComoduleAlgebra_exteriorAlgebra R H M).toComoduleAlgebra
      letI := c.toComodule
      (ComoduleAlgebra.mulHom R H (ExteriorAlgebra R M)).map_coact
    rw [ComoduleAlgebra.mulHom_toLinearMap,
      IsRightComoduleAlgebra.toComoduleAlgebra_toComodule] at h
    let μ : Hom R H (ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R M) (ExteriorAlgebra R M) := ⟨_, h⟩
    exact map_coact_of_comp_eq
      (μ.comp (tensorMap (exteriorAlgebraι R H M) (exteriorPowerSubtype R H M n)))
      (exteriorPowerSubtype R H M (n + 1))
      (by simpa using DirectSum.subtype_rTensor_injective (fun i : ℕ ↦ ⋀[R]^i M) H (n + 1))
      (TensorProduct.ext' fun m x ↦ by simp [μ])

@[simp]
theorem exteriorPowerWedge_toLinearMap (n : ℕ) : (exteriorPowerWedge R H M n).toLinearMap =
    TensorProduct.lift (ExteriorAlgebra.wedgeLeftₗ R M n) :=
  (rfl)

@[simp]
theorem exteriorPowerWedge_tmul (n : ℕ) (m : M) (x : ⋀[R]^n M) :
    exteriorPowerWedge R H M n (m ⊗ₜ x) = ExteriorAlgebra.wedgeLeft m n x := by
  simp [exteriorPowerWedge, ← Hom.coe_toLinearMap]

end Wedge

end Hom

section Points

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- In the scalar-extended exterior algebra, a point acts on a pure wedge by acting on
each generator and multiplying. This describes the point action on the finite-degree
comodule, including degree zero and nonreduced value algebras. -/
theorem baseChange_subtype_endOfPoint_ιMulti (n : ℕ) (g : H →ₐ[R] A)
    (a : A) (v : Fin n → M) :
    (⋀[R]^n M).subtype.baseChange A
        (endOfPoint (⋀[R]^n M) g (a ⊗ₜ[R] _root_.exteriorPower.ιMulti R n v)) =
      a • (List.ofFn fun i ↦
        (ExteriorAlgebra.ι R).baseChange A (endOfPoint M g (1 ⊗ₜ[R] v i))).prod := by
  have hsub := LinearMap.congr_fun
    (baseChange_comp_endOfPoint (Hom.exteriorPowerSubtype R H M n) g)
    (a ⊗ₜ[R] _root_.exteriorPower.ιMulti R n v)
  simp only [LinearMap.comp_apply, Hom.exteriorPowerSubtype_toLinearMap,
    LinearMap.baseChange_tmul, Submodule.subtype_apply,
    _root_.exteriorPower.ιMulti_apply_coe] at hsub
  have ht (x : ExteriorAlgebra R M) : a ⊗ₜ[R] x = a • (1 ⊗ₜ[R] x) := by
    simp [TensorProduct.smul_tmul', smul_eq_mul]
  rw [hsub, ← (isRightComoduleAlgebra_exteriorAlgebra R H M).endOfPointAlgHom_apply, ht, map_smul]
  congr 1
  have hι (m : M) :
      (isRightComoduleAlgebra_exteriorAlgebra R H M).endOfPointAlgHom g
          (1 ⊗ₜ[R] ExteriorAlgebra.ι R m) =
        (ExteriorAlgebra.ι R).baseChange A (endOfPoint M g (1 ⊗ₜ[R] m)) := by
    have h := LinearMap.congr_fun
      (baseChange_comp_endOfPoint (Hom.exteriorAlgebraι R H M) g) (1 ⊗ₜ[R] m)
    simpa only [LinearMap.comp_apply, Hom.exteriorAlgebraι_toLinearMap,
      LinearMap.baseChange_tmul, IsRightComoduleAlgebra.endOfPointAlgHom_apply] using h.symm
  rw [ExteriorAlgebra.ιMulti_apply]
  -- `includeRight` is the multiplicative map `x ↦ 1 ⊗ x`.
  have hprod := map_list_prod
    (((isRightComoduleAlgebra_exteriorAlgebra R H M).endOfPointAlgHom g).restrictScalars R |>.comp
      (Algebra.TensorProduct.includeRight (R := R) (A := A)))
    (List.ofFn fun i ↦ ExteriorAlgebra.ι R (v i))
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, List.map_ofFn, Function.comp_def, hι] using hprod

end Points

end TauCeti.Comodule
