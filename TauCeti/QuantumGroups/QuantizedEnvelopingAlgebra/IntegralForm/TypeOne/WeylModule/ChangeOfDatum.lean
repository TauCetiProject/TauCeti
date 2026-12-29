/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.ChangeOfDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.ChangeOfDatum

/-!
# Change of root datum on `Δ(λ)` and `L(λ)`

Let `φ : D → D'` be a morphism of Cartan data, with transpose `φ^* : X' → X` on weights, and let
`λ ∈ X'`. This file shows that the restrictions of the modules `Δ(λ)` and `L(λ)` along
`U_k(D) → U_k(D')` are `Δ(φ^* λ)` and `L(φ^* λ)`. This holds for every Cartan datum, not only in
finite type, over every field `k` and for every `q ∈ kˣ`. The map `φ^*` need not be injective or
surjective, and `λ` need not be dominant: `λ` is dominant if and only if `φ^* λ` is, and the modules
are zero for the other `λ`.

For `L(λ)`, the restriction of `L(λ)` is a simple quotient of the restriction `Δ(φ^* λ)` of `Δ(λ)`,
and `Δ(φ^* λ)` has only one simple quotient.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleWeightMapEquiv`: the isomorphism
  `Δ(φ^* λ) ≃ Δ(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.simpleModuleWeightMapEquiv`: the isomorphism
  `L(φ^* λ) ≃ L(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleWeightMapEquiv_smul` and
  `TauCeti.QuantizedEnvelopingAlgebra.simpleModuleWeightMapEquiv_smul`: the isomorphisms carry the
  action of `x ∈ U_k(D)` to the action of its image in `U_k(D')`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.nonempty_changeOfDatum_simpleObject_iso`: the
  functor `Rep_q(D') ⥤ Rep_q(D)` maps `L(λ)` to `L(φ^* λ)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2 and §31.1.
-/

public section

open CategoryTheory LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

section Module

variable {ι X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [DecidableEq ι] {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} (k : Type*) [Field k]
  [Algebra ℤ[T;T⁻¹] k] (φ : CartanDatum.Hom D D') (lam : X')

/-! ### The modules `Δ(λ)` -/

private theorem bijective_baseChange_weylLatticeWeightMapHom : Function.Bijective
    ((weylLatticeWeightMapHom (FractionRing ℤ[T;T⁻¹]) φ lam).baseChange k) := by
  by_cases hlam : D'.IsDominant lam
  · exact ((LinearEquiv.ofBijective _ (weylLatticeWeightMapHom_bijective φ hlam)).baseChange
      ℤ[T;T⁻¹] k _ _).bijective
  · have : Subsingleton (weylModule D' k lam) := subsingleton_weylModule_of_not_isDominant hlam
    have : Subsingleton (weylModule D k (φ.weightMap lam)) :=
      subsingleton_weylModule_of_not_isDominant (mt φ.isDominant_weightMap_iff.mp hlam)
    exact ⟨Function.injective_of_subsingleton _, fun m => ⟨0, Subsingleton.elim _ _⟩⟩

/-- **`Δ(φ^* λ)` is the restriction of `Δ(λ)`** along `U_k(D) → U_k(D')`, by `1 ⊗ v_(φ^* λ) ↦
1 ⊗ v_λ`. The weight `λ` need not be dominant. -/
noncomputable def weylModuleWeightMapEquiv :
    weylModule D k (φ.weightMap lam) ≃ₗ[k] weylModule D' k lam :=
  LinearEquiv.ofBijective _ (bijective_baseChange_weylLatticeWeightMapHom k φ lam)

variable {k lam}

/-- The isomorphism `Δ(φ^* λ) ≃ Δ(λ)` maps the generator to the generator. -/
@[simp]
theorem weylModuleWeightMapEquiv_highestVector :
    weylModuleWeightMapEquiv k φ lam (weylModuleHighestVector D k (φ.weightMap lam)) =
      weylModuleHighestVector D' k lam := by
  rw [weylModuleHighestVector_def, weylModuleHighestVector_def, weylModuleWeightMapEquiv,
    LinearEquiv.ofBijective_apply, LinearMap.baseChange_tmul,
    weylLatticeWeightMapHom_highestVector]

/-- The isomorphism `Δ(φ^* λ) ≃ Δ(λ)` carries the action of `x ∈ U_k(D)` to the action of its image
in `U_k(D')`. -/
@[simp]
theorem weylModuleWeightMapEquiv_smul (x : IntegralFormBaseChange D k)
    (m : weylModule D k (φ.weightMap lam)) :
    weylModuleWeightMapEquiv k φ lam (x • m) =
      specializedFormMap k φ x • weylModuleWeightMapEquiv k φ lam m := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_smul, map_add, hx, hy]
  | tmul r x =>
    induction m using TensorProduct.inductionOn with
    | add m n hm hn => simp only [smul_add, map_add, hm, hn]
    | tmul s w =>
      simp only [weylModuleWeightMapEquiv, LinearEquiv.ofBijective_apply]
      rw [CentralBaseChange.tmul_smul_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        weylLatticeWeightMapHom_smul, specializedFormMap_tmul, CentralBaseChange.tmul_smul_tmul]

/-! ### The modules `L(λ)` -/

/-- The isomorphism `Δ(φ^* λ) ≃ Δ(λ)` identifies the Jacobson radicals, although `U_k(D)` and
`U_k(D')` are different algebras. -/
theorem weylModuleWeightMapEquiv_mem_jacobson_iff {m : weylModule D k (φ.weightMap lam)} :
    weylModuleWeightMapEquiv k φ lam m ∈
        Module.jacobson (IntegralFormBaseChange D' k) (weylModule D' k lam) ↔
      m ∈ Module.jacobson (IntegralFormBaseChange D k) (weylModule D k (φ.weightMap lam)) := by
  classical
  by_cases hlam : D'.IsDominant lam
  · -- Let `U_k(D)` act on `L(λ)` through `U_k(D')`. Then `L(λ)` is a simple quotient of `Δ(φ^* λ)`.
    let _ : Module (IntegralFormBaseChange D k) (simpleModule D' k lam) :=
      Module.compHom _ (specializedFormMap k φ).toRingHom
    have hsmul (x : IntegralFormBaseChange D k) (m : simpleModule D' k lam) :
        x • m = specializedFormMap k φ x • m := rfl
    have : IsScalarTower k (IntegralFormBaseChange D k) (simpleModule D' k lam) :=
      .of_algebraMap_smul fun a m => by rw [hsmul, AlgHom.commutes, algebraMap_smul]
    have : IsSimpleModule (IntegralFormBaseChange D k) (simpleModule D' k lam) :=
      (satisfiesWeightLaws_simpleModule.isTypeOne.isSimpleModule_iff_of_specializedFormMap φ
        (.refl k _) hsmul).mpr (isSimpleModule_simpleModule k hlam)
    let g : weylModule D k (φ.weightMap lam) →ₗ[IntegralFormBaseChange D k]
        simpleModule D' k lam :=
      { toFun := fun m => Submodule.Quotient.mk (weylModuleWeightMapEquiv k φ lam m)
        map_add' := fun m n => by rw [map_add, Submodule.Quotient.mk_add]
        map_smul' := fun x m => by
          rw [weylModuleWeightMapEquiv_smul, Submodule.Quotient.mk_smul, RingHom.id_apply, hsmul] }
    have hg : Function.Surjective g :=
      (Submodule.Quotient.mk_surjective _).comp (weylModuleWeightMapEquiv k φ lam).surjective
    rw [← ker_eq_jacobson_weylModule_of_surjective hg, LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  · have := subsingleton_weylModule_of_not_isDominant (k := k) hlam
    have := subsingleton_weylModule_of_not_isDominant (k := k)
      (mt φ.isDominant_weightMap_iff.mp hlam)
    rw [Subsingleton.elim m 0, map_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)

variable (k lam) in
/-- **`L(φ^* λ)` is the restriction of `L(λ)`** along `U_k(D) → U_k(D')`, by the isomorphism induced
by `Δ(φ^* λ) ≃ Δ(λ)`. The weight `λ` need not be dominant. -/
noncomputable def simpleModuleWeightMapEquiv :
    simpleModule D k (φ.weightMap lam) ≃ₗ[k] simpleModule D' k lam :=
  (Submodule.Quotient.restrictScalarsEquiv k _).symm ≪≫ₗ
    Submodule.Quotient.equiv ((Module.jacobson _ _).restrictScalars k)
      ((Module.jacobson _ _).restrictScalars k) (weylModuleWeightMapEquiv k φ lam) (by
        ext m
        rw [Submodule.mem_map_equiv, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem,
          ← weylModuleWeightMapEquiv_mem_jacobson_iff, LinearEquiv.apply_symm_apply]) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv k _

/-- The isomorphism `L(φ^* λ) ≃ L(λ)` is induced by the isomorphism `Δ(φ^* λ) ≃ Δ(λ)`. -/
@[simp]
theorem simpleModuleWeightMapEquiv_mk (m : weylModule D k (φ.weightMap lam)) :
    simpleModuleWeightMapEquiv k φ lam (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (weylModuleWeightMapEquiv k φ lam m) :=
  (rfl)

/-- The isomorphism `L(φ^* λ) ≃ L(λ)` maps the generator to the generator. -/
@[simp]
theorem simpleModuleWeightMapEquiv_highestVector :
    simpleModuleWeightMapEquiv k φ lam (simpleModuleHighestVector D k (φ.weightMap lam)) =
      simpleModuleHighestVector D' k lam := by
  rw [← mk_weylModuleHighestVector, simpleModuleWeightMapEquiv_mk,
    weylModuleWeightMapEquiv_highestVector, mk_weylModuleHighestVector]

/-- The isomorphism `L(φ^* λ) ≃ L(λ)` carries the action of `x ∈ U_k(D)` to the action of its image
in `U_k(D')`. -/
@[simp]
theorem simpleModuleWeightMapEquiv_smul (x : IntegralFormBaseChange D k)
    (m : simpleModule D k (φ.weightMap lam)) :
    simpleModuleWeightMapEquiv k φ lam (x • m) =
      specializedFormMap k φ x • simpleModuleWeightMapEquiv k φ lam m := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, simpleModuleWeightMapEquiv_mk, simpleModuleWeightMapEquiv_mk,
    weylModuleWeightMapEquiv_smul, Submodule.Quotient.mk_smul]

end Module

/-! ### The objects `L(λ)` -/

namespace TypeOneModuleCat

universe u v w w'

variable {ι : Type v} {X Y : Type w} {X' Y' : Type w'} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] [DecidableEq ι] [DecidableEq X] [DecidableEq X']
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]
  (φ : CartanDatum.Hom D D')

/-- **Change of root datum maps the object `L(λ)` of `Rep_q(D')` to the object `L(φ^* λ)` of
`Rep_q(D)`**, when `L(λ)` and `L(φ^* λ)` are finite-dimensional. Each of these two conditions
implies the other, by `simpleModuleWeightMapEquiv`. -/
theorem nonempty_changeOfDatum_simpleObject_iso (lam : X') [Module.Finite k (simpleModule D' k lam)]
    [Module.Finite k (simpleModule D k (φ.weightMap lam))] :
    Nonempty ((changeOfDatum k φ).obj (simpleObject D' k lam) ≅
      simpleObject D k (φ.weightMap lam)) := by
  let e : simpleModule D k (φ.weightMap lam) ≃ₗ[k]
      ((changeOfDatum k φ).obj (simpleObject D' k lam)).obj :=
    simpleModuleWeightMapEquiv k φ lam ≪≫ₗ (simpleObjectEquiv D' k lam).symm.restrictScalars k ≪≫ₗ
      (changeOfDatumEquiv k φ (simpleObject D' k lam)).symm
  have he (x : IntegralFormBaseChange D k) (m : simpleModule D k (φ.weightMap lam)) :
      e (x • m) = x • e m := by
    simp only [e, LinearEquiv.trans_apply, simpleModuleWeightMapEquiv_smul,
      LinearEquiv.restrictScalars_apply, map_smul, changeOfDatumEquiv_symm_smul]
  exact (nonempty_iso_iff _ _).mpr
    ⟨(simpleObjectEquiv D k (φ.weightMap lam) ≪≫ₗ { e with map_smul' := he }).symm⟩

end TypeOneModuleCat

end TauCeti.QuantizedEnvelopingAlgebra
