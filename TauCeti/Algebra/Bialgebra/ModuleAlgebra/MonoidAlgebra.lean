/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.Hom.Basic
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Compatibility
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Module algebras over monoid algebras

A monoid acting by algebra endomorphisms makes the algebra a module algebra over `R[M]`.
Smash compatibility can be tested on the basis elements `single m 1`.

* `TauCeti.LeftModuleAlgebra.ofMonoidHom φ`: the `R[M]`-module algebra structure of an action by
  algebra endomorphisms.
* `TauCeti.LeftModuleAlgebra.ofBialgMonoidHom φ`: the same for an action by bialgebra
  endomorphisms.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra TensorProduct MonoidAlgebra

namespace TauCeti

namespace LeftModuleAlgebra

variable {R M A : Type*} [CommSemiring R] [Monoid M] [Semiring A] [Algebra R A]

/-- The module algebra structure of `A` over the monoid algebra `R[M]` defined by an action of
`M` on `A` by algebra endomorphisms: `single m r` acts as `r • φ m`. -/
noncomputable def ofMonoidHom (φ : M →* (A →ₐ[R] A)) : LeftModuleAlgebra R R[M] A where
  action := MonoidAlgebra.lift R (Module.End R A) M (AlgHom.toEnd.comp φ)
  action_one x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, add_smul]
    | single m r => simp
  action_mul x a b := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, map_add]
    | single m r => simp [Module.endTensorEndAlgHom_apply]

/-- The element `single m r` of `R[M]` acts as `r • φ m`. -/
@[simp]
theorem ofMonoidHom_action_single (φ : M →* (A →ₐ[R] A)) (m : M) (r : R) (a : A) :
    (ofMonoidHom φ).action (single m r) a = r • φ m a := by
  simp [ofMonoidHom]

/-- The comultiplication of `single m 1` in `R[M]`, as a representation `single m 1 ⊗ single m 1`
indexed by `Unit`. -/
noncomputable def reprSingle (m : M) : Repr R (single m (1 : R)) Unit where
  index := {()}
  left _ := single m 1
  right _ := single m 1
  eq := by simp

omit [Monoid M] in
/-- The comultiplication of a basis element has one summand. -/
@[simp]
theorem reprSingle_index (m : M) : (reprSingle (R := R) m).index = {()} := (rfl)

omit [Monoid M] in
/-- The left factor in the comultiplication of a basis element is itself. -/
@[simp]
theorem reprSingle_left (m : M) (i : Unit) :
    (reprSingle (R := R) m).left i = single m 1 := (rfl)

omit [Monoid M] in
/-- The right factor in the comultiplication of a basis element is itself. -/
@[simp]
theorem reprSingle_right (m : M) (i : Unit) :
    (reprSingle (R := R) m).right i = single m 1 := (rfl)

/-- For the action of a monoid by algebra endomorphisms, smash compatibility of a pair of algebra
maps is the relation `fH(m) fA(a) = fA(φ m a) fH(m)` on the elements of `M`. -/
theorem smashCompatible_ofMonoidHom_iff {C : Type*} [Semiring C] [Algebra R C]
    {φ : M →* (A →ₐ[R] A)} {fA : A →ₐ[R] C} {fH : R[M] →ₐ[R] C} :
    (ofMonoidHom φ).SmashCompatible fA fH ↔
      ∀ m a, fH (single m 1) * fA a = fA (φ m a) * fH (single m 1) := by
  refine ⟨fun hc m a => by simpa using hc.mul_eq_sum (reprSingle m) a,
    fun h => (smashCompatible_iff (ℛ R)).mpr fun x a => ?_⟩
  suffices key : fH x * fA a = LinearMap.mul' R C (TensorProduct.map
      (fA.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ (ofMonoidHom φ).action.toLinearMap)
      fH.toLinearMap (comul x)) by
    simpa [← (ℛ R x).eq, map_sum] using key
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul, map_add]
  | single m r =>
    rw [← MonoidAlgebra.smul_single_one m r]
    simp only [map_smul]
    simp [h m a]

variable {H : Type*} [Semiring H] [Bialgebra R H]

/-- The module algebra structure of a bialgebra `H` over `R[M]` defined by an action of `M` on `H`
by bialgebra endomorphisms. -/
noncomputable def ofBialgMonoidHom (φ : M →* (H →ₐc[R] H)) : LeftModuleAlgebra R R[M] H :=
  ofMonoidHom (BialgHom.toAlgHomMonoidHom.comp φ)

/-- The module algebra of a bialgebra action uses its underlying algebra action. -/
theorem ofBialgMonoidHom_def (φ : M →* (H →ₐc[R] H)) :
    ofBialgMonoidHom φ = ofMonoidHom (BialgHom.toAlgHomMonoidHom.comp φ) := (rfl)

/-- The element `single m r` of `R[M]` acts as `r • φ m`. -/
@[simp]
theorem ofBialgMonoidHom_action_single (φ : M →* (H →ₐc[R] H)) (m : M) (r : R) (h : H) :
    (ofBialgMonoidHom φ).action (single m r) h = r • φ m h := by
  simp [ofBialgMonoidHom_def]

/-- For the action of a monoid by bialgebra endomorphisms, smash compatibility of a pair of
algebra maps is the relation `fH(m) fA(a) = fA(φ m a) fH(m)` on the elements of `M`. -/
theorem smashCompatible_ofBialgMonoidHom_iff {C : Type*} [Semiring C] [Algebra R C]
    {φ : M →* (H →ₐc[R] H)} {fA : H →ₐ[R] C} {fH : R[M] →ₐ[R] C} :
    (ofBialgMonoidHom φ).SmashCompatible fA fH ↔
      ∀ m a, fH (single m 1) * fA a = fA (φ m a) * fH (single m 1) :=
  by simp [ofBialgMonoidHom_def, smashCompatible_ofMonoidHom_iff]

end LeftModuleAlgebra

end TauCeti
