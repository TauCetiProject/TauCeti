/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Monoidal
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Field.ZMod

/-!
# Regular functions on the symmetric group in characteristic two

The regular action, a map between different spaces of generators, and vanishing of a mixed
tensor are tested for the permutation group on three letters over the field with two elements.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TauCeti.EquivariantObject TensorProduct MonObj MonoidalLeftAction

namespace TauCeti.EquivariantObject

private abbrev S₃ := Equiv.Perm (Fin 3)
private abbrev K := ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def s : S₃ := Equiv.swap 0 1
private def t : S₃ := Equiv.swap 1 2

private theorem s_ne_one : s ≠ 1 := by
  intro h
  have he := congrArg (fun p : S₃ ↦ p 0) h
  have hne : s 0 ≠ (1 : S₃) 0 := by decide
  exact hne he

example : s * t ≠ t * s := by
  intro h
  have hne : (s * t) 0 ≠ (t * s) 0 := by decide
  exact hne (congrArg (fun p : S₃ ↦ p 0) h)

example : regularTranslate s (regularDelta (1 : S₃) : S₃ → K) = regularDelta s := by
  rw [regularTranslate_delta, mul_one]

example : (regularDelta (1 : S₃) : S₃ → K) ≠ regularDelta s := by
  intro h
  have he := congrFun h (1 : S₃)
  simp [regularDelta, Ne.symm s_ne_one] at he

private abbrev fibreEquiv := regularFibreEquivalence (H := S₃) (k := K)

/-- The public symmetric monoidal comparison synthesizes over the field of two elements
for the permutation group on three letters. -/
public theorem regularFibreEquivalence_symmetricGroupThree_braided :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nonempty (regularFibreEquivalence (H := Equiv.Perm (Fin 3)) (k := ZMod 2)).functor.Braided :=
  ⟨inferInstance⟩

private def leftInclusion : FGModuleCat.of K K ⟶ FGModuleCat.of K (K × K) :=
  FGModuleCat.ofHom (LinearMap.id.prod 0)

example :
    ((fibreEquiv.counitIso.inv.app (FGModuleCat.of K K) ≫
      ((fibreEquiv.inverse ⋙ fibreEquiv.functor).map leftInclusion ≫
        fibreEquiv.counitIso.hom.app (FGModuleCat.of K (K × K)))).hom.hom) (1 : K) = (1, 0) := by
  rw [fibreEquiv.counitIso.hom.naturality leftInclusion, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]
  rfl

private abbrev regularS₃ := Mod.regular (regularFunctions (k := K) (G := S₃))

example :
    (Mod.tensorπ regularS₃ regularS₃).hom.hom.hom
      ((regularDelta (1 : S₃) : S₃ → K) ⊗ₜ[K] regularDelta s) = 0 := by
  apply (regularTensorProjection_tmul_eq_zero_iff _ _).mpr
  funext h
  by_cases e : h = 1
  · subst h
    simp [regularDelta, Ne.symm s_ne_one]
  · simp [regularDelta, e]

example :
    (Mod.tensorπ regularS₃ regularS₃).hom.hom.hom
      ((regularDelta (1 : S₃) : S₃ → K) ⊗ₜ[K] regularDelta 1) ≠ 0 := by
  intro h
  have he := congrFun ((regularTensorProjection_tmul_eq_zero_iff _ _).mp h) (1 : S₃)
  simp [regularDelta] at he

end TauCeti.EquivariantObject
