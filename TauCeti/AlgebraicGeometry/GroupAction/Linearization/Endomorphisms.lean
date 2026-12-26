/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Linearization
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-!
# Endomorphisms and automorphisms of a linearised invertible sheaf

Let `G` be a monoid scheme over `S` acting on an `S`-scheme `X` by `a : G × X ⟶ X`. A global
function `r` on `X` is invariant if `a^♯ r = pr₂^♯ r` on `G × X`. Multiplication by an invariant
function is an endomorphism of every `G`-linearised sheaf of modules. If the underlying sheaf is
invertible, there are no other endomorphisms, so the automorphisms are the invariant units. This
applies in particular to the structure sheaf with its trivial linearisation: its automorphisms in
the category of `G`-linearised invertible sheaves are the invariant units of `X`.

## Main declarations

* `TauCeti.SchemeAction.invariants G X`: the ring of invariant global functions on `X`.
* `TauCeti.SchemeAction.LinearizedModules.invariantsAction`: the action of the invariant functions
  on a linearised sheaf of modules.
* `TauCeti.SchemeAction.LinearizedModules.invariantsMulEquivEnd` and
  `TauCeti.SchemeAction.LinearizedModules.unitsInvariantsMulEquivAut`: the endomorphisms and the
  automorphisms of a linearised sheaf of modules whose underlying sheaf is invertible.
* `TauCeti.SchemeAction.LinearizedInvertibleSheaf.unitsInvariantsMulEquivAut`: the automorphisms
  of an object of the category of linearised invertible sheaves.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Ergebnisse der
  Mathematik und ihrer Grenzgebiete (2) 34, Springer (1994), Chapter 1, §3.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Exercise II.5.1(d), for the sheaves without a
  linearisation.

The form of the statements follows `TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms`, and the
invariant functions follow `TauCeti.DescentDatum.invariants`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules

namespace TauCeti.SchemeAction

universe u

variable {S : Scheme.{u}} (G : Over S) [MonObj G] (X : Over S) [ModObj G X]

/-- The invariant global functions on `X`: those whose pullbacks along the action `G × X ⟶ X` and
along the projection `G × X ⟶ X` agree. -/
def invariants : Subring Γ(X.left, ⊤) :=
  RingHom.eqLocus γ[G,X].left.appTop.hom (snd G X).left.appTop.hom

variable {G X}

/-- A global function is invariant if and only if its two pullbacks to `G × X` agree. -/
@[simp]
theorem mem_invariants_iff {r : Γ(X.left, ⊤)} :
    r ∈ invariants G X ↔ γ[G,X].left.appTop r = (snd G X).left.appTop r :=
  Iff.rfl

namespace LinearizedModules

/-- Multiplication by a global function `r` intertwines a linearisation of `M` if and only if
`a^♯ r` and `pr₂^♯ r` act in the same way on `a^* M`. -/
private theorem comm_globalSectionsSmul_iff (A : LinearizedModules G X) (r : Γ(X.left, ⊤)) :
    A.linearization.iso.hom ≫ (pullback (snd G X).left).map (A.obj.globalSectionsSmul r) =
        (pullback γ[G,X].left).map (A.obj.globalSectionsSmul r) ≫ A.linearization.iso.hom ↔
      ((pullback γ[G,X].left).obj A.obj).globalSectionsSmul (γ[G,X].left.appTop r) =
        ((pullback γ[G,X].left).obj A.obj).globalSectionsSmul ((snd G X).left.appTop r) := by
  rw [pullback_map_globalSectionsSmul, pullback_map_globalSectionsSmul,
    ← globalSectionsSmul_naturality, cancel_mono, eq_comm]

/-- The invariant global functions act on a linearised sheaf of modules by multiplication. -/
def invariantsAction (A : LinearizedModules G X) : invariants G X →* End A where
  toFun r := .of <| homMk (A.obj.globalSectionsSmul r) <|
    (comm_globalSectionsSmul_iff A r).2 <| by rw [mem_invariants_iff.1 r.property]
  map_one' := End.ext <| hom_ext <| by simp
  map_mul' r s := End.ext <| hom_ext <| by simp

/-- An invariant function acts on the underlying sheaf by multiplication. -/
@[simp]
theorem invariantsAction_apply_hom (A : LinearizedModules G X) (r : invariants G X) :
    (invariantsAction A r).asHom.hom = A.obj.globalSectionsSmul r :=
  homMk_hom _ _

section Invertible

variable (A : LinearizedModules G X) [AlgebraicGeometry.SheafOfModules.isInvertible X.left A.obj]

/-- The action of the invariant functions on a linearised sheaf whose underlying sheaf is
invertible is a bijection onto the endomorphisms. -/
theorem invariantsAction_bijective : Function.Bijective (invariantsAction A) := by
  refine ⟨fun r s h ↦ Subtype.ext <| globalSectionsSmul_injective A.obj ?_, fun f ↦ ?_⟩
  · rw [← invariantsAction_apply_hom, h, invariantsAction_apply_hom]
  · obtain ⟨r, hr, -⟩ := existsUnique_globalSectionsSmul_eq A.obj f.asHom.hom
    have h := f.asHom.comm
    rw [← hr, comm_globalSectionsSmul_iff] at h
    exact ⟨⟨r, mem_invariants_iff.2 (globalSectionsSmul_injective _ h)⟩,
      End.ext <| hom_ext <| (invariantsAction_apply_hom A _).trans hr⟩

/-- The endomorphisms of a linearised sheaf of modules whose underlying sheaf is invertible are
the invariant functions. -/
def invariantsMulEquivEnd : invariants G X ≃* End A :=
  MulEquiv.ofBijective (invariantsAction A) (invariantsAction_bijective A)

/-- The endomorphism of an invariant function is its action by multiplication. -/
@[simp]
theorem invariantsMulEquivEnd_apply (r : invariants G X) :
    invariantsMulEquivEnd A r = invariantsAction A r :=
  (rfl)

/-- An endomorphism is multiplication by the invariant function that corresponds to it. -/
@[simp]
theorem globalSectionsSmul_invariantsMulEquivEnd_symm (f : End A) :
    A.obj.globalSectionsSmul ((invariantsMulEquivEnd A).symm f) = f.asHom.hom := by
  rw [← invariantsAction_apply_hom, ← invariantsMulEquivEnd_apply, MulEquiv.apply_symm_apply]

/-- The automorphisms of a linearised sheaf of modules whose underlying sheaf is invertible are
the invariant units. -/
def unitsInvariantsMulEquivAut : (invariants G X)ˣ ≃* Aut A :=
  (Units.mapEquiv (invariantsMulEquivEnd A)).trans (Aut.unitsEndEquivAut A)

/-- An invariant unit acts on the underlying sheaf by multiplication. -/
@[simp]
theorem unitsInvariantsMulEquivAut_apply_hom_hom (u : (invariants G X)ˣ) :
    (unitsInvariantsMulEquivAut A u).asIso.hom.hom =
      A.obj.globalSectionsSmul (u : invariants G X) := by
  simp [unitsInvariantsMulEquivAut]

/-- The inverse of the automorphism of an invariant unit `u` is multiplication by `u⁻¹`. -/
@[simp]
theorem unitsInvariantsMulEquivAut_apply_inv_hom (u : (invariants G X)ˣ) :
    (unitsInvariantsMulEquivAut A u).asIso.inv.hom =
      A.obj.globalSectionsSmul (↑u⁻¹ : invariants G X) := by
  rw [← unitsInvariantsMulEquivAut_apply_hom_hom, map_inv, Aut.inv_asIso, Iso.symm_hom]

/-- An automorphism is multiplication by the invariant unit that corresponds to it. -/
@[simp]
theorem globalSectionsSmul_unitsInvariantsMulEquivAut_symm (e : Aut A) :
    A.obj.globalSectionsSmul ((unitsInvariantsMulEquivAut A).symm e : invariants G X) =
      e.asIso.hom.hom := by
  rw [← unitsInvariantsMulEquivAut_apply_hom_hom, MulEquiv.apply_symm_apply]

end Invertible

end LinearizedModules

namespace LinearizedInvertibleSheaf

/-- The sheaf of modules underlying a linearised invertible sheaf is invertible. -/
instance (L : LinearizedInvertibleSheaf G X) :
    AlgebraicGeometry.SheafOfModules.isInvertible X.left L.obj.obj :=
  L.property

variable (L : LinearizedInvertibleSheaf G X)

/-- The automorphisms of a linearised invertible sheaf are the invariant units. For
`L = LinearizedInvertibleSheaf.trivial G X`, these are the automorphisms of the structure sheaf with
its trivial linearisation. -/
def unitsInvariantsMulEquivAut : (invariants G X)ˣ ≃* Aut L :=
  (LinearizedModules.unitsInvariantsMulEquivAut L.obj).trans
    ((LinearizedModules.isInvertible G X).fullyFaithfulι.autMulEquivOfFullyFaithful L).symm

/-- An automorphism is multiplication by the invariant unit that corresponds to it. -/
@[simp]
theorem globalSectionsSmul_unitsInvariantsMulEquivAut_symm (e : Aut L) :
    L.obj.obj.globalSectionsSmul ((unitsInvariantsMulEquivAut L).symm e : invariants G X) =
      e.asIso.hom.hom.hom := by
  simp only [unitsInvariantsMulEquivAut, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    LinearizedModules.globalSectionsSmul_unitsInvariantsMulEquivAut_symm]
  -- The two sides have the types `ι.obj L ⟶ ι.obj L` and `L.obj ⟶ L.obj` for the inclusion `ι` of
  -- the invertible sheaves. These agree by the definition of `ι`, but `simp` does not see it.
  exact congrArg LinearizedModules.Hom.hom <|
    (LinearizedModules.isInvertible G X).fullyFaithfulι.autMulEquivOfFullyFaithful_apply_asIso_hom
      L e

/-- An invariant unit acts on the underlying sheaf by multiplication. -/
@[simp]
theorem unitsInvariantsMulEquivAut_apply_hom_hom_hom (u : (invariants G X)ˣ) :
    (unitsInvariantsMulEquivAut L u).asIso.hom.hom.hom =
      L.obj.obj.globalSectionsSmul (u : invariants G X) := by
  rw [← globalSectionsSmul_unitsInvariantsMulEquivAut_symm, MulEquiv.symm_apply_apply]

/-- The inverse of the automorphism of an invariant unit `u` is multiplication by `u⁻¹`. -/
@[simp]
theorem unitsInvariantsMulEquivAut_apply_inv_hom_hom (u : (invariants G X)ˣ) :
    (unitsInvariantsMulEquivAut L u).asIso.inv.hom.hom =
      L.obj.obj.globalSectionsSmul (↑u⁻¹ : invariants G X) := by
  rw [← unitsInvariantsMulEquivAut_apply_hom_hom_hom, map_inv, Aut.inv_asIso, Iso.symm_hom]

end LinearizedInvertibleSheaf

end TauCeti.SchemeAction
