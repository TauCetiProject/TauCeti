/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.LinearAlgebra.RootSystem.Empty
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# The absolute root datum of a torus

A torus `S`, not necessarily split, is its own maximal torus. Its absolute root datum has no roots;
the lattices are the character lattice `X^*(S)` and its dual, and the only base is empty. Every
automorphism preserves the empty base, so the Galois action on the based root datum is the Galois
action on `X^*(S)`. In particular it is nontrivial for a torus which is not split.

## Main definitions

* `TauCeti.AbsoluteRootData.ofTorus`: the absolute root datum of a torus, for a chosen finite Galois
  splitting field.

## Main results

* `TauCeti.AbsoluteRootData.characterEquiv_ofTorus_galoisAction_smul`: the Galois action on the
  based root datum is the action on the characters.
* `TauCeti.AbsoluteRootData.nonempty_of_torus`: every torus has an absolute root datum.

## References

* T. A. Springer, *Reductive groups*, §3.2.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The whole group is a maximal torus of a torus, also over the algebraic closure. -/
private theorem isMaximalTorus_baseChange_bot (hH : torusCommHopfAlgProperty k H) :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) ⊥) := by
  have h : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H ⊥) :=
    (torusCommHopfAlgProperty k).prop_of_iso
      (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBotIso H.obj).symm) hH
  rw [HopfIdeal.isMaximalTorus_iff]
  refine ⟨h.quotient_baseChangeHopfIdeal (AlgebraicClosure k), fun J _ _ ↦ ?_⟩
  rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
  exact bot_le

variable (hH : torusCommHopfAlgProperty k H)
  (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
  (hE : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E) H))

/-- **The absolute root datum of a torus**: the character lattice and its dual, without roots. -/
noncomputable def ofTorus :
    AbsoluteRootData H PEmpty.{1}
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))
      (Module.Dual ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))) :=
  have hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H ⊥) :=
    (isMaximalTorus_baseChange_bot hH).of_baseChange.torus
  have : Module.Free ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥)) :=
    CommHopfAlgCat.free_additiveCharacterGroup _ (hT.geometricallyReduced k _)
      (hT.geometricallyConnected k _)
  have : Coalgebra.IsCocomm k H.obj := hH.isCocomm k H
  { reductive := hH.reductive
    torus := ⊥
    isMaximalTorus_baseChange := isMaximalTorus_baseChange_bot hH
    rootDatum := .ofIsEmpty PEmpty (Module.Dual.eval ℤ _)
    isReduced := RootPairing.isReduced_of_isEmpty _
    base := .ofIsEmpty _
    characterEquiv := .refl ℤ _
    image_range_root := by
      rw [HopfIdeal.absoluteRoots_eq_empty_of_isCocomm, Set.range_eq_empty, Set.image_empty]
    exists_reflection := isEmptyElim
    splittingField := E
    split := (splitTorusCommHopfAlgProperty E).prop_of_iso
      ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := E)).mapIso
        (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBotIso H.obj).symm)) hE }

@[simp]
theorem torus_ofTorus : (ofTorus hH E hE).torus = ⊥ := (rfl)

@[simp]
theorem splittingField_ofTorus : (ofTorus hH E hE).splittingField = E := (rfl)

/-- **The Galois action on the based root datum of a torus is the action on its characters.** -/
theorem characterEquiv_ofTorus_galoisAction_smul (σ : Field.absoluteGaloisGroup k)
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥)) :
    (ofTorus hH E hE).characterEquiv ((ofTorus hH E hE).galoisAction σ • χ) =
      σ • (ofTorus hH E hE).characterEquiv χ := by
  rw [galoisAction_eq_torusGaloisAction _ fun σ ↦
    RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr isEmptyElim,
    characterEquiv_torusGaloisAction_smul]

/-- **Every torus has an absolute root datum.** -/
theorem nonempty_of_torus (hH : torusCommHopfAlgProperty k H) :
    Nonempty (AbsoluteRootData H PEmpty.{1}
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))
      (Module.Dual ℤ (CommHopfAlgCat.additiveCharacterGroup
        (CommHopfAlgCat.quotient H.obj ⊥)))) :=
  let ⟨E, hE⟩ := hH.exists_finiteGalois_split
  ⟨ofTorus hH E hE⟩

end TauCeti.AbsoluteRootData
