/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
public import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
public import TauCeti.LinearAlgebra.RootSystem.Empty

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

* `TauCeti.AbsoluteRootData.isPerfPair_dualEval_of_torus`: the character lattice of a torus and its
  dual are in perfect duality.
* `TauCeti.AbsoluteRootData.galoisAction_ofTorus_smul`: the Galois action on the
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

variable (hH : torusCommHopfAlgProperty k H)
  (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
  (hE : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E) H))

include hH in
/-- The evaluation pairing between the character lattice of a torus and its dual is perfect. The
torus is written as the maximal torus of itself, as in `TauCeti.AbsoluteRootData.ofTorus`. -/
theorem isPerfPair_dualEval_of_torus :
    (Module.Dual.eval ℤ (CommHopfAlgCat.additiveCharacterGroup
      (CommHopfAlgCat.quotient H.obj ⊥))).IsPerfPair :=
  have hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H ⊥) :=
    (HopfIdeal.isMaximalTorus_bot hH).torus
  have : Module.Free ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥)) :=
    CommHopfAlgCat.free_additiveCharacterGroup _ (hT.geometricallyReduced k _)
      (hT.geometricallyConnected k _)
  inferInstance

/-- **The absolute root datum of a torus**: the character lattice and its dual, without roots. -/
@[expose]
noncomputable def ofTorus :
    AbsoluteRootData H PEmpty.{1}
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))
      (Module.Dual ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))) :=
  have := isPerfPair_dualEval_of_torus hH
  have : Coalgebra.IsCocomm k H.obj := hH.isCocomm k H
  { reductive := hH.reductive
    torus := ⊥
    isMaximalTorus_baseChange := HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_bot hH _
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

/-- The root datum of a torus is the evaluation pairing of its character lattice with the dual,
without roots. -/
@[simp]
theorem rootDatum_ofTorus :
    haveI := isPerfPair_dualEval_of_torus hH
    (ofTorus hH E hE).rootDatum = .ofIsEmpty PEmpty (Module.Dual.eval ℤ _) := (rfl)

/-- The base of the root datum of a torus is empty. -/
@[simp]
theorem base_ofTorus : (ofTorus hH E hE).base = .ofIsEmpty _ := (rfl)

/-- The weights of the root datum of a torus are its characters. -/
@[simp]
theorem characterEquiv_ofTorus : (ofTorus hH E hE).characterEquiv = .refl ℤ _ := (rfl)

/-- **The Galois action on the based root datum of a torus is the action on its characters.** -/
@[simp]
theorem galoisAction_ofTorus_smul (σ : Field.absoluteGaloisGroup k)
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥)) :
    (ofTorus hH E hE).galoisAction σ • χ = σ • χ := by
  rw [galoisAction_eq_torusGaloisAction _ fun σ ↦
    RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr isEmptyElim]
  exact (ofTorus hH E hE).characterEquiv_torusGaloisAction_smul σ χ

/-- **Every torus has an absolute root datum.** -/
theorem nonempty_of_torus (hH : torusCommHopfAlgProperty k H) :
    Nonempty (AbsoluteRootData H PEmpty.{1}
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))
      (Module.Dual ℤ (CommHopfAlgCat.additiveCharacterGroup
        (CommHopfAlgCat.quotient H.obj ⊥)))) :=
  let ⟨E, hE⟩ := hH.exists_finiteGalois_split
  ⟨ofTorus hH E hE⟩

end TauCeti.AbsoluteRootData
