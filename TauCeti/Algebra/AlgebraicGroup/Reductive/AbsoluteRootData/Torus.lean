/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
public import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
public import TauCeti.LinearAlgebra.RootSystem.Empty
import TauCeti.Algebra.AlgebraicGroup.Reductive.Torus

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

* `TauCeti.AbsoluteRootData.galoisAction_ofTorus_smul`: the Galois action on the
  based root datum is the action on the characters.
* `TauCeti.AbsoluteRootData.nonempty_of_torus`: every torus has an absolute root datum.
* `TauCeti.AbsoluteRootData.isEmpty_iff_torus`: a reductive group is a torus exactly when its root
  datum has no roots.
* `TauCeti.AbsoluteRootData.torusObjIso`: a torus is the maximal torus of each of its root data.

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

/-- **The absolute root datum of a torus**: the character lattice and its dual, without roots. -/
@[expose]
noncomputable def ofTorus :
    AbsoluteRootData H PEmpty.{1}
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))
      (Module.Dual ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥))) :=
  have := (HopfIdeal.isMaximalTorus_bot hH).torus.isPerfPair_dualEval
  have : Coalgebra.IsCocomm k H.obj := hH.isCocomm k H
  { reductive := hH.reductive
    torus := ⊥
    isMaximalTorus_baseChange := HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_bot hH _
    rootDatum := .ofIsEmpty PEmpty (Module.Dual.eval ℤ _)
    isReduced := inferInstance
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
    haveI := (HopfIdeal.isMaximalTorus_bot hH).torus.isPerfPair_dualEval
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

/-- **A reductive group is a torus exactly when its root datum has no roots.** -/
theorem isEmpty_iff_torus {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y) : IsEmpty ι ↔ torusCommHopfAlgProperty k H := by
  rw [D.reductive.torus_iff_absoluteRoots_eq_empty D.torus D.isMaximalTorus_baseChange,
    ← D.image_range_root, Set.image_eq_empty, Set.range_eq_empty_iff]

section TorusObjIso

variable {T : TorusCommHopfAlgCat k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData T.obj ι X Y)

/-- For a root datum of a torus, the inclusion of the maximal torus is an isomorphism. -/
noncomputable def torusObjIso : T ≅ D.torusObj :=
  have : IsIso (CommHopfAlgCat.mkQuotient T.obj.obj D.torus) := by
    rw [D.isMaximalTorus.eq_bot T.property, ← CommHopfAlgCat.quotientBotIso_inv]
    infer_instance
  let e : T.obj.obj ≅ CommHopfAlgCat.quotient T.obj.obj D.torus :=
    asIso (CommHopfAlgCat.mkQuotient T.obj.obj D.torus)
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)

/-- The isomorphism of a torus with the maximal torus of its root datum is the quotient map of
coordinate rings. -/
-- Not `@[simp]`, and neither is the formula for the inverse: they would keep `simp` from cancelling
-- the isomorphism with its inverse.
theorem torusObjIso_hom_hom_hom :
    D.torusObjIso.hom.hom.hom = CommHopfAlgCat.mkQuotient T.obj.obj D.torus := (rfl)

/-- The inverse of the isomorphism of a torus with the maximal torus of its root datum is the map
from the quotient which the identity of the coordinate ring of the torus induces. -/
theorem torusObjIso_inv_hom_hom :
    D.torusObjIso.inv.hom.hom = CommHopfAlgCat.liftQuotient D.torus (𝟙 T.obj.obj)
      (by rw [D.isMaximalTorus.eq_bot T.property]; exact bot_le) :=
  -- By `torusObjIso_hom_hom_hom` the quotient map is the isomorphism, up to unfolding `torusObj`.
  CommHopfAlgCat.liftQuotient_unique _ _ _ _ <|
    congrArg (fun f ↦ f.hom.hom) D.torusObjIso.hom_inv_id

end TorusObjIso

end TauCeti.AbsoluteRootData
