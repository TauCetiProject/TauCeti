/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.Algebra.Module.ProjectiveLattice.Rigidified.BaseChange

/-!
# Base change of rigidified lattices over `B[1/n]` along ring maps

Let `n` be a natural number, and let `f : B →+* B'` and `φ : C →+* C'` be ring maps compatible with
algebra structures `B → C` and `B' → C'`, such that `B'` embeds in `B'[1/n]`. A rigidified lattice
in `B[1/n]^ι` with a trivialization over `C` then has a base change
`TauCeti.RigidifiedLattice.awayNatCastBaseChange`, whose lattice is
`TauCeti.ProjectiveLattice.awayNatCastBaseChange`. This is `TauCeti.RigidifiedLattice.baseChange`
for the algebra structures defined by `f` and `φ`, but it is indexed by ring maps, and for
surjective `B → C` it is functorial in them.

For `B = W(R)`, `C = W_h(R)` and `n = p`, with `R` a perfect ring of characteristic `p`, these are
the transition maps of the functor of rigidified Witt vector lattices.

## Main definitions

* `TauCeti.RigidifiedLattice.awayNatCastBaseChange`: base change along `f` and `φ`.

## Main results

* `TauCeti.RigidifiedLattice.awayNatCastBaseChange_id`,
  `TauCeti.RigidifiedLattice.awayNatCastBaseChange_comp`: functoriality.
* `TauCeti.RigidifiedLattice.IsLift.awayNatCastBaseChange`,
  `TauCeti.RigidifiedLattice.awayNatCastBaseChange_op_smul`,
  `TauCeti.RigidifiedLattice.awayNatCastBaseChange_ofGL`,
  `TauCeti.RigidifiedLattice.jet_awayNatCastBaseChange`: compatibility with lifts, with the change
  of trivialization, with the rigidified lattices of invertible matrices and with jets. -/

public section

open Matrix MulOpposite

namespace TauCeti.RigidifiedLattice

open ProjectiveLattice

variable {B B' B'' C C' C'' : Type*} [CommRing B] [CommRing B'] [CommRing B''] [CommRing C]
  [CommRing C'] [CommRing C''] [Algebra B C] [Algebra B' C'] [Algebra B'' C''] {n : ℕ} {ι : Type*}
  [Fintype ι] [DecidableEq ι] [FaithfulSMul B' (Localization.Away (n : B'))]

/-- The *base change* of a rigidified lattice in `B[1/n]^ι` along compatible ring maps
`f : B →+* B'` and `φ : C →+* C'`, where `n` is a nonzerodivisor of `B'`. It is
`TauCeti.RigidifiedLattice.baseChange` for the algebra structures defined by `f` and `φ`. -/
noncomputable def awayNatCastBaseChange (f : B →+* B') (φ : C →+* C')
    (h : φ.comp (algebraMap B C) = (algebraMap B' C').comp f)
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    RigidifiedLattice B' (Localization.Away (n : B')) C' ι :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := Localization.isScalarTower_awayNatCastMap n f
  haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  letI := φ.toAlgebra
  letI := (φ.comp (algebraMap B C)).toAlgebra
  haveI : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  haveI : IsScalarTower B B' C' := .of_algebraMap_eq' h
  x.baseChange B' (Localization.Away (n : B')) C' (Submonoid.powers (n : B))

variable {f : B →+* B'} {φ : C →+* C'} {h : φ.comp (algebraMap B C) = (algebraMap B' C').comp f}

/-- The lattice of the base change is the base change of the lattice. -/
@[simp]
theorem lattice_awayNatCastBaseChange (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    (x.awayNatCastBaseChange f φ h).lattice = x.lattice.awayNatCastBaseChange f := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  let := φ.toAlgebra
  let := (φ.comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  have : IsScalarTower B B' C' := .of_algebraMap_eq' h
  exact (lattice_baseChange _ x).trans (awayNatCastBaseChange_eq_baseChange f x.lattice).symm

/-- The image of a lift of the trivialization of `x` lifts the trivialization of its base change. -/
theorem IsLift.awayNatCastBaseChange {x : RigidifiedLattice B (Localization.Away (n : B)) C ι}
    {g : Matrix ι ι (Localization.Away (n : B))} (hg : x.IsLift g) :
    (x.awayNatCastBaseChange f φ h).IsLift (g.map (Localization.awayNatCastMap n f)) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  let := φ.toAlgebra
  let := (φ.comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  have : IsScalarTower B B' C' := .of_algebraMap_eq' h
  exact hg.baseChange

/-- Base change commutes with the change of trivialization. -/
theorem awayNatCastBaseChange_op_smul (γ : GL ι C)
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    (op γ • x).awayNatCastBaseChange f φ h =
      op (GeneralLinearGroup.map φ γ) • x.awayNatCastBaseChange f φ h := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  let := φ.toAlgebra
  let := (φ.comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  have : IsScalarTower B B' C' := .of_algebraMap_eq' h
  exact baseChange_op_smul _ γ x

section Faithful

variable [FaithfulSMul B (Localization.Away (n : B))]

/-- Base change of the rigidified lattice of an invertible matrix over `B[1/n]`. -/
@[simp]
theorem awayNatCastBaseChange_ofGL (g : GL ι (Localization.Away (n : B))) :
    (ofGL B C g).awayNatCastBaseChange f φ h =
      ofGL B' C' (GeneralLinearGroup.map (Localization.awayNatCastMap n f) g) :=
  ext_of_isLift
    (by rw [lattice_awayNatCastBaseChange, lattice_ofGL, lattice_ofGL,
      awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard])
    (isLift_ofGL g).awayNatCastBaseChange (isLift_ofGL _)

/-- If `B → C` is surjective, the jet of the base change of `x` is the image under `φ` of the jet
of `x`. -/
theorem jet_awayNatCastBaseChange (hC : Function.Surjective (algebraMap B C))
    {x : RigidifiedLattice B (Localization.Away (n : B)) C ι} (hx : x.lattice ≤ standard B _ ι)
    (hx' : (x.awayNatCastBaseChange f φ h).lattice ≤ standard B' _ ι) :
    (x.awayNatCastBaseChange f φ h).jet hx' = (x.jet hx).map φ := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  let := φ.toAlgebra
  let := (φ.comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  have : IsScalarTower B B' C' := .of_algebraMap_eq' h
  exact jet_baseChange _ hC hx hx'

/-- Base change of the rigidified lattice of a matrix in the determinant locus. -/
theorem awayNatCastBaseChange_ofDetLocus {π : B} {N : ℕ}
    (hπ : IsUnit (algebraMap B (Localization.Away (n : B)) π))
    (hπ' : IsUnit (algebraMap B' (Localization.Away (n : B')) (f π))) (A : detLocus ι π N) :
    (ofDetLocus C hπ A).awayNatCastBaseChange f φ h =
      ofDetLocus C' hπ' ⟨(A : Matrix ι ι B).map f, map_mem_detLocus f A.property⟩ := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  let := φ.toAlgebra
  let := (φ.comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  have : IsScalarTower B B' C' := .of_algebraMap_eq' h
  exact baseChange_ofDetLocus _ hπ hπ' A

end Faithful

/-- Base change along the identities is the identity. -/
theorem awayNatCastBaseChange_id [FaithfulSMul B (Localization.Away (n : B))]
    (hC : Function.Surjective (algebraMap B C))
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    x.awayNatCastBaseChange (.id B) (.id C) rfl = x := by
  obtain ⟨g, hg⟩ := x.exists_isLift hC
  refine ext_of_isLift (by simp) hg.awayNatCastBaseChange ?_
  convert hg
  ext i j
  simp

/-- Base change along composites is the composite of base changes. -/
theorem awayNatCastBaseChange_comp [FaithfulSMul B'' (Localization.Away (n : B''))]
    (hC : Function.Surjective (algebraMap B C)) (g : B' →+* B'') (ψ : C' →+* C'')
    (h' : ψ.comp (algebraMap B' C') = (algebraMap B'' C'').comp g)
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    x.awayNatCastBaseChange (g.comp f) (ψ.comp φ)
        (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, h', RingHom.comp_assoc]) =
      (x.awayNatCastBaseChange f φ h).awayNatCastBaseChange g ψ h' := by
  obtain ⟨a, ha⟩ := x.exists_isLift hC
  refine ext_of_isLift ?_ ha.awayNatCastBaseChange ?_
  · simp only [lattice_awayNatCastBaseChange, ProjectiveLattice.awayNatCastBaseChange_comp]
  · convert ha.awayNatCastBaseChange.awayNatCastBaseChange using 1
    ext i j
    simp [Localization.awayNatCastMap_comp]

end TauCeti.RigidifiedLattice
