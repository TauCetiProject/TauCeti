/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.FiniteEtale.Limits
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Section

/-!
# Detecting section images in a geometric fibre

Over a connected base, a clopen subscheme of a finite étale scheme is the image of a unique
section if its fibre at one chosen geometric point has cardinality one.

The finite set in these statements is the value of the geometric fibre functor
`TauCeti.FiniteEtaleScheme.fiber`, so its points are lifts of the chosen geometric point.
The correspondence uses `TauCeti.FiniteEtaleScheme.isIso_hom_iff_natCard_fiber_obj_eq_one`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A clopen subscheme of a finite étale scheme over a connected base maps isomorphically
to the base exactly when it has one point in a chosen geometric fibre. -/
theorem isIso_toOpens_ι_comp_iff [PreconnectedSpace S] (Y : FiniteEtaleScheme S)
    (x : Spec (.of Ω) ⟶ S) (U : Clopens Y.obj.left) :
    IsIso (Scheme.Opens.ι U.toOpens ≫ Y.obj.hom) ↔
      Nat.card ((fiber x).obj (clopenSubscheme (Y := Y) U.toOpens U.isClosed)) = 1 := by
  rw [← isIso_hom_iff_natCard_fiber_obj_eq_one]
  exact Iff.of_eq (congrArg (fun W : Over S ↦ IsIso W.hom)
    (clopenSubscheme_obj (Y := Y) U.toOpens U.isClosed)).symm

/-- Over a connected base, the sections of a finite étale scheme are in bijection with its
clopen subschemes that have exactly one point in a chosen geometric fibre. -/
noncomputable def splitEpiEquivClopensWithSingletonFiber [PreconnectedSpace S]
    (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) :
    SplitEpi Y.obj.hom ≃ {U : Clopens Y.obj.left //
      Nat.card ((fiber x).obj (clopenSubscheme (Y := Y) U.toOpens U.isClosed)) = 1} :=
  Y.obj.hom.splitEpiEquivClopensWithIsoToBase.trans <|
    Equiv.subtypeEquivRight (Y.isIso_toOpens_ι_comp_iff x)

/-- The clopen selected by the geometric fibre criterion is the image of the section. -/
@[simp]
theorem coe_splitEpiEquivClopensWithSingletonFiber_apply [PreconnectedSpace S]
    (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) (s : SplitEpi Y.obj.hom) :
    ((Y.splitEpiEquivClopensWithSingletonFiber x s).val : Set Y.obj.left) =
      Set.range s.section_ := by
  rw [splitEpiEquivClopensWithSingletonFiber, Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  exact Y.obj.hom.coe_splitEpiEquivClopensWithIsoToBase_apply s

/-- A point belongs to the clopen subscheme selected by a section exactly when it is in its
image. -/
@[simp]
theorem mem_splitEpiEquivClopensWithSingletonFiber_apply [PreconnectedSpace S]
    (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) (s : SplitEpi Y.obj.hom)
    {y : Y.obj.left} :
    y ∈ (Y.splitEpiEquivClopensWithSingletonFiber x s).val ↔ y ∈ Set.range s.section_ := by
  rw [← SetLike.mem_coe, coe_splitEpiEquivClopensWithSingletonFiber_apply]

/-- The section recovered from the one-point fibre criterion is the inverse of the clopen's
structure map followed by its inclusion. -/
theorem splitEpiEquivClopensWithSingletonFiber_symm_apply_section_ [PreconnectedSpace S]
    (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) (U : {U : Clopens Y.obj.left //
      Nat.card ((fiber x).obj (clopenSubscheme (Y := Y) U.toOpens U.isClosed)) = 1}) :
    letI := (Y.isIso_toOpens_ι_comp_iff x U.val).2 U.property
    ((Y.splitEpiEquivClopensWithSingletonFiber x).symm U).section_ =
      inv (Scheme.Opens.ι U.val.toOpens ≫ Y.obj.hom) ≫ Scheme.Opens.ι U.val.toOpens := by
  simp only [splitEpiEquivClopensWithSingletonFiber, Equiv.symm_trans_apply,
    Equiv.subtypeEquivRight_symm_apply,
    Scheme.Hom.splitEpiEquivClopensWithIsoToBase_symm_apply_section_]

/-- The inverse correspondence recovers the section with the prescribed clopen image. -/
@[simp]
theorem range_splitEpiEquivClopensWithSingletonFiber_symm_apply_section_ [PreconnectedSpace S]
    (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) (U : {U : Clopens Y.obj.left //
      Nat.card ((fiber x).obj (clopenSubscheme (Y := Y) U.toOpens U.isClosed)) = 1}) :
    Set.range ((Y.splitEpiEquivClopensWithSingletonFiber x).symm U).section_ = U.val := by
  simp only [splitEpiEquivClopensWithSingletonFiber, Equiv.symm_trans_apply,
    Equiv.subtypeEquivRight_symm_apply,
    Scheme.Hom.range_splitEpiEquivClopensWithIsoToBase_symm_apply_section_]

/-- A section equals the one recovered by the fibre criterion exactly when its image is the
prescribed clopen subscheme. -/
theorem eq_splitEpiEquivClopensWithSingletonFiber_symm_iff [PreconnectedSpace S]
    (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) (s : SplitEpi Y.obj.hom)
    (U : {U : Clopens Y.obj.left //
      Nat.card ((fiber x).obj (clopenSubscheme (Y := Y) U.toOpens U.isClosed)) = 1}) :
    s = (Y.splitEpiEquivClopensWithSingletonFiber x).symm U ↔
      Set.range s.section_ = U.val := by
  simp only [splitEpiEquivClopensWithSingletonFiber, Equiv.symm_trans_apply,
    Equiv.subtypeEquivRight_symm_apply, Scheme.Hom.eq_splitEpiEquivClopensWithIsoToBase_symm_iff]

end TauCeti.FiniteEtaleScheme
