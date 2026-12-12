/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Frame.Torsor
public import TauCeti.AlgebraicGeometry.Sites.Big.Zariski.Comparison
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict.Basic

/-!
# Frame torsors on the small Zariski site

The frame torsor of an invertible module restricts to the opens of the scheme.
Its sections over an open are identified with frames on the associated open subscheme.
Its class is the restriction of the class of the frame torsor on the big Zariski site.
-/

public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} (M : S.Modules) [SheafOfModules.isInvertible S M]

/-- The frame torsor of an invertible module restricted to the opens. -/
def smallFrameTorsor : Sheaf.Torsor S.restrictedZariskiUnits :=
  (frameTorsor M Scheme.zariskiTopology_le_fpqcTopology le_rfl).restrict
    (Opens.grothendieckTopology S) S.restrictFunctor

/-- Sections of the small Zariski frame torsor are frames over the open subscheme. -/
def smallFrameTorsorObjEquiv (U : S.Opensᵒᵖ) :
    M.smallFrameTorsor.sheaf.obj.obj U ≃
      (M.frameSheaf Scheme.zariskiTopology_le_fpqcTopology).obj.obj
        (S.restrictFunctor.op.obj U) :=
  Equiv.refl _

/-- The section equivalence commutes with restriction to a smaller open. -/
@[simp↓]
lemma smallFrameTorsorObjEquiv_map {U V : S.Opensᵒᵖ} (i : U ⟶ V)
    (p : M.smallFrameTorsor.sheaf.obj.obj U) :
    M.smallFrameTorsorObjEquiv V (M.smallFrameTorsor.sheaf.obj.map i p) =
      (M.frameSheaf Scheme.zariskiTopology_le_fpqcTopology).obj.map
        (S.restrictFunctor.op.map i) (M.smallFrameTorsorObjEquiv U p) :=
  (rfl)

/-- The section equivalence transports the action of restricted units to the action on frames. -/
@[simp↓]
lemma smallFrameTorsorObjEquiv_smul (U : S.Opensᵒᵖ)
    (a : S.restrictedZariskiUnits.obj.obj U) (p : M.smallFrameTorsor.sheaf.obj.obj U) :
    M.smallFrameTorsorObjEquiv U (a • p) =
      (show (Scheme.GmGrp S Scheme.zariskiTopology Scheme.zariskiTopology_le_fpqcTopology).obj.obj
        (S.restrictFunctor.op.obj U) from a) • M.smallFrameTorsorObjEquiv U p :=
  (rfl)

/-- The class of the restricted frame torsor is the restriction of the big Zariski class. -/
lemma restrict_mk_frameTorsor :
    Sheaf.NonabelianH1.restrict (Opens.grothendieckTopology S) S.restrictFunctor
        (Sheaf.NonabelianH1.mk
          (frameTorsor M Scheme.zariskiTopology_le_fpqcTopology le_rfl)) =
      Sheaf.NonabelianH1.mk M.smallFrameTorsor :=
  Sheaf.NonabelianH1.restrict_mk _ _ _

end AlgebraicGeometry.Scheme.Modules
