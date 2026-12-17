/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.FiveTerm.Basic

/-!
# Leray's exact sequence for big sites of schemes

The big-site inverse image is left exact and left adjoint to the direct image. This lets us
apply the five-term sequence in sheaf cohomology to any morphism of schemes on their big sites.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits

universe u v w

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (J : GrothendieckTopology Scheme.{u})

section Abelian

variable [HasSheafify (J.over X) AddCommGrpCat.{v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{v}]

variable [HasExt.{w} (Sheaf (J.over X) AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf (J.over Y) AddCommGrpCat.{v})]
  (F : Sheaf (J.over Y) AddCommGrpCat.{v})

/-- The map from cohomology of a big direct image into cohomology on the source scheme. -/
def Hom.bigLerayEdge (n : ℕ) :
    Sheaf.H.{w} ((f.bigPushforward J AddCommGrpCat.{v}).obj F) n →+ Sheaf.H.{w} F n :=
  Sheaf.H.lerayEdge (f.bigAdjunction J _)
    (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom F n

/-- The big-site edge map is the generic Leray edge map for the big-site adjunction. -/
theorem Hom.bigLerayEdge_eq (n : ℕ) :
    f.bigLerayEdge J F n = Sheaf.H.lerayEdge (f.bigAdjunction J _)
      (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom F n := by
  unfold Hom.bigLerayEdge
  rfl

variable [EnoughInjectives (Sheaf (J.over Y) AddCommGrpCat.{v})]

/-- The map from `H¹(Y, F)` to global sections of `R¹f_*F` on the big site of `X`. -/
def Hom.bigLerayFiveTermMap :
    Sheaf.H.{w} F 1 →+
      Sheaf.H.{w}
        (((Over.pullback f).sheafHigherDirectImage AddCommGrpCat.{v} (J.over X) (J.over Y) 1).obj F)
        0 :=
  Sheaf.H.lerayFiveTermMap (f.bigAdjunction J _)
    (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom
    (TauCeti.cokernelSequence_shortExact (Injective.ι F))

/-- The big-site five-term map uses the generic comparison for the injective presentation of
`F`. -/
theorem Hom.bigLerayFiveTermMap_eq :
    f.bigLerayFiveTermMap J F = Sheaf.H.lerayFiveTermMap (f.bigAdjunction J _)
      (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom
      (TauCeti.cokernelSequence_shortExact (Injective.ι F)) := by
  unfold Hom.bigLerayFiveTermMap
  rfl

/-- The transgression from global sections of `R¹f_*F` to `H²(X, f_*F)` on the big site of `X`. -/
def Hom.bigLerayTransgression :
    Sheaf.H.{w}
      (((Over.pullback f).sheafHigherDirectImage AddCommGrpCat.{v} (J.over X) (J.over Y) 1).obj F)
      0 →+
      Sheaf.H.{w} ((f.bigPushforward J AddCommGrpCat.{v}).obj F) 2 :=
  Sheaf.H.lerayTransgression (pf := f.bigPushforward J _)
    (TauCeti.cokernelSequence_shortExact (Injective.ι F))

omit [HasExt.{w} (Sheaf (J.over Y) AddCommGrpCat.{v})] in
/-- The big-site transgression is the generic transgression for the big direct image and the
injective presentation of `F`. -/
theorem Hom.bigLerayTransgression_eq :
    f.bigLerayTransgression J F = Sheaf.H.lerayTransgression (pf := f.bigPushforward J _)
      (TauCeti.cokernelSequence_shortExact (Injective.ι F)) := by
  unfold Hom.bigLerayTransgression
  rfl

/-- The degree-one edge map of the big-site Leray sequence is injective. -/
theorem Hom.bigLerayEdge_one_injective : Function.Injective (f.bigLerayEdge J F 1) :=
  Sheaf.H.lerayEdge_one_injective (f.bigAdjunction J _)
    (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom F

/-- Exactness of the big-site Leray sequence at `H¹(Y, F)`. -/
theorem Hom.exact_bigLerayEdge_one_bigLerayFiveTermMap :
    Function.Exact (f.bigLerayEdge J F 1) (f.bigLerayFiveTermMap J F) :=
  Sheaf.H.exact_lerayEdge_one_lerayFiveTermMap (f.bigAdjunction J _)
    (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom
    (TauCeti.cokernelSequence_shortExact (Injective.ι F))

/-- Exactness of the big-site Leray sequence at the global sections of `R¹f_*F`. -/
theorem Hom.exact_bigLerayFiveTermMap_bigLerayTransgression :
    Function.Exact (f.bigLerayFiveTermMap J F) (f.bigLerayTransgression J F) :=
  Sheaf.H.exact_lerayFiveTermMap_lerayTransgression (f.bigAdjunction J _)
    (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom
    (TauCeti.cokernelSequence_shortExact (Injective.ι F))

/-- Exactness of the big-site Leray sequence at `H²(X, f_*F)`. -/
theorem Hom.exact_bigLerayTransgression_bigLerayEdge_two :
    Function.Exact (f.bigLerayTransgression J F) (f.bigLerayEdge J F 2) :=
  Sheaf.H.exact_lerayTransgression_lerayEdge_two (f.bigAdjunction J _)
    (f.bigPullbackConstantSheafIso J AddCommGrpCat.{v} (AddCommGrpCat.of (ULift ℤ))).hom
    (TauCeti.cokernelSequence_shortExact (Injective.ι F))

end Abelian

end AlgebraicGeometry.Scheme
