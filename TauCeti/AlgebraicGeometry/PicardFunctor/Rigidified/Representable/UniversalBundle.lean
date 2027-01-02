/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Representable.Group
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel

/-!
# Swapping a universal rigidified line bundle

Suppose a represented functor of commutative groups maps to the rigidified Picard functor
of a scheme with a section. A family representing the universal class is trivial at the
neutral parameter, compatibly with its original rigidification. This trivialization gives
a rigidification along the unit after swapping the factors. The group law on parameters
makes the swapped family multiplicative on test points, so its Mumford class is trivial
and it gives a point of the translation-invariant rigidified Picard functor of the
representing scheme.

When that functor is represented, `universalRigidifiedLineBundleSwapMap` classifies the
swapped family. It is characterized by its pullback of the target's universal bundle.
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S} {x₀ : S ⟶ X} {hx₀ : x₀ ≫ f = 𝟙 S}
  {F : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1}} {P : Over S}
  (hP : (F ⋙ forget CommGrpCat).RepresentableBy P)
  (incl : F ⟶ rigidifiedPicardFunctor f x₀ hx₀)
  (L : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ P))
  (hL : RigidifiedLineBundleClass.mk L = (incl.app (op P)) (hP.homEquiv (𝟙 P)))

include hL

/-- At the neutral parameter, the original universal family is isomorphic to the trivial bundle
by a map preserving the original rigidification. Its underlying isomorphism supplies the
rigidification after swapping the factors. -/
def universalRigidifiedLineBundleUnitIso :
    letI := CommGrpObj.ofRepresentableBy P F hP
    RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ (1 : Over.mk f ⟶ P)) L)
      (RigidifiedLineBundle.trivial (baseChangeSection f x₀ hx₀ (Over.mk f))) := by
  letI := CommGrpObj.ofRepresentableBy P F hP
  exact Classical.choice (hP.nonempty_rigidifiedIso_pullback_one_of_mk_eq
    incl L hL (Over.mk f))

/-- After swapping the factors, the universal bundle is rigidified along the unit of the
parameter scheme. Its trivialization comes from the rigidified unit isomorphism. -/
def universalRigidifiedLineBundleSwap :
    letI := CommGrpObj.ofRepresentableBy P F hP
    RigidifiedLineBundle (baseChangeSection P.hom η[P].left
      (η[P].w.trans Over.tensorUnit_hom) (Over.mk f)) := by
  letI := CommGrpObj.ofRepresentableBy P F hP
  exact RigidifiedLineBundle.pullback
    (baseChangeSection_comp_pullbackSymmetry_hom (A := Over.mk f) η[P])
    ⟨L.lineBundle, (hP.universalRigidifiedLineBundleUnitIso incl L hL).iso⟩

/-- Switching the two factors pulls back the underlying universal line bundle by the
symmetry isomorphism. -/
@[simp]
theorem universalRigidifiedLineBundleSwap_lineBundle :
    (hP.universalRigidifiedLineBundleSwap incl L hL).lineBundle =
      (InvertibleSheaf.pullback (pullbackSymmetry f P.hom).hom).obj L.lineBundle := by
  unfold universalRigidifiedLineBundleSwap
  rfl

/-- The switched rigidification is induced by the unit isomorphism of the original family via
the square comparing the unit section with the diagonal. -/
theorem universalRigidifiedLineBundleSwap_rigidification_hom :
    letI := CommGrpObj.ofRepresentableBy P F hP
    (hP.universalRigidifiedLineBundleSwap incl L hL).rigidification.hom =
      (Scheme.Modules.pullback
        (baseChangeSection P.hom η[P].left (η[P].w.trans Over.tensorUnit_hom) (Over.mk f))).map
          (eqToHom (congrArg (fun M ↦ M.obj)
            (hP.universalRigidifiedLineBundleSwap_lineBundle incl L hL))) ≫
      (RigidifiedLineBundle.pullbackRigidification
        (baseChangeSection_comp_pullbackSymmetry_hom (A := Over.mk f) η[P])
        L.lineBundle.obj
        (hP.universalRigidifiedLineBundleUnitIso incl L hL).iso).hom := by
  let := CommGrpObj.ofRepresentableBy P F hP
  let M₀ := L.lineBundle.obj
  let pull := Scheme.Modules.pullback (baseChangeSection P.hom η[P].left
    (η[P].w.trans Over.tensorUnit_hom) (Over.mk f))
  let e := (RigidifiedLineBundle.pullbackRigidification
    (baseChangeSection_comp_pullbackSymmetry_hom (A := Over.mk f) η[P]) M₀
    (hP.universalRigidifiedLineBundleUnitIso incl L hL).iso).hom
  -- After opening the switched bundle, both source sheaves are the same pullback of `M₀`.
  let M := (Scheme.Modules.pullback (pullbackSymmetry f P.hom).hom).obj M₀
  change e = pull.map (eqToHom (rfl : M = M)) ≫ e
  simp only [eqToHom_refl, Functor.map_id, Category.id_comp]

private theorem pullback_lift_swapClass {T : Over S} (x : T ⟶ Over.mk f) (a : T ⟶ P) :
    LineBundleClass.pullback (pullback.lift x.left a.left (x.w.trans a.w.symm))
      (LineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL).lineBundle) =
    LineBundleClass.pullback (graphSection x)
      (RigidifiedLineBundleClass.toLineBundleClass (RigidifiedLineBundleClass.mk
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ a) L))) := by
  rw [universalRigidifiedLineBundleSwap_lineBundle,
    RigidifiedLineBundleClass.toLineBundleClass_mk, RigidifiedLineBundle.pullback_lineBundle,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    ← Over.lift_left]
  exact congrArg (fun g ↦ LineBundleClass.pullback g (LineBundleClass.mk L.lineBundle))
    (lift_left_comp_pullbackSymmetry_hom x a)

private theorem pullback_lift_mul_swapClass {T : Over S} (x : T ⟶ Over.mk f) :
    letI := CommGrpObj.ofRepresentableBy P F hP
    ∀ a b : T ⟶ P,
    LineBundleClass.pullback (pullback.lift x.left (a * b).left ((x.w).trans (a * b).w.symm))
      (LineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL).lineBundle) =
    LineBundleClass.pullback (pullback.lift x.left a.left (x.w.trans a.w.symm))
      (LineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL).lineBundle) *
    LineBundleClass.pullback (pullback.lift x.left b.left (x.w.trans b.w.symm))
      (LineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL).lineBundle) := by
  let := CommGrpObj.ofRepresentableBy P F hP
  intro a b
  have h := hP.nonempty_rigidifiedIso_pullback_mul_of_mk_eq incl L hL a b
  have hc := RigidifiedLineBundleClass.mk_eq_mk_iff.mpr h
  rw [← RigidifiedLineBundleClass.mk_mul_mk] at hc
  simp only [pullback_lift_swapClass hP incl L hL, hc,
    RigidifiedLineBundleClass.toLineBundleClass_mul, LineBundleClass.pullback_mul]

attribute [local instance] baseChangeMonObj

/-- The swapped universal bundle has translation-invariant class even before taking geometric
fibres: its Mumford class is trivial over the whole test scheme. -/
theorem mumfordClass_universalRigidifiedLineBundleSwap :
    letI := CommGrpObj.ofRepresentableBy P F hP
    mumfordClass (Over.mk (pullback.fst f P.hom))
      (LineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL).lineBundle) = 1 := by
  let := CommGrpObj.ofRepresentableBy P F hP
  rw [← MonoidHom.mem_ker]
  refine mem_ker_mumfordClass_iff_forall_pairing_eq_one.mpr fun T a b ↦ ?_
  let x : (Over.map f).obj T ⟶ Over.mk f := Over.homMk T.hom (by rfl)
  have hmul := hP.pullback_lift_mul_swapClass incl L hL x
    (Over.homEquivPullbackLeft f P.hom T a) (Over.homEquivPullbackLeft f P.hom T b)
  have hunit := RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one
    (RigidifiedLineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL))
  rw [RigidifiedLineBundleClass.toLineBundleClass_mk] at hunit
  let c := LineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL).lineBundle
  have hc : LineBundleClass.pullback (a * b).left c =
      LineBundleClass.pullback a.left c * LineBundleClass.pullback b.left c := by
    dsimp only [c]
    rw [Over.left_eq_pullback_lift_homEquivPullbackLeft f P.hom (a * b),
      Over.left_eq_pullback_lift_homEquivPullbackLeft f P.hom a,
      Over.left_eq_pullback_lift_homEquivPullbackLeft f P.hom b, Over.homEquivPullbackLeft_mul]
    exact hmul
  rw [LineBundleClass.pairing_def, LineBundleClass.pullback_one_point hunit, hc]
  simp only [c, mul_inv_cancel_comm, mul_inv_cancel, _root_.mul_one]

/-- The swapped universal bundle defines a point of the translation-invariant rigidified
Picard functor of the parameter scheme, before any representability assumption on that functor. -/
theorem mk_universalRigidifiedLineBundleSwap_mem :
    letI := CommGrpObj.ofRepresentableBy P F hP
    RigidifiedLineBundleClass.mk (hP.universalRigidifiedLineBundleSwap incl L hL) ∈
      rigidifiedPicardZeroSubgroup P (Over.mk f) := by
  let := CommGrpObj.ofRepresentableBy P F hP
  apply mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one P
  rw [RigidifiedLineBundleClass.toLineBundleClass_mk]
  exact hP.mumfordClass_universalRigidifiedLineBundleSwap incl L hL

variable {Q : Over S}
  (hQ : letI := CommGrpObj.ofRepresentableBy P F hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)

local notation "Lₛ" => hP.universalRigidifiedLineBundleSwap incl L hL
local notation "hLₛ" => hP.mk_universalRigidifiedLineBundleSwap_mem incl L hL

/-- The morphism from the pointed scheme classifying the swapped universal rigidified bundle. -/
def universalRigidifiedLineBundleSwapMap : Over.mk f ⟶ Q := by
  letI := CommGrpObj.ofRepresentableBy P F hP
  exact hQ.homEquiv'.symm (rigidifiedPicardZeroFunctor.mk P (RigidifiedLineBundleClass.mk Lₛ) hLₛ)

/-- The swap map corresponds to the class of the swapped bundle. -/
@[simp]
theorem homEquiv'_universalRigidifiedLineBundleSwapMap :
    letI := CommGrpObj.ofRepresentableBy P F hP
    hQ.homEquiv' (hP.universalRigidifiedLineBundleSwapMap incl L hL hQ) =
      rigidifiedPicardZeroFunctor.mk P (RigidifiedLineBundleClass.mk Lₛ) hLₛ := by
  unfold universalRigidifiedLineBundleSwapMap
  exact Equiv.apply_symm_apply _ _

/-- On a test morphism, the swap map classifies the restriction of the swapped family. -/
@[simp]
theorem homEquiv'_comp_universalRigidifiedLineBundleSwapMap {T : Over S} (a : T ⟶ Over.mk f) :
    letI := CommGrpObj.ofRepresentableBy P F hP
    hQ.homEquiv' (a ≫ hP.universalRigidifiedLineBundleSwapMap incl L hL hQ) =
      (rigidifiedPicardZeroFunctor P).map a.op
        (rigidifiedPicardZeroFunctor.mk P (RigidifiedLineBundleClass.mk Lₛ) hLₛ) := by
  let := CommGrpObj.ofRepresentableBy P F hP
  rw [← hP.homEquiv'_universalRigidifiedLineBundleSwapMap incl L hL hQ]
  exact hQ.homEquiv_comp _ _

/-- Pulling back the target's universal bundle along the swap map gives the swapped family
as a rigidified line bundle. -/
theorem nonempty_rigidifiedIso_pullback_universalRigidifiedLineBundleSwapMap :
    letI := CommGrpObj.ofRepresentableBy P F hP
    Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap P.hom η[P].left _
        (hP.universalRigidifiedLineBundleSwapMap incl L hL hQ))
      hQ.rigidifiedPicardZeroUniversalBundle) Lₛ) := by
  let := CommGrpObj.ofRepresentableBy P F hP
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [mk_pullback_rigidifiedPicardZeroUniversalBundle,
    homEquiv'_universalRigidifiedLineBundleSwapMap, rigidifiedPicardZeroFunctorι_app_mk]

/-- A morphism is the swap map exactly when it pulls back the target's universal bundle to
the swapped family as a rigidified line bundle. -/
theorem eq_universalRigidifiedLineBundleSwapMap_iff (d : Over.mk f ⟶ Q) :
    letI := CommGrpObj.ofRepresentableBy P F hP
    d = hP.universalRigidifiedLineBundleSwapMap incl L hL hQ ↔
      Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap P.hom η[P].left _ d)
        hQ.rigidifiedPicardZeroUniversalBundle) Lₛ) := by
  let := CommGrpObj.ofRepresentableBy P F hP
  exact hQ.eq_iff_nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle
    (hP.nonempty_rigidifiedIso_pullback_universalRigidifiedLineBundleSwapMap incl L hL hQ) d

end

end CategoryTheory.Functor.RepresentableBy
