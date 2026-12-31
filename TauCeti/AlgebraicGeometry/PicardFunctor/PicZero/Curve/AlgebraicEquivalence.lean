/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.AlgebraicEquivalence
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Representable.Jacobian
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.LocallyConstant
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Poincare

/-!
# Algebraic equivalence and degree on curves

Euler degree is constant along algebraic families on a smooth proper curve. When the curve
is geometrically connected and has a rational point, every degree-zero class occurs in the
universal family over its Jacobian, whose neutral point gives the trivial class.
The family witnessing algebraic triviality exists over the ground field.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- Euler degree is the same at both endpoints of one algebraic family step. -/
theorem eulerDegree_eq_of_algebraicFamilyStep {a b : LineBundleClass X}
    (h : f.AlgebraicFamilyStep a b) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    eulerDegree k a = eulerDegree k b := by
  obtain ⟨T, p, hT, _, _, s, t, hs, ht, c, rfl, rfl⟩ :=
    (f.algebraicFamilyStep_iff).mp h
  have : PreconnectedSpace (Over.mk p).left := hT.toPreconnectedSpace
  have : IsLocallyNoetherian (Over.mk p).left := LocallyOfFiniteType.isLocallyNoetherian p
  have he := relativePicardFiberDegree_eq_of_preconnected f (T := Over.mk p)
    (QuotientGroup.mk (pullback (pullbackSymmetry p f).hom c)) s t
  exact (relativePicardFiberDegree_at_section_of_field f (T := Over.mk p) s hs c).symm.trans
    (he.trans (relativePicardFiberDegree_at_section_of_field f (T := Over.mk p) t ht c))

/-- Algebraic equivalence preserves Euler degree on a smooth proper curve. -/
theorem eulerDegree_eq_of_algebraicallyEquivalent {a b : LineBundleClass X}
    (h : f.AlgebraicallyEquivalent a b) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    eulerDegree k a = eulerDegree k b := by
  rw [f.algebraicallyEquivalent_iff_eqvGen] at h
  let : X.Over (Spec (.of k)) := ⟨f⟩
  exact Relation.eqvGen_le (r' := InvImage Eq (eulerDegree k))
    (fun _ _ h' ↦ eulerDegree_eq_of_algebraicFamilyStep f h') _ _ h

variable [GeometricallyConnected f] (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _)

private theorem exists_rigidifiedDegreeZero_at_field {a : LineBundleClass X}
    (ha : letI : X.Over (Spec (.of k)) := ⟨f⟩; eulerDegree k a = 0) :
    ∃ c : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj (op (Over.mk (𝟙 (Spec (.of k))))),
      ((rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app _ c).toLineBundleClass =
        pullback (Limits.pullback.snd (𝟙 (Spec (.of k))) f) a := by
  let T := Over.mk (𝟙 (Spec (.of k)))
  let j := Limits.pullback.snd (𝟙 (Spec (.of k))) f
  let : IsIso j := (inferInstance : IsIso (Limits.pullback.snd (𝟙 (Spec (.of k))) f))
  obtain ⟨c, hc⟩ : pullback j a ∈ Set.range (RigidifiedLineBundleClass.toLineBundleClass
      (s := baseChangeSection f x₀ hx₀ T)) := by
    rw [RigidifiedLineBundleClass.range_toLineBundleClass]
    -- Membership in the range becomes triviality of the restriction to the base point.
    change pullback (baseChangeSection f x₀ hx₀ T) (pullback j a) = 1
    exact Subsingleton.elim (α := LineBundleClass (Spec (.of k))) _ _
  let c' : (rigidifiedPicardFunctor f x₀ hx₀).obj (op T) := c
  suffices h : c' ∈ rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op T) by
    refine ⟨rigidifiedPicardDegreeZeroFunctor.mk f x₀ hx₀ c' h, ?_⟩
    rw [rigidifiedPicardDegreeZeroFunctorι_app_mk]
    exact hc
  rw [mem_rigidifiedPicardDegreeZeroSubgroup_iff_fiberDegree,
    rigidifiedPicardFunctorIso_hom_app_apply f x₀ hx₀ (op T) c',
    show RigidifiedLineBundleClass.toLineBundleClass c' = pullback j a from hc]
  -- The identity test has base `Spec k`, so its fibre condition can use the ground-field test.
  change ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ Spec (.of k)),
    relativePicardFiberDegree f (T := op (Over.mk (𝟙 (Spec (.of k))))) ξ
      (QuotientGroup.mk (pullback j a)) = 0
  refine (forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq f (𝟙 (Spec (.of k)))
    (pullback j a)).mpr ?_
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : (Limits.pullback (𝟙 (Spec (.of k))) f).Over (Spec (.of k)) := ⟨Limits.pullback.fst _ _⟩
  have hj : j ≫ f = Limits.pullback.fst (𝟙 (Spec (.of k))) f := by
    simpa [j] using (Limits.pullback.condition (f := 𝟙 (Spec (.of k))) (g := f)).symm
  rw [eulerDegree_pullback_of_isIso (k := k) j hj]
  exact ha

include x₀ hx₀

/-- On a pointed smooth proper geometrically connected curve, a degree-zero class is
algebraically equivalent to the trivial class via the universal family over its Jacobian. -/
theorem algebraicallyEquivalent_one_of_eulerDegree_eq_zero {a : LineBundleClass X}
    (ha : letI : X.Over (Spec (.of k)) := ⟨f⟩; eulerDegree k a = 0) :
    f.AlgebraicallyEquivalent a 1 := by
  let T := Over.mk (𝟙 (Spec (.of k)))
  let J := (jacobian f).toOver
  let R := jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀
  obtain ⟨c, hc⟩ := exists_rigidifiedDegreeZero_at_field f x₀ hx₀ ha
  let s : T ⟶ J := R.homEquiv.symm c
  let t : T ⟶ J := R.homEquiv.symm 1
  let M := LineBundleClass.mk R.degreeZeroPoincareLineBundle.lineBundle
  have : IsIntegral J.left := (jacobian f).isIntegral
  have : IsProper J.hom := (jacobian f).isProper
  have hr (r : T ⟶ J) :
      pullback (Limits.pullback.snd T.hom f)
          (pullback (baseChangeSection J.hom r.left r.w (Over.mk f))
            (pullback (pullbackSymmetry J.hom f).inv M)) =
        ((rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T)
          (R.homEquiv r)).toLineBundleClass := by
    have h : Limits.pullback.snd T.hom f ≫
        baseChangeSection J.hom r.left r.w (Over.mk f) ≫ (pullbackSymmetry J.hom f).inv =
          baseChangeMap f r := by
      have hr : baseChangeMap f r ≫ (pullbackSymmetry J.hom f).hom =
          Limits.pullback.snd T.hom f ≫ baseChangeSection J.hom r.left r.w (Over.mk f) :=
        baseChangeMap_id_comp_pullbackSymmetry_hom f r
      rw [← Category.assoc, ← hr]
      simp
    rw [← R.mk_pullback_degreeZeroPoincareLineBundle,
      RigidifiedLineBundleClass.toLineBundleClass_mk, RigidifiedLineBundle.pullback_lineBundle,
      ← pullback_mk, pullback_comp, pullback_comp, Category.assoc, h]
  have ha' := hr s
  have hb' := hr t
  rw [show R.homEquiv s = c from R.homEquiv.apply_symm_apply _, hc] at ha'
  rw [show R.homEquiv t = 1 from R.homEquiv.apply_symm_apply _, map_one] at hb'
  -- Interpret the trivial section as a rigidified class to forget its rigidification.
  change _ = (1 : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)).toLineBundleClass at hb'
  rw [RigidifiedLineBundleClass.toLineBundleClass_one,
    ← pullback_one (Limits.pullback.snd T.hom f)] at hb'
  let e := asIso (Limits.pullback.snd (𝟙 (Spec (.of k))) f)
  have hinj : Function.Injective (pullback (Limits.pullback.snd T.hom f)) := by
    intro a b h
    apply (pullbackEquiv e).injective
    rw [pullbackEquiv_apply, pullbackEquiv_apply]
    exact h
  have he := f.algebraicallyEquivalent_of_family J.hom s.left t.left s.w t.w
    (pullback (pullbackSymmetry J.hom f).inv M)
  rwa [hinj ha', hinj hb'] at he

/-- On a pointed smooth proper geometrically connected curve, algebraic triviality is exactly
degree zero. -/
theorem mem_algebraicallyTrivial_iff_eulerDegree_eq_zero (a : LineBundleClass X) :
    a ∈ f.algebraicallyTrivial ↔
      letI : X.Over (Spec (.of k)) := ⟨f⟩
      eulerDegree k a = 0 := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  rw [f.mem_algebraicallyTrivial]
  exact ⟨fun h ↦ (eulerDegree_eq_of_algebraicallyEquivalent f h).trans (eulerDegree_one k),
    algebraicallyEquivalent_one_of_eulerDegree_eq_zero f x₀ hx₀⟩

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- On a pointed smooth proper geometrically connected family of curves, a rigidified class
is algebraically trivial on every geometric fibre exactly when its fibre degrees vanish. -/
theorem mem_rigidifiedAlgebraicallyTrivialSubgroup_iff_degreeZero {T : Over S}
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)) :
    a ∈ rigidifiedAlgebraicallyTrivialSubgroup f x₀ hx₀ T ↔
      (a : (rigidifiedPicardFunctor f x₀ hx₀).obj (op T)) ∈
        rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op T) := by
  let b : (rigidifiedPicardFunctor f x₀ hx₀).obj (op T) := a
  -- Degree-zero membership uses the carrier of the ambient functor value.
  change _ ↔ b ∈ _
  rw [mem_rigidifiedAlgebraicallyTrivialSubgroup_iff,
    mem_rigidifiedPicardDegreeZeroSubgroup_iff_fiberDegree f x₀ hx₀ (a := b)]
  rw [show (rigidifiedPicardFunctorIso f x₀ hx₀).hom.app (op T) b = _ from
    rigidifiedPicardFunctorIso_hom_app_apply f x₀ hx₀ (op T) a]
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦ ?_
  rw [relativePicardFiberDegree_mk]
  let g := t ≫ T.hom
  let p := Limits.pullback.fst g f
  have : IsProper p := inferInstanceAs (IsProper (Limits.pullback.fst g f))
  have : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst g f))
  have : GeometricallyConnected p :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.fst g f))
  exact mem_algebraicallyTrivial_iff_eulerDegree_eq_zero p _ (baseChangeSection_fst f x₀ hx₀
    (Over.mk g)) _

end TauCeti.AlgebraicGeometry
