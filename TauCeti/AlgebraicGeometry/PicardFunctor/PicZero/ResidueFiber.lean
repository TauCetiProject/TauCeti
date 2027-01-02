/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ResidueFiber
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Residue-field criteria for the rigidified Picard functor of a monoid scheme

For a universally closed, quasi-separated monoid scheme locally of finite type with geometrically
integral fibres, a rigidified class belongs to the translation-invariant subgroup if its
normalized Mumford class is trivial on every residue fibre. At a field-valued point the
criterion is triviality of the Mumford class over that field. For a proper, flat and geometrically
integral monoid scheme over a locally Noetherian base it is triviality of the Mumford class on the
whole family, and on a connected test scheme it can be checked after one nonempty base change.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- A rigidified class belongs to the translation-invariant subgroup exactly when its Mumford
class is trivial over every residue field of the test scheme. -/
theorem mem_rigidifiedPicardZeroSubgroup_iff_residueFiber [UniversallyClosed G.hom]
    [QuasiSeparated G.hom] [LocallyOfFiniteType G.hom]
    [GeometricallyIntegral G.hom] {T : Over S}
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    a ∈ rigidifiedPicardZeroSubgroup G T ↔
      ∀ t : T.left, mumfordClass (Over.mk (pullback.fst
        (T.left.fromSpecResidueField t ≫ T.hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom (T.left.fromSpecResidueField t))
          (RigidifiedLineBundleClass.toLineBundleClass a)) = 1 := by
  let c := RigidifiedLineBundleClass.toLineBundleClass a
  rw [mem_rigidifiedPicardZeroSubgroup_iff]
  constructor
  · intro ha t
    rw [mumfordClass_residueFiber_eq_one_iff (G := G) t c]
    have h := (mumfordClass_fiber_eq_one_iff (G := G) (T.left.fromSpecAlgebraicClosure t) c).mp
      (ha _ (T.left.fromSpecAlgebraicClosure t))
    rwa [T.left.fromSpecAlgebraicClosure_apply t (IsLocalRing.closedPoint _)] at h
  · intro ha K _ _ b
    rw [mumfordClass_fiber_eq_one_iff (G := G) b c]
    exact (mumfordClass_residueFiber_eq_one_iff (G := G) _ c).mp (ha _)

/-- For a proper, flat and geometrically integral monoid scheme over a locally Noetherian scheme,
the condition defining `Pic⁰` on a test scheme is equivalent to triviality of the Mumford class on
the whole family. -/
theorem mem_rigidifiedPicardZeroSubgroup_iff_mumfordClass_eq_one [IsLocallyNoetherian S]
    [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] {T : Over S}
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    a ∈ rigidifiedPicardZeroSubgroup G T ↔
      mumfordClass (Over.mk (pullback.fst T.hom G.hom)) a.toLineBundleClass = 1 :=
  ⟨fun ha ↦ mumfordClass_eq_one_of_forall_exists_residueFiber (G := G) a.toLineBundleClass
      fun t ↦ ⟨t, mem_connectedComponent,
        mem_rigidifiedPicardZeroSubgroup_iff_residueFiber.mp ha t⟩,
    mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G⟩

/-- Over a preconnected test scheme `T`, a rigidified line bundle class lies in `Pic⁰` if and only
if its pullback along one morphism `T' ⟶ T` with `T'` nonempty does. -/
theorem pullback_mem_rigidifiedPicardZeroSubgroup_iff [IsLocallyNoetherian S]
    [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] {T T' : Over S}
    [PreconnectedSpace T.left] [Nonempty T'.left] (φ : T' ⟶ T)
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ φ) a ∈
        rigidifiedPicardZeroSubgroup G T' ↔ a ∈ rigidifiedPicardZeroSubgroup G T := by
  refine ⟨fun ha ↦ ?_, pullback_mem_rigidifiedPicardZeroSubgroup G φ⟩
  obtain ⟨t⟩ := ‹Nonempty T'.left›
  refine mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G <|
    mumfordClass_eq_one_of_forall_exists_residueFiber _ fun s ↦ ⟨φ.left t, ?_, ?_⟩
  · simp [PreconnectedSpace.connectedComponent_eq_univ]
  · have ht : (T'.left.fromSpecResidueField t ≫ φ.left) (IsLocalRing.closedPoint _) = φ.left t :=
      (Scheme.Hom.comp_apply _ _ _).trans
        (congrArg (fun x ↦ φ.left x) (T'.left.fromSpecResidueField_apply t _))
    have h := (mumfordClass_fiber_eq_one_iff (G := G) (K := T'.left.residueField t)
      (T'.left.fromSpecResidueField t ≫ φ.left)
      a.toLineBundleClass).1 <| (mumfordClass_fiber_pullback_eq_one_iff G φ _ a).1 <|
        mem_rigidifiedPicardZeroSubgroup_iff_residueFiber.1 ha t
    rw [ht] at h
    exact (mumfordClass_residueFiber_eq_one_iff (G := G) _ _).2 h

/-- The field-valued points of the translation-invariant rigidified Picard functor are the
rigidified classes with trivial Mumford class on that field's fibre, when this fibre is
universally closed, locally of finite type and geometrically integral. -/
theorem mem_rigidifiedPicardZeroSubgroup_mk_iff_of_field {k : Type u} [Field k]
    (g : Spec (.of k) ⟶ S) [UniversallyClosed (pullback.fst g G.hom)]
    [LocallyOfFiniteType (pullback.fst g G.hom)] [GeometricallyIntegral (pullback.fst g G.hom)]
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))) :
    a ∈ rigidifiedPicardZeroSubgroup G (Over.mk g) ↔
      mumfordClass (Over.mk (pullback.fst g G.hom))
        (RigidifiedLineBundleClass.toLineBundleClass a) = 1 := by
  rw [mem_rigidifiedPicardZeroSubgroup_iff]
  refine ⟨fun ha ↦ ?_, fun ha Ω _ _ t ↦ ?_⟩
  · let b : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    exact (mumfordClass_pullback_fiberToBaseChange_eq_one_iff (G := G) g b _).mp
      (ha (AlgebraicClosure k) b)
  · exact (mumfordClass_pullback_fiberToBaseChange_eq_one_iff (G := G) g t _).mpr ha

end TauCeti.GroupScheme
