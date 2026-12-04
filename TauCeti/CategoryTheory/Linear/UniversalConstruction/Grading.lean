/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.UniversalConstruction.Basic
public import TauCeti.CategoryTheory.Linear.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Monoidal
public import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Graded state spaces from outgoing tests

A homogeneous evaluation on a category with internally graded morphisms has a homogeneous
outgoing-test radical. The quotient state spaces therefore inherit internal gradings, and
a morphism of degree `d` induces a map on states of degree `d`. On degree-zero morphisms
this gives a functor to graded modules, compatible with forgetting the grading.

The coefficient ring may itself be graded: its homogeneous scalars act on states in their
original degrees. In particular, the construction retains the full coefficient action rather
than replacing it by the degree-zero subring. No finiteness or perfect-pairing assumption is
needed. The identity-filling unit comparison is graded for an evaluation of any degree.
For a multiplicative normalized evaluation of degree zero, the state space of the
distinguished object is the regular graded coefficient module.

The underlying universal construction follows C. Blanchet, N. Habegger, G. Masbaum and
P. Vogel, *Topological quantum field theories derived from the Kauffman bracket*,
Topology 34 (1995), Proposition 1.1, and H. Goertz, L. Marino and P. Wedrich,
*Monoidal 2-categories from foam evaluation*, arXiv:2602.11120v1, Lemmas 3.18–3.19.
-/

public section

noncomputable section

namespace TauCeti.UniversalConstruction

open CategoryTheory

universe u v w w'

variable {k : Type w} [CommRing k] {R : Type w'} [CommRing R] [Algebra k R]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [Linear k C]
  (G : HomGrading k C) (U : C) (ev : (U ⟶ U) →ₗ[R] R)
  [∀ X Y : C, IsScalarTower k R (X ⟶ Y)]

section Grading

variable (ℛ : ℤ → Submodule k R) [DirectSum.Decomposition ℛ]
  {e : ℤ} (hev : LinearMap.IsHomogeneous ev (G.hom U U).piece ℛ e)

omit [∀ X Y : C, IsScalarTower k R (X ⟶ Y)] in
include hev in
/-- A homogeneous evaluation has a homogeneous outgoing-test radical, even when the
coefficient ring has nonzero homogeneous pieces outside degree zero. -/
theorem isHomogeneous_radical (X : C) :
    DirectSum.SetLike.IsHomogeneous (G.hom U X).piece (radical U ev X) := by
  intro p a ha
  rw [mem_radical_iff]
  intro b
  induction b using DirectSum.Decomposition.inductionOn (G.hom X U).piece with
  | zero => simp
  | add b c hb hc => simp [Preadditive.comp_add, hb, hc]
  | @homogeneous q b =>
    let L := ev.comp (Linear.rightComp R U (b : X ⟶ U))
    have hL : LinearMap.IsHomogeneous L (G.hom U X).piece ℛ (q + e) := by
      refine LinearMap.isHomogeneous_def.mpr fun r x hx => ?_
      convert hev.map_mem (G.comp_mem hx b.property) using 1 <;> simp [L, add_assoc]
    have h := hL.map_decompose p a
    have hz : L a = 0 := (mem_radical_iff U ev a).mp ha b
    rw [hz] at h
    simpa [L] using h

/-- The state grading induced by the grading of fillings. -/
def stateGrading (X : C) : InternalGrading k (State U ev X) ℤ :=
  (G.hom U X).quotient (radical U ev X) (isHomogeneous_radical G U ev ℛ hev X)

/-- A state is homogeneous exactly when it has a homogeneous filling representative. -/
theorem mem_stateGrading_piece_iff {X : C} {p : ℤ} {x : State U ev X} :
    x ∈ (stateGrading G U ev ℛ hev X).piece p ↔
      ∃ a ∈ (G.hom U X).piece p, Submodule.Quotient.mk a = x :=
  InternalGrading.mem_quotient_piece_iff ..

/-- The class of a homogeneous filling has the same degree. -/
theorem mk_mem_stateGrading_piece {X : C} {p : ℤ} {a : U ⟶ X}
    (ha : a ∈ (G.hom U X).piece p) :
    (Submodule.Quotient.mk a : State U ev X) ∈ (stateGrading G U ev ℛ hev X).piece p :=
  (mem_stateGrading_piece_iff G U ev ℛ hev).mpr ⟨a, ha, rfl⟩

/-- A homogeneous morphism induces a homogeneous state map of the same degree. -/
theorem isHomogeneous_stateMap {X Y : C} {d : ℤ} {f : X ⟶ Y}
    (hf : f ∈ (G.hom X Y).piece d) :
    LinearMap.IsHomogeneous (stateMap U ev f)
      (stateGrading G U ev ℛ hev X).piece (stateGrading G U ev ℛ hev Y).piece d := by
  refine LinearMap.isHomogeneous_def.mpr fun p x hx => ?_
  obtain ⟨a, ha, rfl⟩ := (mem_stateGrading_piece_iff G U ev ℛ hev).mp hx
  rw [stateMap_mk]
  exact mk_mem_stateGrading_piece G U ev ℛ hev (G.comp_mem ha hf)

/-- Evaluation against a homogeneous outgoing test adds its degree and the evaluation degree. -/
theorem statePairing_mem_of_mem {X : C} {p q : ℤ} {x : State U ev X} {b : X ⟶ U}
    (hx : x ∈ (stateGrading G U ev ℛ hev X).piece p)
    (hb : b ∈ (G.hom X U).piece q) : statePairing U ev X x b ∈ ℛ (p + q + e) := by
  obtain ⟨a, ha, rfl⟩ := (mem_stateGrading_piece_iff G U ev ℛ hev).mp hx
  simpa only [statePairing_mk, pairing_apply] using hev.map_mem (G.comp_mem ha hb)

/-- Homogeneous projection commutes with taking a filling's state class. -/
@[simp] theorem decompose_stateGrading_mk (X : C) (p : ℤ) (a : U ⟶ X) :
    (DirectSum.decompose (stateGrading G U ev ℛ hev X).piece
      (Submodule.Quotient.mk a) p : State U ev X) =
        Submodule.Quotient.mk (DirectSum.decompose (G.hom U X).piece a p : U ⟶ X) :=
  InternalGrading.decompose_quotient_mk ..

/-- For a multiplicative normalized evaluation of degree zero, the unit state equivalence
preserves degree over the full coefficient ring. -/
theorem isHomogeneous_unitEquiv
    (hev₀ : LinearMap.IsHomogeneous ev (G.hom U U).piece ℛ 0)
    (hmul : ∀ a b : U ⟶ U, ev (a ≫ b) = ev a * ev b) (hone : ev (𝟙 U) = 1) :
    LinearMap.IsHomogeneous (unitEquiv U ev hmul hone).toLinearMap
      (stateGrading G U ev ℛ hev₀ U).piece ℛ 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun p x hx => ?_
  obtain ⟨a, ha, rfl⟩ := (mem_stateGrading_piece_iff G U ev ℛ hev₀).mp hx
  simpa only [LinearEquiv.coe_toLinearMap, unitEquiv_mk] using hev₀.map_mem ha

end Grading

section Coefficients

variable (ℛ : ℤ → Submodule k R) [DirectSum.Decomposition ℛ]
  {e : ℤ} (hev : LinearMap.IsHomogeneous ev (G.hom U U).piece ℛ e)
  [∀ X : C, SetLike.GradedSMul ℛ (G.hom U X).piece]

/-- The state space as a module over the full graded coefficient ring. -/
abbrev gradedState (X : C) : GradedModuleCat.{v} ℛ where
  carrier := State U ev X
  grading := stateGrading G U ev ℛ hev X
  gradedSMul := ⟨fun {_ _} r _ hr hx => by
    obtain ⟨a, ha, rfl⟩ := (mem_stateGrading_piece_iff G U ev ℛ hev).mp hx
    exact (mem_stateGrading_piece_iff G U ev ℛ hev).mpr
      ⟨r • a, SetLike.GradedSMul.smul_mem hr ha, rfl⟩⟩

/-- The graded state functor, defined on the degree-zero category. All homogeneous state maps
remain available through `isHomogeneous_stateMap`. -/
-- The object carrier must reduce to `State` for the quotient and graded-module APIs to agree.
@[expose, implicit_reducible, simps obj]
def gradedStateFunctor : G.DegreeZero ⥤ GradedModuleCat.{v} ℛ where
  obj X := gradedState G U ev ℛ hev X.obj
  map f := GradedModuleCat.ofHom (stateMap U ev f.val)
    (isHomogeneous_stateMap G U ev ℛ hev f.property)
  map_id X := GradedModuleCat.hom_ext (stateMap_id U ev X.obj)
  map_comp f g := GradedModuleCat.hom_ext (stateMap_comp U ev f.val g.val)

/-- The underlying state map is postcomposition on representatives. -/
@[simp] theorem gradedStateFunctor_map_hom {X Y : G.DegreeZero} (f : X ⟶ Y) :
    ((gradedStateFunctor G U ev ℛ hev).map f).hom = stateMap U ev f.val := (rfl)

instance : (gradedStateFunctor G U ev ℛ hev).Additive where
  map_add := by
    intros
    apply GradedModuleCat.hom_ext
    simp only [GradedModuleCat.hom_add, gradedStateFunctor_map_hom, HomGrading.DegreeZero.val_add,
      stateMap_add]

instance : (gradedStateFunctor G U ev ℛ hev).Linear k where
  map_smul f r := by
    apply GradedModuleCat.hom_ext
    rw [GradedModuleCat.hom_smul, gradedStateFunctor_map_hom, gradedStateFunctor_map_hom,
      HomGrading.DegreeZero.val_smul]
    simpa only [IsScalarTower.algebraMap_smul] using
      stateMap_smul U ev (algebraMap k R r) f.val

/-- Forgetting the state grading recovers the original state functor on degree-zero morphisms. -/
theorem gradedStateFunctor_comp_toModuleCat :
    gradedStateFunctor G U ev ℛ hev ⋙ GradedModuleCat.toModuleCat =
      G.forget ⋙ stateFunctor U ev := (rfl)

section Unit

open MonoidalCategory

-- The tensor unit uses the same universe for scalars and module carriers.
variable {R : Type v} [CommRing R] [Algebra k R] [Linear R C]
  [∀ X Y : C, IsScalarTower k R (X ⟶ Y)]
  (ev : (U ⟶ U) →ₗ[R] R) (ℛ : ℤ → Submodule k R) [GradedAlgebra ℛ]
  {e : ℤ} (hev : LinearMap.IsHomogeneous ev (G.hom U U).piece ℛ e)
  [∀ X : C, SetLike.GradedSMul ℛ (G.hom U X).piece]

/-- The identity filling gives a degree-preserving unit comparison, even for an evaluation
whose degree is nonzero. -/
def gradedUnitComparison : 𝟙_ (GradedModuleCat.{v} ℛ) ⟶
    gradedState G U ev ℛ hev U :=
  GradedModuleCat.ofHom (LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk (𝟙 U))) <| by
    refine LinearMap.isHomogeneous_def.mpr fun p r hr => ?_
    rw [GradedModuleCat.tensorUnit_grading, InternalGrading.ofDecomposition_piece] at hr
    rw [LinearMap.toSpanSingleton_apply R _ _ r, ← Submodule.Quotient.mk_smul, add_zero]
    apply mk_mem_stateGrading_piece G U ev ℛ hev
    simpa only [vadd_eq_add, add_zero] using SetLike.GradedSMul.smul_mem hr (G.id_mem U)

/-- Forgetting grading gives the identity-filling map. -/
@[simp] theorem gradedUnitComparison_hom :
    (gradedUnitComparison G U ev ℛ hev).hom =
      LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk (𝟙 U)) := (rfl)

/-- A multiplicative normalized evaluation of degree zero identifies states of the distinguished
object with the regular graded coefficient module. -/
def gradedUnitIso
    (hev₀ : LinearMap.IsHomogeneous ev (G.hom U U).piece ℛ 0)
    (hmul : ∀ a b : U ⟶ U, ev (a ≫ b) = ev a * ev b)
    (hone : ev (𝟙 U) = 1) :
    gradedState G U ev ℛ hev₀ U ≅ 𝟙_ (GradedModuleCat.{v} ℛ) :=
  GradedModuleCat.isoMk (unitEquiv U ev hmul hone) fun p z ↦ by
    simpa only [GradedModuleCat.tensorUnit_grading, InternalGrading.ofDecomposition_piece] using
      (LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff
        (isHomogeneous_unitEquiv G U ev ℛ hev₀ hmul hone) p z).symm

/-- The unit isomorphism evaluates an endomorphism of the distinguished object. -/
@[simp] theorem gradedUnitIso_hom_mk
    (hev₀ : LinearMap.IsHomogeneous ev (G.hom U U).piece ℛ 0)
    (hmul : ∀ a b : U ⟶ U, ev (a ≫ b) = ev a * ev b)
    (hone : ev (𝟙 U) = 1) (a : U ⟶ U) :
    (gradedUnitIso G U ev ℛ hev₀ hmul hone).hom.hom (Submodule.Quotient.mk a) = ev a := by
  simpa only [gradedUnitIso, GradedModuleCat.isoMk_hom_hom, LinearEquiv.coe_toLinearMap] using
    unitEquiv_mk U ev hmul hone a

/-- The inverse unit isomorphism is the identity-filling comparison. -/
@[simp] theorem gradedUnitIso_inv
    (hev₀ : LinearMap.IsHomogeneous ev (G.hom U U).piece ℛ 0)
    (hmul : ∀ a b : U ⟶ U, ev (a ≫ b) = ev a * ev b)
    (hone : ev (𝟙 U) = 1) :
    (gradedUnitIso G U ev ℛ hev₀ hmul hone).inv = gradedUnitComparison G U ev ℛ hev₀ := by
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  simp only [gradedUnitIso, GradedModuleCat.isoMk_inv_hom, LinearEquiv.coe_toLinearMap,
    unitEquiv_symm_apply, gradedUnitComparison_hom, LinearMap.toSpanSingleton_apply R _ _ r]

end Unit

end Coefficients

end TauCeti.UniversalConstruction
