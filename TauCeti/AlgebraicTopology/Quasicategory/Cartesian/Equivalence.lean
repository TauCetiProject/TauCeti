/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# Cartesian and coCartesian lifts of equivalences

For an inner fibration over a quasicategory, an edge is an equivalence precisely when
it is Cartesian and lies over an equivalence (Higher Topos Theory, Proposition 2.4.1.5).
The dual criterion holds for coCartesian edges. Consequently both Cartesian and
coCartesian fibrations over a quasicategory are categorical fibrations.

Over a Kan complex all base edges are equivalences. A categorical fibration therefore
admits both Cartesian and coCartesian lifts (HTT, Proposition 3.3.1.8).
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet

variable {X S : SSet.{u}}

namespace Edge

variable {x y : X _⦋0⦌} {f : Edge x y}

/-- An edge is Cartesian exactly when its reversal is coCartesian over the opposite base.
The two comparison squares are pullbacks because double reversal is an isomorphism. -/
lemma isCartesian_iff_isCoCartesian_opEquiv (f : Edge x y) (p : X ⟶ S) :
    f.IsCartesian p ↔ (opEquiv f).IsCoCartesian (opFunctor.map p) := by
  rw [isCoCartesian_iff_isCartesian_opEquiv]
  constructor
  · intro hf
    have sq : IsPullback (opFunctorCompOpFunctorIso.hom.app X)
        (opFunctor.map (opFunctor.map p)) p (opFunctorCompOpFunctorIso.hom.app S) :=
      IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
    exact IsCartesian.of_isPullback sq (f := opEquiv (opEquiv f)) (hf.of_edge_eq (by
      rw [map_edge, opEquiv_edge, opEquiv_edge]; rfl))
  · intro hf
    have sq : IsPullback (opFunctorCompOpFunctorIso.inv.app X) p
        (opFunctor.map (opFunctor.map p)) (opFunctorCompOpFunctorIso.inv.app S) :=
      IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.inv.naturality p).symm⟩
    exact IsCartesian.of_isPullback sq (f := f) (hf.of_edge_eq (by
      rw [map_edge, opEquiv_edge, opEquiv_edge]; rfl))

/-- An equivalence is coCartesian for any inner fibration over a quasicategory.
The required relative outer horns lift by Joyal's theorem. -/
lemma IsEquivalence.isCoCartesian [Quasicategory S] (hf : f.IsEquivalence)
    (p : X ⟶ S) [InnerFibration p] : f.IsCoCartesian p := by
  refine isCoCartesian_of_hornFilling_zero f p fun n a b ha hab ↦ ?_
  have sq : CommSq a Λ[n + 2, 0].ι p b := ⟨hab⟩
  have := InnerFibration.hasLift_horn_zero p sq
    ((isEquivalence_iff_of_edge_eq (e := mk' _) (e' := f) ha).2 hf)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- An edge of an inner fibration over a quasicategory is an equivalence precisely when
it is coCartesian and lies over an equivalence (dual of HTT Proposition 2.4.1.5). -/
theorem isEquivalence_iff_isCoCartesian_and_map [Quasicategory S] (f : Edge x y)
    (p : X ⟶ S) [InnerFibration p] :
    f.IsEquivalence ↔ f.IsCoCartesian p ∧ (f.map p).IsEquivalence := by
  refine ⟨fun h ↦ ⟨h.isCoCartesian p, h.map p⟩, fun ⟨hf, h⟩ ↦ ?_⟩
  have := quasicategory_of_innerFibration p
  let q := stdSimplex.isTerminalObj₀.from S
  exact (isEquivalence_iff_isCoCartesian f (p ≫ q) stdSimplex.isTerminalObj₀).2
    (hf.comp ((isEquivalence_iff_isCoCartesian _ q stdSimplex.isTerminalObj₀).1 h))

/-- An edge of an inner fibration over a quasicategory is an equivalence precisely when
it is Cartesian and lies over an equivalence (HTT Proposition 2.4.1.5). -/
theorem isEquivalence_iff_isCartesian_and_map [Quasicategory S] (f : Edge x y)
    (p : X ⟶ S) [InnerFibration p] :
    f.IsEquivalence ↔ f.IsCartesian p ∧ (f.map p).IsEquivalence := by
  rw [← isEquivalence_opEquiv_iff f, isEquivalence_iff_isCoCartesian_and_map _
    (opFunctor.map p), ← isCartesian_iff_isCoCartesian_opEquiv,
    ← isEquivalence_iff_of_edge_eq (opEquiv_map_edge f p), isEquivalence_opEquiv_iff]

end Edge

/-- Reversing a Cartesian fibration gives a coCartesian fibration. -/
lemma CartesianFibration.op (p : X ⟶ S) [CartesianFibration p] :
    CoCartesianFibration (opFunctor.map p) where
  exists_isCoCartesian_lift {y t} e := by
    let e' : Edge (S.opObjEquiv t) (p.app _ (X.opObjEquiv y)) := Edge.opEquiv.symm e
    obtain ⟨x, f, hf, h⟩ := CartesianFibration.exists_isCartesian_lift (p := p) e'
    refine ⟨_, Edge.opEquiv f, (Edge.isCartesian_iff_isCoCartesian_opEquiv f p).1 hf, ?_⟩
    refine (Edge.opEquiv_map_edge f p).symm.trans ?_
    rw [Edge.opEquiv_edge, h, show e'.edge = S.opObjEquiv e.edge from Edge.opEquiv_symm_edge _]
    exact S.opObjEquiv.symm_apply_apply _

section

variable [Quasicategory S] (p : X ⟶ S)

/-- A categorical fibration over a quasicategory also lifts equivalences with prescribed
target. Lift the inverse with prescribed source, then lift an inverse triangle. -/
theorem CategoricalFibration.exists_isEquivalence_lift_target [CategoricalFibration p]
    (y : X _⦋0⦌) {s : S _⦋0⦌} (e : Edge s (p.app _ y)) (he : e.IsEquivalence) :
    ∃ (x : X _⦋0⦌) (f : Edge x y), f.IsEquivalence ∧ p.app _ f.edge = e.edge := by
  have := quasicategory_of_innerFibration p
  let I := he.invStruct
  obtain ⟨x, g, hg, hpg⟩ := exists_isEquivalence_lift (p := p) y I.inv
    (I.invHomId.isEquivalence₀₁ he (Edge.isEquivalence_id _))
  obtain ⟨f, c, hc⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero p
    I.invHomId.simplex g (Edge.id y) (I.invHomId.d₂.trans hpg.symm)
    (by rw [I.invHomId.d₁, ← Edge.map_id y p, Edge.map_edge])
    fun a ha hab ↦ (hg.isCoCartesian p).exists_lift_horn_zero a ha _ hab
  refine ⟨x, f, c.isEquivalence₁₂ hg (Edge.isEquivalence_id _), ?_⟩
  rw [← c.d₀, δ_naturality_apply, hc, I.invHomId.d₀]

/-- A coCartesian fibration over a quasicategory lifts equivalences with prescribed source. -/
instance CoCartesianFibration.categoricalFibration [CoCartesianFibration p] :
    CategoricalFibration p where
  exists_isEquivalence_lift x _ e he := by
    obtain ⟨y, f, hf, h⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x) e
    exact ⟨y, f, (Edge.isEquivalence_iff_isCoCartesian_and_map f p).2
      ⟨hf, (Edge.isEquivalence_iff_of_edge_eq h).2 he⟩, h⟩

/-- A Cartesian fibration over a quasicategory is a categorical fibration.
Lift in the opposite fibration with prescribed target. -/
instance CartesianFibration.categoricalFibration [CartesianFibration p] :
    CategoricalFibration p where
  exists_isEquivalence_lift x _ e he := by
    have := CartesianFibration.op p
    obtain ⟨y, f, hf, h⟩ := CategoricalFibration.exists_isEquivalence_lift_target
      (opFunctor.map p) (X.opObjEquiv.symm x) (Edge.opEquiv e)
      ((Edge.isEquivalence_opEquiv_iff e).2 he)
    let g : Edge x (X.opObjEquiv y) := Edge.opEquiv.symm f
    refine ⟨_, g, (Edge.isEquivalence_opEquiv_iff g).1 ?_, ?_⟩
    · refine (Edge.isEquivalence_iff_of_edge_eq (e' := f) ?_).2 hf
      rw [Edge.opEquiv_edge, show g.edge = X.opObjEquiv f.edge from Edge.opEquiv_symm_edge _]
      exact X.opObjEquiv.symm_apply_apply _
    · rw [show g.edge = X.opObjEquiv f.edge from Edge.opEquiv_symm_edge _]
      exact congrArg S.opObjEquiv (h.trans (Edge.opEquiv_edge e))

end

/-- Over a Kan complex a categorical fibration is Cartesian. Lift each base edge as an
equivalence with prescribed target. -/
theorem categoricalFibration_iff_cartesianFibration_of_kanComplex [KanComplex S] (p : X ⟶ S) :
    CategoricalFibration p ↔ CartesianFibration p := by
  refine ⟨fun h ↦ { exists_isCartesian_lift := fun {y s} e ↦ ?_ }, fun _ ↦ inferInstance⟩
  obtain ⟨x, f, hf, he⟩ := CategoricalFibration.exists_isEquivalence_lift_target p y e
    (Edge.isEquivalence_of_kanComplex e)
  exact ⟨x, f, ((Edge.isEquivalence_iff_isCartesian_and_map f p).1 hf).1, he⟩

/-- Over a Kan complex a categorical fibration is coCartesian. Lift each base edge as an
equivalence with prescribed source. -/
theorem categoricalFibration_iff_coCartesianFibration_of_kanComplex [KanComplex S] (p : X ⟶ S) :
    CategoricalFibration p ↔ CoCartesianFibration p := by
  refine ⟨fun h ↦ { exists_isCoCartesian_lift := fun {x t} e ↦ ?_ }, fun _ ↦ inferInstance⟩
  obtain ⟨y, f, hf, he⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) x e
    (Edge.isEquivalence_of_kanComplex e)
  exact ⟨y, f, hf.isCoCartesian p, he⟩

end SSet
