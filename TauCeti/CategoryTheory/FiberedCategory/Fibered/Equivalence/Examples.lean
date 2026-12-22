/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.FiberedCategory.HasFibers
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Sharpness examples for isofibrations and fibered equivalences

Counterexamples showing that the `IsIsofibration` hypothesis cannot be dropped from the transfer
and fiberwise equivalence criteria in
`TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic`:

1. The diagonal `Codiscrete Bool ⥤ Codiscrete Bool × Codiscrete Bool` is compatibly equivalent to
   the fibration `Codiscrete Unit ⥤ Codiscrete Unit × Codiscrete Unit`, yet is neither an
   isofibration nor fibered, and the compatible equivalence induces a functor from the empty fiber
   over `(false, true)` to a nonempty target fiber.
2. The inclusion `Discrete Unit ⥤ Discrete Bool` at `false` over `Discrete Unit ⥤ Codiscrete Bool`
   has fibered domain, base equivalence, cartesian preservation, and equivalences on all fibers,
   yet `Discrete Bool ⥤ Codiscrete Bool` is not an isofibration and the inclusion is not
   essentially surjective.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Functor Category IsHomLift

namespace TauCeti.CategoryTheory.FiberedCategory

private def codiscBoolEquiv : Codiscrete Bool ≌ Codiscrete Unit where
  functor := Codiscrete.functor fun _ => ()
  inverse := Codiscrete.functor fun _ => false
  unitIso := Codiscrete.natIso
  counitIso := Codiscrete.natIso

/-- Sharpness of `CompatibleEquivalence.isFibered_of_isIsofibration` and
`CompatibleEquivalence.isEquivalence_mapSquare`: the diagonal
`Codiscrete Bool ⥤ Codiscrete Bool × Codiscrete Bool` is compatibly equivalent to the diagonal on
`Codiscrete Unit`, which is fibered, yet the diagonal is neither an isofibration nor fibered,
and its fiber over `(⟨false⟩, ⟨true⟩)` is empty while the target fiber is nonempty. -/
lemma exists_compatibleEquivalence_diag_codiscreteBool :
    let p : Codiscrete Bool ⥤ Codiscrete Bool × Codiscrete Bool := Functor.diag (Codiscrete Bool)
    let q : Codiscrete Unit ⥤ Codiscrete Unit × Codiscrete Unit :=
      Functor.diag (Codiscrete Unit)
    ∃ (e₀ : (Codiscrete Bool × Codiscrete Bool) ≌ (Codiscrete Unit × Codiscrete Unit))
      (e : CompatibleEquivalence p q e₀),
      q.IsFibered ∧ ¬ p.IsIsofibration ∧ ¬ p.IsFibered ∧
        ¬ (Fiber.mapSquare e.functor_comp
          (Codiscrete.mk false, Codiscrete.mk true)).IsEquivalence := by
  let p : Codiscrete Bool ⥤ Codiscrete Bool × Codiscrete Bool := Functor.diag (Codiscrete Bool)
  let q : Codiscrete Unit ⥤ Codiscrete Unit × Codiscrete Unit :=
    Functor.diag (Codiscrete Unit)
  let e₀ := codiscBoolEquiv.prod codiscBoolEquiv
  let e : CompatibleEquivalence p q e₀ :=
    { equiv := codiscBoolEquiv
      functor_comp := rfl
      inverse_comp := rfl
      unit_isHomLift := fun x =>
        IsHomLift.of_fac p (e₀.unit.app (p.obj x)) (codiscBoolEquiv.unit.app x) rfl rfl rfl
      counit_isHomLift := fun y =>
        IsHomLift.of_fac q (e₀.counit.app (q.obj y)) (codiscBoolEquiv.counit.app y) rfl rfl rfl }
  have hnot : ¬ p.IsIsofibration := by
    intro hp
    let iso : (Codiscrete.mk false, Codiscrete.mk true) ≅ p.obj (Codiscrete.mk false) :=
      (Codiscrete.iso _ _).prod (Codiscrete.iso _ _)
    obtain ⟨b, φ, hφ⟩ := IsIsofibration.exists_iso_lift' (p := p) iso
    have hdom := IsHomLift.domain_eq p iso.hom φ.hom
    have h1 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.1.as) hdom
    have h2 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.2.as) hdom
    dsimp only [p] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
  refine ⟨e₀, e, ?_, hnot, ?_, ?_⟩
  · refine IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
    have hR : q.obj ⟨()⟩ = R := by rcases R with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩; rfl
    have hf : q.IsHomLift f (PUnit.unit : (⟨()⟩ : Codiscrete Unit) ⟶ a) :=
      IsHomLift.of_fac q f _ hR rfl rfl
    exact ⟨⟨()⟩, PUnit.unit, IsStronglyCartesian.of_iso q f (Codiscrete.iso ⟨()⟩ a)⟩
  · intro hp
    have : p.IsIsofibration := inferInstance
    exact hnot this
  · intro hfib
    let y : Fiber q (e₀.functor.obj (Codiscrete.mk false, Codiscrete.mk true)) := Fiber.mk rfl
    let x :=
      (Fiber.mapSquare e.functor_comp (Codiscrete.mk false, Codiscrete.mk true)).objPreimage y
    have h1 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.1.as) x.property
    have h2 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.2.as) x.property
    dsimp only [p] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)

private def sharpBaseProj : Discrete Unit ⥤ Discrete Unit :=
  𝟭 (Discrete Unit)

private def sharpTargetProj : Discrete Bool ⥤ Codiscrete Bool where
  obj b := Codiscrete.mk b.as
  map _ := ⟨⟩

private def sharpBaseFunctor : Discrete Unit ⥤ Codiscrete Bool :=
  Codiscrete.functor fun _ => false

private def sharpTotalFunctor : Discrete Unit ⥤ Discrete Bool where
  obj _ := ⟨false⟩
  map _ := 𝟙 _

private lemma sharpSquare :
    sharpTotalFunctor ⋙ sharpTargetProj = sharpBaseProj ⋙ sharpBaseFunctor :=
  rfl

private lemma sharpExample_fiber_isEquivalence (S : Discrete Unit) :
    (Fiber.mapSquare sharpSquare S).IsEquivalence := by
  let _inst₁ : HasFibers sharpBaseProj := HasFibers.canonical sharpBaseProj
  let _inst₂ : HasFibers sharpTargetProj := HasFibers.canonical sharpTargetProj
  let invS : Fiber sharpTargetProj (sharpBaseFunctor.obj S) ⥤ Fiber sharpBaseProj S :=
    { obj _ := Fiber.mk (p := sharpBaseProj) (a := S) (Subsingleton.elim _ _), map _ := 𝟙 _ }
  let mapS := Fiber.mapSquare sharpSquare S
  let eS : Fiber sharpBaseProj S ≌ Fiber sharpTargetProj (sharpBaseFunctor.obj S) :=
    { functor := mapS, inverse := invS
      unitIso := NatIso.ofComponents (fun x =>
        let iso : Fiber.fiberInclusion.obj x ≅ Fiber.fiberInclusion.obj ((mapS ⋙ invS).obj x) :=
          Discrete.eqToIso (Subsingleton.elim _ _)
        have : sharpBaseProj.IsHomLift (𝟙 S) iso.hom :=
          IsHomLift.of_fac sharpBaseProj _ _ (Subsingleton.elim _ _)
            (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        HasFibers.Fib.isoMk (p := sharpBaseProj) (S := S) iso inferInstance)
        (fun _ => Fiber.hom_ext (Subsingleton.elim _ _))
      counitIso := NatIso.ofComponents (fun y =>
        have hy0 : (invS ⋙ mapS).obj y =
            Fiber.mk (p := sharpTargetProj) (a := (⟨false⟩ : Discrete Bool)) rfl :=
          Subtype.ext rfl
        have hy : ((invS ⋙ mapS).obj y).val.as = y.val.as :=
          (congrArg (fun z : sharpTargetProj.Fiber (sharpBaseFunctor.obj S) => z.val.as)
            hy0).trans (congrArg Codiscrete.as y.property).symm
        let iso : Fiber.fiberInclusion.obj ((invS ⋙ mapS).obj y) ≅ Fiber.fiberInclusion.obj y :=
          Discrete.eqToIso hy
        have : sharpTargetProj.IsHomLift (𝟙 (sharpBaseFunctor.obj S)) iso.hom :=
          IsHomLift.of_fac sharpTargetProj _ _ ((invS ⋙ mapS).obj y).property y.property
            (Subsingleton.elim _ _)
        HasFibers.Fib.isoMk (p := sharpTargetProj) (S := sharpBaseFunctor.obj S) iso inferInstance)
        (fun _ => Fiber.hom_ext (Subsingleton.elim _ _)) }
  exact eS.isEquivalence_functor

/-- Sharpness of `essSurj_of_mapSquare`: `Discrete Bool ⥤ Codiscrete Bool` is not an isofibration,
and including `Discrete Unit` at `false` preserves cartesian morphisms and induces an equivalence
on every fiber over `Discrete Unit`, yet is not essentially surjective. -/
lemma exists_mapSquare_isEquivalence_not_essSurj :
    ∃ (p : Discrete Unit ⥤ Discrete Unit) (q : Discrete Bool ⥤ Codiscrete Bool)
      (F : Discrete Unit ⥤ Discrete Bool) (f : Discrete Unit ⥤ Codiscrete Bool)
      (w : F ⋙ q = p ⋙ f),
      p.IsFibered ∧ f.IsEquivalence ∧
        (∀ {R S : Discrete Unit} {a b : Discrete Unit} (u : R ⟶ S) (φ : a ⟶ b)
          [p.IsCartesian u φ], q.IsCartesian (f.map u) (F.map φ)) ∧
        (∀ S : Discrete Unit, (Fiber.mapSquare w S).IsEquivalence) ∧
        ¬ q.IsIsofibration ∧ ¬ F.EssSurj := by
  refine ⟨sharpBaseProj, sharpTargetProj, sharpTotalFunctor, sharpBaseFunctor, sharpSquare,
    ?_, ?_, ?_, sharpExample_fiber_isEquivalence, ?_, ?_⟩
  · refine IsFibered.of_exists_isStronglyCartesian fun a R u => ?_
    have : sharpBaseProj.IsHomLift u u := _root_.CategoryTheory.IsHomLift.map (p := sharpBaseProj) u
    exact ⟨R, u, IsStronglyCartesian.of_isIso sharpBaseProj u u⟩
  · exact
      ({ functor := sharpBaseFunctor
         inverse := { obj _ := ⟨()⟩, map _ := 𝟙 _ }
         unitIso := NatIso.ofComponents fun _ => Discrete.eqToIso rfl
         counitIso := Codiscrete.natIso } :
        Discrete Unit ≌ Codiscrete Bool).isEquivalence_functor
  · intro R S a b u φ _
    have : sharpTargetProj.IsHomLift (sharpBaseFunctor.map u) (sharpTotalFunctor.map φ) :=
      IsHomLift.map_of_comp_eq sharpSquare u φ
    have : sharpTargetProj.IsStronglyCartesian (sharpBaseFunctor.map u)
        (sharpTotalFunctor.map φ) :=
      IsStronglyCartesian.of_isIso sharpTargetProj (sharpBaseFunctor.map u)
        (sharpTotalFunctor.map φ)
    exact IsStronglyCartesian.isCartesian_of_isStronglyCartesian sharpTargetProj
      (sharpBaseFunctor.map u) (sharpTotalFunctor.map φ)
  · intro hq
    let iso : Codiscrete.mk true ≅ sharpTargetProj.obj ⟨false⟩ := Codiscrete.iso _ _
    obtain ⟨b, φ, hφ⟩ := IsIsofibration.exists_iso_lift' (p := sharpTargetProj) iso
    have hdom : b.as = true :=
      congrArg Codiscrete.as (IsHomLift.domain_eq sharpTargetProj iso.hom φ.hom)
    have hdisc : b = ⟨false⟩ := Discrete.ext (Discrete.eq_of_hom φ.hom)
    subst hdisc
    dsimp only at hdom
    exact Bool.false_ne_true hdom
  · intro hF
    obtain ⟨x, ⟨hx⟩⟩ := hF.mem_essImage (⟨true⟩ : Discrete Bool)
    exact Bool.false_ne_true (Discrete.eq_of_hom hx.hom)

end TauCeti.CategoryTheory.FiberedCategory
