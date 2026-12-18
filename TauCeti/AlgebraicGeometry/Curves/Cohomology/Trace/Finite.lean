/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Pushforward
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

/-!
# Finite trace duality for smooth proper curves

For a finite flat morphism, the differential trace pairing identifies the direct image of
relative differentials with the internal Hom from the direct image of the structure sheaf
to the target differentials. The proof uses residue duality and the projection formula
to check the induced map on morphisms from finite locally free sheaves.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed BraidedCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

noncomputable section

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

local notation "O" => 𝟙_ X.Modules
local notation "B" => Functor.obj (pushforward f) O
local notation "P" => Functor.obj (pushforward f) (Scheme.relativeDifferentials k X)
local notation "Q" => Functor.obj (ihom B) (Scheme.relativeDifferentials k Y)

section Affine

variable [IsAffineHom f]

/-- The trace pairing sends a differential to the functional obtained by multiplying it by
a section of the finite algebra and taking its trace. -/
def residueTracePairing : P ⟶ Q :=
  curry ((β_ B P).hom ≫ Functor.LaxMonoidal.μ (pushforward f) (X.relativeDifferentials k) O ≫
    (pushforward f).map (ρ_ (X.relativeDifferentials k)).hom ≫ residueTracePushforward f)

/-- Uncurrying the trace pairing recovers multiplication followed by the trace. -/
theorem uncurry_residueTracePairing :
    uncurry (residueTracePairing (k := k) f) =
      (β_ B P).hom ≫ Functor.LaxMonoidal.μ (pushforward f) (X.relativeDifferentials k) O ≫
        (pushforward f).map (ρ_ (X.relativeDifferentials k)).hom ≫ residueTracePushforward f :=
  uncurry_curry _

private def traceProjection (E : Y.Modules) :
    B ⊗ E ⟶ (pushforward f).obj ((pullback f).obj E) :=
  (β_ B E).hom ≫ f.tensorPushforwardHom E O ≫
    (pushforward f).map (ρ_ ((pullback f).obj E)).hom

private theorem traceProjection_comp (E : Y.Modules) (a : E ⟶ P) :
    uncurry (a ≫ residueTracePairing f) = traceProjection f E ≫
      (pushforward f).map (((pullbackPushforwardAdjunction f).homEquiv _ _).symm a) ≫
        residueTracePushforward f := by
  let adj := pullbackPushforwardAdjunction f
  let b := (adj.homEquiv _ _).symm a
  have ha : adj.unit.app E ≫ (pushforward f).map b = a := by
    exact (adj.homEquiv_unit E _ b).symm.trans (Equiv.apply_symm_apply _ _)
  simp only [uncurry_natural_left, uncurry_residueTracePairing, traceProjection,
    f.tensorPushforwardHom_def, Category.assoc]
  conv_lhs => rw [braiding_naturality_right_assoc, ← ha]
  simp only [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, rightUnitor_naturality,
    CategoryTheory.Functor.map_comp_assoc]

private theorem bijective_comp_residueTracePairing (E : FiniteLocallyFreeSheaf Y) :
    Function.Bijective (fun a : E.obj ⟶ P ↦ a ≫ residueTracePairing f) := by
  have : IsIso (f.tensorPushforwardHom E.obj O) :=
    f.isIso_tensorPushforwardHom E O
  have : IsIso (traceProjection f E.obj) := by
    unfold traceProjection
    infer_instance
  let e := ((pullbackPushforwardAdjunction f).homEquiv E.obj (X.relativeDifferentials k)).symm
  let d := residueDualityPushforwardEquiv (k := k) f ((pullback f).obj E.obj)
  let j := Iso.homCongr (asIso (traceProjection f E.obj)).symm
    (Iso.refl (Y.relativeDifferentials k))
  let c := (ihom.adjunction B).homEquiv E.obj (Y.relativeDifferentials k)
  have h : (fun a : E.obj ⟶ P ↦ a ≫ residueTracePairing f) =
      c ∘ j ∘ d ∘ e := by
    funext a
    apply uncurry_injective
    rw [traceProjection_comp]
    simp [c, j, d, e, residueDualityPushforwardEquiv_apply,
      ← MonoidalClosed.homEquiv_symm_apply_eq]
  rw [h]
  exact c.bijective.comp (j.bijective.comp (d.bijective.comp e.bijective))

end Affine

/-- For a finite flat map, the residue trace pairing identifies the direct image of the
source differentials with the sheaf of linear maps from the finite algebra to the target
differentials. -/
theorem isIso_residueTracePairing [IsFinite f] [Flat f] :
    IsIso (residueTracePairing (k := k) f) := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have hE : isFiniteLocallyFree Y P :=
    isFiniteLocallyFree_pushforward f (isFiniteLocallyFree_relativeDifferentials k X)
  have hF : isFiniteLocallyFree Y Q :=
    ObjectProperty.IsMonoidalClosed.prop_ihom B (Y.relativeDifferentials k)
      (isFiniteLocallyFree_pushforward_unit f) (isFiniteLocallyFree_relativeDifferentials k Y)
  obtain ⟨i, hi⟩ : ∃ i : Q ⟶ P, i ≫ residueTracePairing f = 𝟙 Q :=
    (bijective_comp_residueTracePairing f ⟨Q, hF⟩).surjective (𝟙 Q)
  refine ⟨⟨i, (bijective_comp_residueTracePairing f ⟨P, hE⟩).injective ?_, hi⟩⟩
  simp [Category.assoc, hi]

end

end TauCeti.AlgebraicGeometry
