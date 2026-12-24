/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Fiber
public import TauCeti.AlgebraicGeometry.Fibers.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# Recognizing isomorphisms in proper families

A proper finitely presented morphism from a flat family that is an isomorphism on every
fibre is an isomorphism. Over a local base, finiteness on the closed fibre already gives
finiteness of the morphism when both families are proper.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry (smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq)

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S : Scheme.{u}}

private theorem fiber_mem_of_relative (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (f : X ⟶ Y) (g : Y ⟶ S) (y : Y)
    (h : P (pullback.snd f (g.fiberι (g y)))) : P (f.fiberToSpecResidueField y) :=
  MorphismProperty.pullback_snd_of_comp_eq f (g.fiberι (g y)) (g.asFiberHom y)
    (g.asFiberHom_fiberι y) h

/-- A proper morphism of finite presentation from a flat family is an isomorphism when its
restriction to every fibre of the target family is an isomorphism. -/
theorem isIso_of_isIso_pullback_fiberι (f : X ⟶ Y) (g : Y ⟶ S) [IsProper f]
    [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : ∀ s : S, IsIso (pullback.snd f (g.fiberι s))) : IsIso f := by
  have hf (y : Y) : IsIso (f.fiberToSpecResidueField y) :=
    fiber_mem_of_relative (MorphismProperty.isomorphisms _) f g y (h _)
  have : LocallyQuasiFinite f := locallyQuasiFinite_iff_isFinite_fiber.mpr fun y ↦ by
    have := hf y
    infer_instance
  have := IsFinite.of_isProper_of_locallyQuasiFinite f
  have := f.flat_of_flat_pullback_fiberι g fun s ↦ by have := h s; infer_instance
  apply f.isIso_iff_finrank_eq.mpr
  funext y
  have := h (g y)
  exact ((g.fiberι_asFiber y) ▸
    (f.finrank_pullback_snd (g.fiberι (g y)) (g.asFiber y)).symm).trans
      (congrFun (finrank_eq_one_of_isIso _) _)

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- For a universally closed scheme over a local ring, an open containing the entire
closed fibre is the whole scheme. -/
theorem eq_top_of_closedFiber_subset (p : X ⟶ Spec (.of R)) [UniversallyClosed p] (U : X.Opens)
    (h : ∀ x : X, p x = IsLocalRing.closedPoint R → x ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  let Z := p '' (U : Set X)ᶜ
  have hZ : IsClosed Z := p.isClosedMap _ U.isOpen.isClosed_compl
  obtain ⟨y, hy, he⟩ : IsLocalRing.closedPoint R ∈ Z :=
    (IsLocalRing.specializes_closedPoint (p x)).mem_closed hZ ⟨x, hx, rfl⟩
  exact hy (h y he)

/-- If the restriction of a proper morphism to the closed fibre of a proper family over
a local ring is finite, the morphism is finite. -/
theorem isFinite_of_isFinite_pullback_closedFiber (f : X ⟶ Y) (g : Y ⟶ Spec (.of R))
    [IsProper f] [UniversallyClosed (f ≫ g)]
    (h : IsFinite (pullback.snd f (g.fiberι (IsLocalRing.closedPoint R)))) : IsFinite f := by
  have : LocallyQuasiFinite f := f.quasiFiniteLocus_eq_top_iff.mp <|
    (f ≫ g).eq_top_of_closedFiber_subset f.quasiFiniteLocus fun x hx ↦ by
      have hy : g (f x) = IsLocalRing.closedPoint R := hx
      have hf := fiber_mem_of_relative (P := @IsFinite) f g (f x) (hy ▸ h)
      exact f.quasiFiniteAt_of_isFinite_fiberToSpecResidueField (x := x)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

private theorem surjective_of_finite_curve (f : X ⟶ Y) [IsFinite f]
    [IrreducibleSpace X] [IrreducibleSpace Y] [Nontrivial X]
    (hy : topologicalKrullDim Y ≤ 1) : Surjective f := by
  have hgen : f (genericPoint X) = genericPoint Y := by
    by_contra hn
    let z := f (genericPoint X)
    have hc : IsClosed ({z} : Set Y) :=
      TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint hy hn
    have he : f ⁻¹' {z} = Set.univ := Set.eq_univ_of_forall fun x ↦
      ((genericPoint_specializes x).map f.continuous).mem_closed hc rfl
    have hd := f.isDiscrete_preimage_singleton_of_isFinite_fiberToSpecResidueField z
    rw [he] at hd
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    exact hxy (hd.subsingleton_of_isPreirreducible PreirreducibleSpace.isPreirreducible_univ
      (Set.mem_univ x) (Set.mem_univ y))
  exact ⟨fun y ↦ (genericPoint_specializes y).mem_closed f.isClosedMap.isClosed_range ⟨_, hgen⟩⟩

/-- A finite map between smooth families of geometrically integral curves is flat. On each
field fibre it is dominant, and the local rings of the smooth target curve are valuation rings. -/
theorem flat_of_finite_of_smooth_curves (f : X ⟶ Y) (g : Y ⟶ S) [IsFinite f]
    [SmoothOfRelativeDimension 1 (f ≫ g)] [SmoothOfRelativeDimension 1 g]
    [GeometricallyIntegral (f ≫ g)] [GeometricallyIntegral g] : Flat f := by
  have := SmoothOfRelativeDimension.smooth 1 (f ≫ g)
  have := SmoothOfRelativeDimension.smooth 1 g
  have := locallyOfFinitePresentation_of_comp f g
  have dim (Z : Scheme.{u}) (p : Z ⟶ S) [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]
      (s : S) : topologicalKrullDim (p.fiber s) = 1 := by
    have := SmoothOfRelativeDimension.smooth 1 p
    exact (smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq p).mp
      (inferInstance : SmoothOfRelativeDimension 1 p) s
  apply f.flat_of_flat_pullback_fiberι g
  intro s
  let m := f.fiberCompMap g s
  have h := (isPullback_fiberCompMap f g s).flip
  have : IsFinite m := MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance
  have : Nontrivial ((f ≫ g).fiber s) := by
    by_contra! he
    have hh := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr he
    exact one_ne_zero ((dim _ (f ≫ g) s).symm.trans hh)
  have := surjective_of_finite_curve m (dim _ g s).le
  let p : g.fiber s ⟶ Spec (.of (S.residueField s)) := g.fiberToSpecResidueField s
  have : Smooth p := inferInstanceAs (Smooth (pullback.snd g (S.fromSpecResidueField s)))
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 p :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field p).mpr (dim _ g s).le
  have hm : Flat m := m.flat_of_isDominant_of_smooth p
  rw [← h.isoPullback_inv_snd]
  infer_instance

/-- A morphism between proper smooth geometrically integral curves over a local ring is an
isomorphism whenever its restriction to the closed fibre is an isomorphism. -/
theorem isIso_of_isIso_closedFiber_of_smooth_curves (f : X ⟶ Y) (g : Y ⟶ Spec (.of R))
    [IsProper (f ≫ g)] [IsProper g]
    [SmoothOfRelativeDimension 1 (f ≫ g)] [SmoothOfRelativeDimension 1 g]
    [GeometricallyIntegral (f ≫ g)] [GeometricallyIntegral g]
    (h : IsIso (pullback.snd f (g.fiberι (IsLocalRing.closedPoint R)))) : IsIso f := by
  have := IsProper.of_comp f g
  have := SmoothOfRelativeDimension.smooth 1 (f ≫ g)
  have := SmoothOfRelativeDimension.smooth 1 g
  have := locallyOfFinitePresentation_of_comp f g
  have := f.isFinite_of_isFinite_pullback_closedFiber g inferInstance
  have := f.flat_of_finite_of_smooth_curves g
  let U : Y.Opens := ⟨{y | f.finrank y = 1}, f.isLocallyConstant_finrank.isOpen_fiber 1⟩
  have hU : U = ⊤ := g.eq_top_of_closedFiber_subset U fun y hy ↦ by
    have hf : IsIso (pullback.snd f (g.fiberι (g y))) := hy ▸ h
    change f.finrank y = 1
    exact ((g.fiberι_asFiber y) ▸
      (f.finrank_pullback_snd (g.fiberι (g y)) (g.asFiber y)).symm).trans
        (congrFun (finrank_eq_one_of_isIso _) _)
  exact f.isIso_iff_finrank_eq.mpr (funext fun y ↦
    show y ∈ U from hU ▸ (Set.mem_univ y))

end AlgebraicGeometry.Scheme.Hom
