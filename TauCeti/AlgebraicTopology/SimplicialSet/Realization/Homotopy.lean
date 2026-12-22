/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Relative homotopies and the realization–singular adjunction

Realizing a simplicial homotopy fixed on a subcomplex gives a continuous homotopy
fixed on the image of that subcomplex's realization. Conversely, for maps into a
singular simplicial set the realization–singular adjunction detects relative
homotopies. The prescribed subcomplex map need not be constant.

These comparisons use Mathlib's `SSet.RelativeMorphism.Homotopy` and
`ContinuousMap.HomotopyRel`, with the actual realization of the inclusion as the
relative locus. They allow simplicial and continuous representatives with fixed
boundary data to be compared before passing to homotopy classes.

The construction extends the prism comparison of
`TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization` and Mathlib's
`TopCat.Homotopy.toSSet` to prescribed subcomplex maps.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Convexity
open scoped Simplicial

namespace SSet.RelativeMorphism.Homotopy

variable {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}
  {φ : (A : SSet) ⟶ (B : SSet)} {f g : RelativeMorphism A B φ}

/-- Realization carries a simplicial relative homotopy to a homotopy fixed on
the image of the realized subcomplex inclusion. -/
def toTop (H : f.Homotopy g) :
    (SSet.toTop.map f.map).hom.HomotopyRel (SSet.toTop.map g.map).hom
      (Set.range (SSet.toTop.map A.ι)) where
  toHomotopy := (SSet.Homotopy.mk' H.h H.h₀ H.h₁).toTop
  prop' t _ hx := by
    obtain ⟨z, rfl⟩ := hx
    -- The relative-homotopy field exposes the underlying function of the homotopy.
    change (SSet.Homotopy.mk' H.h H.h₀ H.h₁).toTop
      (t, SSet.toTop.map A.ι z) =
        SSet.toTop.map f.map (SSet.toTop.map A.ι z)
    have h : A.ι ▷ Δ[1] ≫ H.h = fst _ _ ≫ A.ι ≫ f.map := by rw [H.rel, f.comm]
    simpa only [SSet.Homotopy.toTop_apply, SSet.Homotopy.mk'_h, Functor.map_comp,
      ConcreteCategory.comp_apply, toTopCylinder_naturality, toTop_fst_toTopCylinder] using
      ConcreteCategory.congr_hom (congrArg (fun k ↦ SSet.toTop.map k) h)
        (toTopCylinder (A : SSet) (z, t))

/-- Evaluation of the realized relative homotopy uses the same cylinder
triangulation as the absolute realization of a simplicial homotopy. -/
@[simp]
lemma toTop_apply (H : f.Homotopy g) (t : unitInterval) (z : |X|) :
    H.toTop (t, z) = SSet.toTop.map H.h (toTopCylinder X (z, t)) :=
  SSet.Homotopy.toTop_apply (SSet.Homotopy.mk' H.h H.h₀ H.h₁) t z

end SSet.RelativeMorphism.Homotopy

namespace SSet.RelativeMorphism

variable {X : SSet.{u}} {T : TopCat.{u}}
  {A : X.Subcomplex} {B : (TopCat.toSSet.obj T).Subcomplex}
  {φ : (A : SSet) ⟶ (B : SSet)}

/-- The realization–singular adjunction restricts to maps with a prescribed
subcomplex map. On the topological side the restriction is along the actual
realized inclusion. -/
def toTopHomEquiv :
    RelativeMorphism A B φ ≃
      {F : |X| ⟶ T // SSet.toTop.map A.ι ≫ F =
        (sSetTopAdj.homEquiv _ _).symm (φ ≫ B.ι)} where
  toFun f := ⟨(sSetTopAdj.homEquiv _ _).symm f.map, by
    rw [← sSetTopAdj.homEquiv_naturality_left_symm, f.comm]⟩
  invFun F :=
    { map := (sSetTopAdj.homEquiv _ _) F.val
      comm := by
        apply (sSetTopAdj.homEquiv _ _).symm.injective
        rw [sSetTopAdj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, F.property] }
  left_inv f := by ext : 1; exact Equiv.apply_symm_apply _ _
  right_inv F := Subtype.ext (Equiv.symm_apply_apply _ _)

/-- The adjoint of a relative map is the adjoint of its underlying simplicial map. -/
@[simp]
lemma toTopHomEquiv_apply_val (f : RelativeMorphism A B φ) :
    (toTopHomEquiv (A := A) (B := B) (φ := φ) f).val = (sSetTopAdj.homEquiv _ _).symm f.map := (rfl)

/-- The inverse restricted adjunction takes the singular adjoint of the extension. -/
@[simp]
lemma toTopHomEquiv_symm_apply_map
    (F : {F : |X| ⟶ T // SSet.toTop.map A.ι ≫ F =
      (sSetTopAdj.homEquiv _ _).symm (φ ≫ B.ι)}) :
    ((toTopHomEquiv (A := A) (B := B) (φ := φ)).symm F).map =
      (sSetTopAdj.homEquiv _ _) F.val := (rfl)

/-- A continuous homotopy of adjoint maps fixed on the realization of the source subcomplex
determines a relative simplicial homotopy into the singular complex. Its underlying cylinder map
is that of `SSet.Homotopy.ofTop`. -/
def Homotopy.ofTop {f g : RelativeMorphism A B φ}
    (H : ((sSetTopAdj.homEquiv _ _).symm f.map).hom.HomotopyRel
      ((sSetTopAdj.homEquiv _ _).symm g.map).hom (Set.range (SSet.toTop.map A.ι))) :
    f.Homotopy g where
  h := (SSet.Homotopy.ofTop H.toHomotopy).h
  h₀ := (SSet.Homotopy.ofTop H.toHomotopy).h₀
  h₁ := (SSet.Homotopy.ofTop H.toHomotopy).h₁
  rel := by
    rw [← f.comm]
    ext ⟨⟨n⟩⟩ ⟨a, b⟩
    apply (T.toSSetObjEquiv _).injective
    ext w
    refine (SSet.Homotopy.ofTop_h_app_apply H.toHomotopy a.val b w).trans ?_
    have h := H.eq_fst
      (StdSimplex.homeomorphI (w.map (SSet.stdSimplex.objEquiv b)))
      (Set.mem_range_self (toTopObjMk a w))
    rw [toTop_map_toTopObjMk, apply_toTopObjMk, Equiv.apply_symm_apply] at h
    exact h

/-- The relative simplicial homotopy determined by a continuous relative homotopy has the same
cylinder map as the absolute one. -/
@[simp]
lemma Homotopy.ofTop_h {f g : RelativeMorphism A B φ}
    (H : ((sSetTopAdj.homEquiv _ _).symm f.map).hom.HomotopyRel
      ((sSetTopAdj.homEquiv _ _).symm g.map).hom (Set.range (SSet.toTop.map A.ι))) :
    (Homotopy.ofTop H).h = (SSet.Homotopy.ofTop H.toHomotopy).h := (rfl)

/-- Two relative maps into a singular complex are simplicially homotopic relative to the source
subcomplex if and only if their adjoints are continuously homotopic relative to the image of its
realization. -/
theorem nonempty_homotopy_iff_homotopicRel (f g : RelativeMorphism A B φ) :
    Nonempty (f.Homotopy g) ↔
      ((sSetTopAdj.homEquiv _ _).symm f.map).hom.HomotopicRel
        ((sSetTopAdj.homEquiv _ _).symm g.map).hom
        (Set.range (SSet.toTop.map A.ι)) := by
  refine ⟨fun ⟨H⟩ ↦ ?_, fun ⟨H⟩ ↦ ?_⟩
  · rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact ⟨H.toTop.compContinuousMap (sSetTopAdj.counit.app T).hom⟩
  · exact ⟨Homotopy.ofTop H⟩

/-- The realization–singular adjunction identifies relative simplicial homotopy
classes with relative continuous homotopy classes of extensions of the adjoint
boundary map. -/
def toTopHomotopyClassEquiv :
    HomotopyClass A B φ ≃
      Quot (fun F G : {F : |X| ⟶ T // SSet.toTop.map A.ι ≫ F =
          (sSetTopAdj.homEquiv _ _).symm (φ ≫ B.ι)} ↦
        F.val.hom.HomotopicRel G.val.hom (Set.range (SSet.toTop.map A.ι))) :=
  Quot.congr (toTopHomEquiv (A := A) (B := B) (φ := φ)) nonempty_homotopy_iff_homotopicRel

/-- On a representative the relative class comparison is the actual adjoint map. -/
@[simp]
lemma toTopHomotopyClassEquiv_homotopyClass (f : RelativeMorphism A B φ) :
    toTopHomotopyClassEquiv (A := A) (B := B) (φ := φ) f.homotopyClass =
      Quot.mk _ (toTopHomEquiv (A := A) (B := B) (φ := φ) f) := (rfl)

/-- On a continuous representative the inverse comparison takes its singular adjoint. -/
@[simp]
lemma toTopHomotopyClassEquiv_symm_mk
    (F : {F : |X| ⟶ T // SSet.toTop.map A.ι ≫ F =
      (sSetTopAdj.homEquiv _ _).symm (φ ≫ B.ι)}) :
    (toTopHomotopyClassEquiv (A := A) (B := B) (φ := φ)).symm (Quot.mk _ F) =
      ((toTopHomEquiv (A := A) (B := B) (φ := φ)).symm F).homotopyClass := (rfl)

end SSet.RelativeMorphism
