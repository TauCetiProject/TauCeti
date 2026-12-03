/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.Topology.Homotopy.TopCat.ToSSet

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
    rw [SSet.Homotopy.toTop_apply, SSet.Homotopy.mk'_h,
      ← toTopCylinder_naturality, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, H.rel]
    simp only [Functor.map_comp, ConcreteCategory.comp_apply, toTop_fst_toTopCylinder]
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using
      (ConcreteCategory.congr_hom (congrArg (fun k ↦ SSet.toTop.map k) f.comm) z).symm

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

/-- Relative simplicial homotopies into a singular complex are exactly continuous
homotopies of the adjoint maps fixed on the realization of the source subcomplex. -/
theorem nonempty_homotopy_iff_homotopicRel (f g : RelativeMorphism A B φ) :
    Nonempty (f.Homotopy g) ↔
      ((sSetTopAdj.homEquiv _ _).symm f.map).hom.HomotopicRel
        ((sSetTopAdj.homEquiv _ _).symm g.map).hom
        (Set.range (SSet.toTop.map A.ι)) := by
  refine ⟨fun ⟨H⟩ ↦ ?_, fun ⟨H⟩ ↦ ?_⟩
  · rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact ⟨H.toTop.compContinuousMap (sSetTopAdj.counit.app T).hom⟩
  · let Hs := TopCat.Homotopy.toSSet
      (f := (sSetTopAdj.homEquiv _ _).symm f.map)
      (g := (sSetTopAdj.homEquiv _ _).symm g.map) H.toHomotopy
    let H' := Hs.precomp (sSetTopAdj.unit.app X)
    have e (χ : X ⟶ TopCat.toSSet.obj T) :
        sSetTopAdj.unit.app X ≫ TopCat.toSSet.map ((sSetTopAdj.homEquiv X T).symm χ) = χ :=
      (sSetTopAdj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    refine ⟨{ h := H'.h
              h₀ := H'.h₀.trans (e _)
              h₁ := H'.h₁.trans (e _)
              rel := ?_ }⟩
    rw [← f.comm]
    ext ⟨⟨n⟩⟩ ⟨a, b⟩
    apply (T.toSSetObjEquiv _).injective
    ext w
    dsimp only [H']
    rw [SSet.Homotopy.precomp_h]
    -- Evaluate the unit-precomposed singular cylinder; its source simplex is `a.val`.
    change T.toSSetObjEquiv _ (Hs.h.app _
      ((sSetTopAdj.unit.app X).app _ a.val, b)) w =
        T.toSSetObjEquiv _ (f.map.app _ a.val) w
    rw [TopCat.Homotopy.toSSet_h_app_apply, ← toTopObjMk_def]
    have h := H.eq_fst
      (StdSimplex.homeomorphI (w.map (SSet.stdSimplex.objEquiv b)))
      (Set.mem_range_self (toTopObjMk a w))
    rw [toTop_map_toTopObjMk, apply_toTopObjMk, Equiv.apply_symm_apply] at h
    exact h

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
