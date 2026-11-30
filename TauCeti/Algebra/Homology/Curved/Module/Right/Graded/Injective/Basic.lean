/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import TauCeti.Algebra.Category.GradedModuleCat.Injective
public import TauCeti.Algebra.Homology.Curved.Module.Right.Cone.Exact
public import TauCeti.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
public import TauCeti.Algebra.Homology.Curved.Module.Right.SecondKind

/-!
# Graded-injective curved modules and coacyclic objects

A curved module is **graded-injective** if its underlying graded right module is injective.
Graded-injective curved modules are closed under shifts and mapping cones, so they form a
triangulated subcategory `gradedInjective R h` of the curved homotopy category
(`instIsTriangulatedGradedInjective`).

Every map from a coacyclic curved module into a graded-injective curved module is zero in
the homotopy category (`coacyclic_le_leftOrthogonal_gradedInjective`), so graded-injective
modules are right orthogonal to the coacyclic ones (`gradedInjective_le_rightOrthogonal_coacyclic`)
and localization to the coderived category is fully faithful on maps into graded-injective
modules (`CoderivedCategory.map_bijective_of_gradedInjective`). No finiteness hypothesis on
injective dimensions is needed for this orthogonality statement; such hypotheses enter the
existence of injective replacements in `Graded.Injective.Model` and `Graded.Injective.Countable`.

For a short exact sequence `K → L → M`, a map from its totalization to a graded-injective
module is contracted by extending its `K` component to `L` and descending the remaining
correction to `M`. The Hom differential squares to zero because the curvatures agree.
Closure under triangles and coproducts then gives the result for all coacyclic objects.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.gradedInjective`: the curved right modules whose underlying
  graded right module is injective.

## Main results

* `TauCeti.CurvedDGRightModuleCat.injective_toGradedModuleCat_shift` and
  `TauCeti.CurvedDGRightModuleCat.injective_toGradedModuleCat_cone`: graded injectivity is
  preserved by shifts and mapping cones.
* `TauCeti.CurvedDGRightModuleCat.instIsTriangulatedGradedInjective`: `gradedInjective R h` is a
  triangulated subcategory of the curved homotopy category (via `ContainsZero`,
  `IsStableUnderShift ℤ`, and `IsTriangulatedClosed₃`).
* `TauCeti.CurvedDGRightModuleCat.totalizations_le_leftOrthogonal_gradedInjective` and
  `TauCeti.CurvedDGRightModuleCat.coacyclic_le_leftOrthogonal_gradedInjective`: totalizations and
  coacyclic objects are left orthogonal to graded-injective modules.
* `TauCeti.CurvedDGRightModuleCat.gradedInjective_le_rightOrthogonal_coacyclic`: graded-injective
  modules are right orthogonal to coacyclic objects.
* `TauCeti.CurvedDGRightModuleCat.isZero_of_coacyclic_of_gradedInjective`: any coacyclic
  graded-injective curved right module is zero in the homotopy category.
* `TauCeti.CurvedDGRightModuleCat.CoderivedCategory.map_bijective_of_gradedInjective`:
  localization to the coderived category is bijective on morphisms into graded-injective modules.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.5.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.6 and Theorem 7.9(a).
* The Tau Ceti contributors, `TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Projective.Basic`,
  for the dual grading-shift, triangulated-closure, and orthogonal-localization pattern. The
  totalization contraction here is constructed directly.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- These categorical wrappers retain the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

variable (R h) in
/-- Curved modules whose underlying graded right module is injective, viewed as objects of
  the curved homotopy category. -/
def gradedInjective :
    ObjectProperty (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :=
  fun X ↦ Injective (toGradedModuleCat X.underlying)

/-- Graded injectivity means injectivity after forgetting the differential. -/
@[simp] theorem gradedInjective_iff
    (X : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :
    gradedInjective R h X ↔ Injective (toGradedModuleCat X.underlying) := Iff.rfl

/-- A shift of a graded-injective curved right module is graded-injective. -/
instance injective_toGradedModuleCat_shift (M : CurvedDGRightModuleCat.{u, u, u} h) (n : ℤ)
    [Injective (toGradedModuleCat M)] :
    Injective (toGradedModuleCat (M.shift n)) := by
  have h0 : Injective ((forgetDifferential (h := h) ⋙ GradedModuleCat.shiftFunctor (-n)).obj
      (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)) :=
    GradedModuleCat.injective_shiftObj (toGradedModuleCat M) (-n)
  have hShift : Injective ((closedShiftFunctor (h := h) n ⋙ forgetDifferential).obj
      (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)) :=
    Injective.of_iso
      ((closedShiftFunctorCompForgetDifferentialIso (h := h) n).app
        (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)).symm h0
  rw [Functor.comp_obj, closedShiftFunctor_obj_of] at hShift
  exact hShift

/-- The mapping cone of a closed morphism between graded-injective curved right modules is
graded-injective. -/
instance injective_toGradedModuleCat_cone {M N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)
    [Injective (toGradedModuleCat M)] [Injective (toGradedModuleCat N)] :
    Injective (toGradedModuleCat (cone f)) := by
  have hiso : toGradedModuleCat N ⊞ toGradedModuleCat (M.shift 1) ≅
      toGradedModuleCat (cone f) :=
    biprod.mapIso (eqToIso (by simp [coneShortComplex_X₁]))
        (eqToIso (by simp [coneShortComplex_X₃])) ≪≫
      (coneGradedSplitting f).isoBinaryBiproduct.symm ≪≫
      eqToIso (by simp [coneShortComplex_X₂])
  exact Injective.of_iso hiso inferInstance

/-- The zero curved module is graded-injective. -/
instance : (gradedInjective R h).ContainsZero where
  exists_zero :=
    ⟨(dgClosedToHomotopy R).obj
        (0 : ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
          (CurvedDGRightModuleCat.{u, u, u} h)),
      (dgClosedToHomotopy R).map_isZero (isZero_zero _),
      (gradedInjective_iff _).2
        ((forgetDifferential (h := h)).map_isZero (isZero_zero _)).injective⟩

/-- Cohomological shifts preserve graded injectivity. -/
instance : (gradedInjective R h).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX ↦ (gradedInjective_iff _).2 <|
    have : Injective (toGradedModuleCat X.underlying) := (gradedInjective_iff X).1 hX
    injective_toGradedModuleCat_shift X.underlying n⟩

/-- Mapping cones of morphisms between graded-injective curved modules are graded-injective up
to homotopy equivalence. -/
instance : (gradedInjective R h).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨f, hf⟩ := (dgClosedToHomotopy R).map_surjective
      (X := ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) T.obj₁.underlying)
      (Y := ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) T.obj₂.underlying)
      (eqToHom (DGHomotopyCategory.of_underlying R T.obj₁) ≫ T.mor₁ ≫
        eqToHom (DGHomotopyCategory.of_underlying R T.obj₂).symm)
    have : Injective (toGradedModuleCat T.obj₁.underlying) := (gradedInjective_iff _).1 h₁
    have : Injective (toGradedModuleCat T.obj₂.underlying) := (gradedInjective_iff _).1 h₂
    have hcone : gradedInjective R h (DGHomotopyCategory.of R (cone f)) :=
      (gradedInjective_iff _).2 (injective_toGradedModuleCat_cone f)
    obtain ⟨e, _⟩ := exists_iso_of_arrow_iso (coneTriangle f) T
      (coneTriangle_distinguished f) hT
      (Arrow.isoMk (eqToIso (DGHomotopyCategory.of_underlying R T.obj₁))
        (eqToIso (DGHomotopyCategory.of_underlying R T.obj₂))
        (by dsimp; rw [hf]; simp))
    exact ⟨DGHomotopyCategory.of R (cone f), hcone, ⟨(Triangle.π₃.mapIso e).symm⟩⟩

/-- The graded-injective curved right modules form a triangulated subcategory of the curved
homotopy category. -/
instance instIsTriangulatedGradedInjective : (gradedInjective R h).IsTriangulated where
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

section Totalization

variable {K L M I : CurvedDGRightModuleCat.{u, u, u} h}
  (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) K ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) L)
  (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) L ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)
  (hfg : f ≫ g = 0)

/-- The three homogeneous components of a closed map out of a totalization. -/
private theorem totalization_map_components
    (φ : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone (coneDesc f g hfg)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) I) :
    ∃ a : dgRightModuleCochains (R := R) (A := A) (ℳ := K.grading) (ℳN := I.grading) (-2),
      ∃ b : dgRightModuleCochains (R := R) (A := A) (ℳ := L.grading) (ℳN := I.grading) (-1),
      ∃ c : M →ₗ[Aᵐᵒᵖ] I,
        (∀ x y z, closedHom φ ((x, y), z) = a.val x + b.val y + c z) ∧
        (∀ x, I.differential (a.val x) = a.val (K.differential x) - b.val (closedHom f x)) ∧
        (∀ y, I.differential (b.val y) = -b.val (L.differential y) + c (closedHom g y)) := by
  let F := closedHom φ
  let a : K →ₗ[Aᵐᵒᵖ] I := F.comp
    ((LinearMap.inl Aᵐᵒᵖ (cone f) M).comp (LinearMap.inl Aᵐᵒᵖ K L))
  let b : L →ₗ[Aᵐᵒᵖ] I := F.comp
    ((LinearMap.inl Aᵐᵒᵖ (cone f) M).comp (LinearMap.inr Aᵐᵒᵖ K L))
  let c : M →ₗ[Aᵐᵒᵖ] I := F.comp (LinearMap.inr Aᵐᵒᵖ (cone f) M)
  have ha_apply (x : K) : a x = F ((x, 0), 0) := rfl
  have hb_apply (y : L) : b y = F ((0, y), 0) := rfl
  have hc_apply (z : M) : c z = F ((0, 0), z) := rfl
  have hsplit (x : K) (y : L) (z : M) : F ((x, y), z) = a x + b y + c z := by
    rw [ha_apply, hb_apply, hc_apply]
    have hx : (((x, y), z) : (K × L) × M) =
        ((x, 0), 0) + ((0, y), 0) + ((0, 0), z) := by simp
    exact (congrArg F hx).trans ((F.map_add _ _).trans
      (congrArg (· + F ((0, 0), z)) (F.map_add _ _)))
  have ha : a ∈ dgRightModuleCochains (R := R) (A := A)
      (ℳ := K.grading) (ℳN := I.grading) (-2) := by
    rw [dgRightModuleCochains.mem_iff, LinearMap.isHomogeneous_def]
    intro p x hx
    have hdeg : p + -2 + 1 + 1 = p := by omega
    exact closedHom_mem φ (p := p + -2) (x := ((x, 0), 0)) (by
      rw [cone_grading, cone_grading, hdeg]
      exact ⟨⟨hx, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩)
  have hb : b ∈ dgRightModuleCochains (R := R) (A := A)
      (ℳ := L.grading) (ℳN := I.grading) (-1) := by
    rw [dgRightModuleCochains.mem_iff, LinearMap.isHomogeneous_def]
    intro p x hx
    have hdeg : p + -1 + 1 = p := by omega
    exact closedHom_mem φ (p := p + -1) (x := ((0, x), 0)) (by
      rw [cone_grading, cone_grading, hdeg]
      exact ⟨⟨Submodule.zero_mem _, hx⟩, Submodule.zero_mem _⟩)
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hsplit, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hd := differential_closedHom φ ((x, 0), 0)
    rw [cone_coneDesc_differential_apply] at hd
    rw [ha_apply]
    exact hd.trans (by
      simp only [map_zero, sub_zero, add_zero]
      rw [hsplit, map_neg, map_zero, add_zero]
      exact (sub_eq_add_neg _ _).symm)
  · have hd := differential_closedHom φ ((0, y), 0)
    rw [cone_coneDesc_differential_apply] at hd
    rw [hb_apply]
    exact hd.trans (by
      simp only [map_zero, neg_zero, zero_sub, add_zero]
      rw [hsplit, map_zero, zero_add, map_neg])

variable (hS : (ShortComplex.mk f g hfg).ShortExact)
include hS

/-- A cochain killing the first map of a short exact sequence descends through its second
map, with its degree unchanged. -/
private theorem descend_cochain {p : ℤ}
    (b : dgRightModuleCochains (R := R) (A := A) (ℳ := L.grading) (ℳN := I.grading) p)
    (hb : ∀ x, b.val (closedHom f x) = 0) :
    ∃ c : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := I.grading) p,
      ∀ x, c.val (closedHom g x) = b.val x := by
  let T := (ShortComplex.mk f g hfg).map (forgetDifferential (h := h))
  have hT : T.ShortExact := hS.map_of_exact _
  have := hT.epi_g
  let b' : toGradedModuleCat L ⟶ (toGradedModuleCat I).shiftObj (-p) :=
    GradedModuleCat.ofHom b.val
      ((mem_dgRightModuleCochains_iff_isHomogeneous_shiftObj b.val).1 b.property)
  have hz : T.f ≫ b' = 0 := GradedModuleCat.hom_ext (LinearMap.ext hb)
  let c := hT.exact.desc b' hz
  refine ⟨⟨c.hom, ?_⟩, fun x ↦ congrArg (fun a : T.X₂ ⟶ _ ↦ a.hom x)
    (hT.exact.g_desc b' hz)⟩
  exact (mem_dgRightModuleCochains_iff_isHomogeneous_shiftObj c.hom).2 c.isHomogeneous

variable [Injective (toGradedModuleCat I)]

/-- A homogeneous cochain into a graded-injective module extends across a monomorphism. -/
private theorem extend_cochain {p : ℤ}
    (a : dgRightModuleCochains (R := R) (A := A) (ℳ := K.grading) (ℳN := I.grading) p) :
    ∃ b : dgRightModuleCochains (R := R) (A := A) (ℳ := L.grading) (ℳN := I.grading) p,
      ∀ x, b.val (closedHom f x) = a.val x := by
  have : Mono ((forgetDifferential (h := h)).map f) :=
    (hS.map_of_exact (forgetDifferential (h := h))).mono_f
  obtain ⟨b, hb, hba⟩ := GradedModuleCat.exists_isHomogeneous_comp_eq_of_mono
    (toGradedModuleCat I) ((forgetDifferential (h := h)).map f) (p := p) a.val
    ((isHomogeneous_toGradedModuleCat_iff a.val).2 a.property)
  refine ⟨⟨b, ?_⟩, fun x ↦ congrArg (fun l ↦ l x) hba⟩
  exact (isHomogeneous_toGradedModuleCat_iff b).1 hb

/-- Maps from a short-exact totalization to a graded-injective module are null-homotopic. -/
private theorem totalization_map_eq_zero
    (φ : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone (coneDesc f g hfg)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) I) :
    (dgClosedToHomotopy R).map φ = 0 := by
  obtain ⟨a, b, c, hsplit, hda, hdb⟩ := totalization_map_components f g hfg φ
  -- Extend the degree -2 component and correct the degree -1 component by its boundary.
  obtain ⟨e, he⟩ := extend_cochain f g hfg hS a
  let δe : dgRightModuleCochains (R := R) (A := A) (ℳ := L.grading) (ℳN := I.grading) (-1) :=
    dgRightModuleCochains.curvedDifferential
      (hM := L.isCurvedDGRightModule) (hN := I.isCurvedDGRightModule) (-2) e
  have hδe (x : L) : δe.val x = I.differential (e.val x) - e.val (L.differential x) := by
    have hpow : (-2 : ℤ).negOnePow = 1 := Int.negOnePow_even (-2) ⟨-1, rfl⟩
    simpa only [hpow, one_smul] using
      (dgRightModuleCochains.curvedDifferential_apply
        (hM := L.isCurvedDGRightModule) (hN := I.isCurvedDGRightModule) (-2) e x)
  obtain ⟨v, hv⟩ := descend_cochain f g hfg hS (b + δe) (fun x ↦ by
    simp only [Submodule.coe_add, LinearMap.add_apply, hδe]
    rw [he, differential_closedHom f, he, hda]
    abel)
  have hv' (x : L) : v.val (closedHom g x) =
      b.val x + I.differential (e.val x) - e.val (L.differential x) := by
    simpa only [Submodule.coe_add, LinearMap.add_apply, hδe, add_sub_assoc] using hv x
  -- The last component equation follows after precomposition with the surjection `g`.
  have hdv (x : M) : I.differential (v.val x) + v.val (M.differential x) = c x := by
    have hg : Function.Surjective (closedHom g) :=
      (GradedModuleCat.epi_iff_surjective _).1
        (hS.map_of_exact (forgetDifferential (h := h))).epi_g
    obtain ⟨y, rfl⟩ := hg x
    rw [differential_closedHom g, hv', hv']
    simp only [map_sub, map_add, I.isCurvedDGRightModule.sq_eq,
      L.isCurvedDGRightModule.sq_eq, LinearMap.map_smul, hdb]
    abel
  -- On `(K[2] × L[1]) × M` the contracting homotopy is `(x,y,z) ↦ -e(y) + v(z)`.
  let H : cone (coneDesc f g hfg) →ₗ[Aᵐᵒᵖ] I :=
    -(e.val.comp ((LinearMap.snd Aᵐᵒᵖ K L).comp (LinearMap.fst Aᵐᵒᵖ (cone f) M))) +
      v.val.comp (LinearMap.snd Aᵐᵒᵖ (cone f) M)
  have hH (x : cone (coneDesc f g hfg)) : H x = -e.val x.1.2 + v.val x.2 := rfl
  have hH_mem : H ∈ dgRightModuleCochains (R := R) (A := A)
      (ℳ := (cone (coneDesc f g hfg)).grading) (ℳN := I.grading) (-1) := by
    rw [dgRightModuleCochains.mem_iff, LinearMap.isHomogeneous_def]
    intro p x hx
    simp only [cone_grading] at hx
    rcases hx with ⟨⟨_, hy⟩, hz⟩
    rw [LinearMap.restrictScalars_apply, hH]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (by
      simpa only [add_assoc, Int.reduceAdd] using dgRightModuleCochains.map_mem e hy))
      (dgRightModuleCochains.map_mem v hz)
  rw [← (dgClosedToHomotopy R).map_zero, quotient_map_eq_iff_exists_homotopy]
  refine ⟨⟨H, hH_mem⟩, fun x ↦ ?_⟩
  rcases x with ⟨⟨x, y⟩, z⟩
  rw [closedHom_zero, LinearMap.zero_apply, sub_zero, hH, cone_coneDesc_differential_apply, hH,
    hsplit]
  simp only [map_neg, map_add, map_sub, neg_sub, he, hv']
  rw [← hdv z]
  abel

end Totalization

variable (R h) in
/-- Every map from the totalization of a short exact sequence into a graded-injective curved
module vanishes in the homotopy category. -/
theorem totalizations_le_leftOrthogonal_gradedInjective :
    totalizations R h ≤ (gradedInjective R h).leftOrthogonal := by
  refine (totalizations_le_iff _).2 fun S hS ↦ ?_
  rw [totalization_eq]
  intro I f hI
  have := (gradedInjective_iff I).1 hI
  obtain ⟨φ, hφ⟩ := (dgClosedToHomotopy R).map_surjective f
  exact hφ.symm.trans (totalization_map_eq_zero (I := I.underlying) S.f S.g S.zero hS φ)

variable (R h) in
/-- Coacyclic curved modules have no nonzero maps to graded-injective curved modules in the
homotopy category. -/
theorem coacyclic_le_leftOrthogonal_gradedInjective :
    coacyclic R h ≤ (gradedInjective R h).leftOrthogonal :=
  coacyclic_le_iff.2 (totalizations_le_leftOrthogonal_gradedInjective R h)

variable (R h) in
/-- Graded-injective curved modules are right orthogonal to the coacyclic ones. -/
theorem gradedInjective_le_rightOrthogonal_coacyclic :
    gradedInjective R h ≤ (coacyclic R h).rightOrthogonal :=
  (ObjectProperty.le_leftOrthogonal_iff_le_rightOrthogonal _ _).1
    (coacyclic_le_leftOrthogonal_gradedInjective R h)

/-- Every coacyclic graded-injective object of the curved homotopy category is zero. -/
theorem isZero_of_coacyclic_of_gradedInjective
    {X : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)}
    (hX : coacyclic R h X) (hI : gradedInjective R h X) :
    IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr
    (coacyclic_le_leftOrthogonal_gradedInjective R h X hX (𝟙 X) hI)

/-- Localization to the coderived category is bijective on morphisms into a graded-injective
curved module. -/
theorem CoderivedCategory.map_bijective_of_gradedInjective
    (X : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h))
    {I : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)} (hI : gradedInjective R h I) :
    Function.Bijective ((CoderivedCategory.Q R h).map : (X ⟶ I) → _) :=
  ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated
    (gradedInjective_le_rightOrthogonal_coacyclic R h I hI) _ X

end TauCeti.CurvedDGRightModuleCat
