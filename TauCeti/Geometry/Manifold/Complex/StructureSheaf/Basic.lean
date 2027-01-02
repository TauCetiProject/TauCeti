/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Supplies ring limits for `Presheaf.isSheaf_iff_isSheaf_forget` below.
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Geometry.Manifold.Complex
-- Supplies module limits for `Presheaf.isSheaf_iff_isSheaf_forget` below.
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Geometry.Manifold.Sheaf.ContMDiff
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
-- Supplies `exists_germ_eq` for stalks of ring-valued presheaves.
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# The holomorphic structure sheaf

The holomorphic structure sheaf of a complex manifold assigns to an open set `U` the ring
of complex analytic maps `U → ℂ`. Its sections are Mathlib's `ContMDiffMap` at regularity
`ω` (`holomorphicStructureSheaf.sectionsRingEquiv`), so their pointwise ring and complex vector
space structures are reused directly.
On a complex curve, these sections are precisely the manifold-differentiable functions.

On a compact connected complex manifold, the constant-section map is an algebra
isomorphism `ℂ ≃ₐ[ℂ] H⁰(X, 𝒪)`. The inverse is evaluation at any point, independently of
which point is chosen. In particular, the space of global sections has dimension one, its only
character is point evaluation (`instUniqueGlobalSectionsAlgHom`), and point evaluation is not
injective when the manifold has at least two points (`not_injective_evalTopAlgHom`).

In general, `globalSectionsContMDiffMapEquiv` identifies global sections with the bundled analytic
functions `C^ω⟮I, X; ℂ⟯`, and on a discrete space `globalSectionsEquivPi` identifies them with all
functions `X → ℂ`.

The function coercions and algebra instance use the bundled analytic-map representation.
Pointwise computation is provided by section evaluation lemmas, and restriction along inclusions of
open sets is bundled as the `ℂ`-algebra homomorphism `restrictAlgHom`.
The module sheaf uses the original bundled analytic maps on manifolds in arbitrary universes.
For a manifold in universe zero, forgetting its module structure gives the same underlying
presheaf of functions as the holomorphic ring sheaf.
Evaluation of germs gives a surjective ring homomorphism from each stalk to `ℂ`.
Point evaluation on sections and global sections is bundled as `sectionEvalAlgHom` and
`evalTopAlgHom`, compatible with stalk evaluation via `eval_comp_germ`. On normed spaces,
`ofAnalyticOnNhd` constructs sections from ambient analytic functions. Extension by zero
(`extend`) agrees with a section on its domain and remains analytic there (`analyticOnNhd_extend`).
Holomorphic maps induce morphisms to the pushed-forward structure sheaf by precomposition,
and pull back holomorphic germs (`stalkPrecomp`), functorially and preserving their values;
`precompTop` is the precomposition on global holomorphic functions. Both ring homomorphisms are
bundled as `ℂ`-algebra homomorphisms, `precompAlgHom` and `precompTopAlgHom`.
The same precomposition is a morphism of presheaves of complex vector spaces
(`holomorphicStructureSheafModules.homOfContMDiff`), an isomorphism when the map has a holomorphic
inverse (`holomorphicStructureSheafModules.isIso_homOfContMDiff`); this is how the Čech cohomology
of the structure sheaf is compared along biholomorphisms.

The ring-sheaf construction follows `smoothSheafCommRing` in
`Mathlib/Geometry/Manifold/Sheaf/Smooth.lean` by Heather Macbeth and Adam Topaz, using
`StructureGroupoid.LocalInvariantProp.sheaf` at analytic rather than smooth regularity.
The module sheaf uses `TauCeti.contMDiffLocalPredicate` with independent source and target
universes, on the same original bundled analytic maps.
The stalk evaluation and precomposition constructions follow `smoothSheafCommRing.evalHom`
and `ContMDiff.smoothSheafCommRingHom` in the same file.
The global-sections computation uses Mathlib's
`MDifferentiable.exists_eq_const_of_compactSpace` (the maximum principle).
For the classical structure sheaf and its global sections, see Otto Forster,
*Lectures on Riemann Surfaces*, §§1, 6.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

section RingSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- The holomorphic structure sheaf of a complex manifold, as a sheaf of commutative rings.
Its sections on `U` are the complex analytic maps `U → ℂ`. -/
def holomorphicStructureSheaf : TopCat.Sheaf CommRingCat (TopCat.of X) where
  obj :=
    { obj := fun U ↦ CommRingCat.of C^ω⟮I, (unop U : Opens X); ℂ⟯
      map := fun h ↦ CommRingCat.ofHom <|
        ContMDiffMap.restrictRingHom I 𝓘(ℂ) ℂ (leOfHom h.unop)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)]
    exact ((contDiffWithinAt_localInvariantProp (I := I) (I' := 𝓘(ℂ)) ω).sheaf X ℂ).property

namespace holomorphicStructureSheaf

/-- Sections of the structure sheaf are bundled complex analytic functions. -/
theorem obj_eq (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheaf I X).obj.obj U =
      CommRingCat.of C^ω⟮I, (unop U : Opens X); ℂ⟯ := (rfl)

-- Keep a named function so simp indexes section evaluation uniformly.
/-- The function underlying a section of the structure sheaf. -/
def toFun (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheaf I X).obj.obj U → ↥(unop U) → ℂ :=
  (DFunLike.coe : C^ω⟮I, (unop U : Opens X); ℂ⟯ → ↥(unop U) → ℂ)

instance (U : (Opens (TopCat.of X))ᵒᵖ) :
    CoeFun ((holomorphicStructureSheaf I X).obj.obj U) (fun _ ↦ ↥(unop U) → ℂ) where
  coe := toFun I X U

instance (U : (Opens (TopCat.of X))ᵒᵖ) :
    Algebra ℂ ((holomorphicStructureSheaf I X).obj.obj U) :=
  inferInstanceAs (Algebra ℂ C^ω⟮I, (unop U : Opens X); ℂ⟯)

variable {I X}

@[simp]
theorem zero_apply {U : (Opens (TopCat.of X))ᵒᵖ} (x : ↥(unop U)) :
    (0 : (holomorphicStructureSheaf I X).obj.obj U) x = 0 := (rfl)

@[simp]
theorem one_apply {U : (Opens (TopCat.of X))ᵒᵖ} (x : ↥(unop U)) :
    (1 : (holomorphicStructureSheaf I X).obj.obj U) x = 1 := (rfl)

@[simp]
theorem add_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f g : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    (f + g) x = f x + g x := (rfl)

/-- A finite sum of holomorphic sections evaluates pointwise. -/
@[simp]
theorem sum_apply {ι : Type*} {U : (Opens (TopCat.of X))ᵒᵖ} (t : Finset ι)
    (f : ι → (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x :=
  map_sum (ContMDiffMap.evalRingHom x) f t

@[simp]
theorem mul_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f g : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    (f * g) x = f x * g x := (rfl)

@[simp]
theorem pow_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheaf I X).obj.obj U) (n : ℕ) (x : ↥(unop U)) :
    (f ^ n) x = f x ^ n := (map_pow (ContMDiffMap.evalRingHom x) f n)

@[simp]
theorem neg_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    (-f) x = -f x := (rfl)

@[simp]
theorem sub_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f g : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    (f - g) x = f x - g x := (rfl)

@[simp]
theorem smul_apply {U : (Opens (TopCat.of X))ᵒᵖ} (c : ℂ)
    (f : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    (c • f) x = c • f x := (rfl)

/-- Sections of the structure sheaf are equal if they agree at every point. -/
@[ext]
theorem ext {U : (Opens (TopCat.of X))ᵒᵖ}
    {f g : (holomorphicStructureSheaf I X).obj.obj U} (h : ∀ x, f x = g x) : f = g :=
  ContMDiffMap.ext h

/-- A section of the structure sheaf is complex analytic on its domain. -/
theorem contMDiff {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheaf I X).obj.obj U) : ContMDiff I 𝓘(ℂ) ω f := f.property

@[simp]
theorem map_apply {U V : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ V)
    (f : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop V)) :
    (holomorphicStructureSheaf I X).obj.map h f x =
      f (Opens.inclusion (leOfHom h.unop) x) := (rfl)

@[simp]
theorem algebraMap_apply (U : (Opens (TopCat.of X))ᵒᵖ) (c : ℂ) (x : ↥(unop U)) :
    algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj U) c x = c := (rfl)

variable (I) in
/-- Restriction of holomorphic sections along an inclusion `V ≤ U` of open subsets, bundled as a
`ℂ`-algebra homomorphism. -/
def restrictAlgHom {U V : Opens X} (h : V ≤ U) :
    (holomorphicStructureSheaf I X).obj.obj (op U) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op V) where
  toRingHom := ((holomorphicStructureSheaf I X).obj.map (op (homOfLE h))).hom
  commutes' c := ext fun x ↦
    (map_apply (op (homOfLE h)) (algebraMap ℂ _ c) x).trans
      ((algebraMap_apply (op U) c _).trans (algebraMap_apply (op V) c x).symm)

/-- Restricting a holomorphic section evaluates it on the smaller open set. -/
@[simp]
theorem restrictAlgHom_apply {U V : Opens X} (h : V ≤ U)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : V) :
    (no_index (restrictAlgHom I h s)) x = s (Opens.inclusion h x) :=
  map_apply (op (homOfLE h)) s x

variable (I) in
/-- Forgetting the `ℂ`-algebra structure on `restrictAlgHom` recovers the underlying sheaf
restriction ring homomorphism. -/
@[simp]
theorem coe_restrictAlgHom_ringHom {U V : Opens X} (h : V ≤ U) :
    RingHomClass.toRingHom
      (F := no_index ((holomorphicStructureSheaf I X).obj.obj (op U) →ₐ[ℂ]
        (holomorphicStructureSheaf I X).obj.obj (op V)))
      (α := no_index ((holomorphicStructureSheaf I X).obj.obj (op U)))
      (β := no_index ((holomorphicStructureSheaf I X).obj.obj (op V)))
      (restrictAlgHom I h) =
      ((holomorphicStructureSheaf I X).obj.map (op (homOfLE h))).hom := (rfl)

/-- Taking the stalk germ at `x ∈ V` after `restrictAlgHom` recovers the germ of the original
section on `U`. -/
@[simp]
theorem germ_restrictAlgHom {U V : Opens X} (h : V ≤ U) (x : X) (hx : x ∈ V)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (ConcreteCategory.hom (C := CommRingCat) (X := no_index _) (Y := no_index _)
        ((holomorphicStructureSheaf I X).presheaf.germ V x hx))
      (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
        (restrictAlgHom I h) s) =
      (holomorphicStructureSheaf I X).presheaf.germ U x (h hx) s := by
  rw [← RingHom.coe_coe (restrictAlgHom I h), coe_restrictAlgHom_ringHom]
  exact (holomorphicStructureSheaf I X).presheaf.germ_res_apply (homOfLE h) x hx s

variable (I) in
/-- Restricting holomorphic sections along `U ≤ U` is the identity `ℂ`-algebra homomorphism. -/
@[simp]
theorem restrictAlgHom_id (U : Opens X) :
    restrictAlgHom I (le_refl U) = AlgHom.id ℂ _ := by
  ext s x
  exact restrictAlgHom_apply (le_refl U) s x

variable (I) in
/-- Restricting holomorphic sections along a composite inclusion `W ≤ V ≤ U` is the composition of
the `ℂ`-algebra restrictions. -/
@[simp]
theorem restrictAlgHom_comp {U V W : Opens X} (h₂ : W ≤ V) (h₁ : V ≤ U) :
    AlgHom.comp (R := ℂ) (A := no_index _) (B := no_index _) (C := no_index _)
      (restrictAlgHom I h₂) (restrictAlgHom I h₁) = restrictAlgHom I (h₂.trans h₁) := by
  ext s x
  exact (restrictAlgHom_apply h₂ (restrictAlgHom I h₁ s) x).trans
    ((restrictAlgHom_apply h₁ s (Opens.inclusion h₂ x)).trans
      (congrArg s (Set.inclusion_inclusion h₂ h₁ x)))

open Filter Set Topology in
variable (I) in
/-- On a `C^ω` manifold modelled without boundary, restricting holomorphic sections from a
preconnected open set `U` to a nonempty open subset `V ≤ U` is injective by the analytic identity
theorem. -/
theorem restrictAlgHom_injective_of_isPreconnected [I.Boundaryless] [IsManifold I ω X]
    {U V : Opens X} (h : V ≤ U) (hU : IsPreconnected (U : Set X)) (hV : (V : Set X).Nonempty) :
    Function.Injective (restrictAlgHom I h) := by
  obtain ⟨x₀, hx₀⟩ := hV
  intro s₁ s₂ hs
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hev : toFun I X (op U) s₁ =ᶠ[𝓝 (⟨x₀, h hx₀⟩ : U)] toFun I X (op U) s₂ := by
    filter_upwards [(V.isOpen.preimage continuous_subtypeVal).mem_nhds hx₀] with y hy
    have hyV := congrArg (fun t : (holomorphicStructureSheaf I X).obj.obj (op V) ↦
      t ⟨y.val, hy⟩) hs
    rw [restrictAlgHom_apply, restrictAlgHom_apply] at hyV
    exact hyV
  exact ext fun x ↦ congrFun ((contMDiff s₁).eq_of_eventuallyEq (contMDiff s₂) hev) x

/-- A section of the structure sheaf is holomorphic on its domain. -/
theorem mdifferentiable {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheaf I X).obj.obj U) : MDifferentiable I 𝓘(ℂ) f :=
  (contMDiff f).mdifferentiable (by simp)

/-- Complex analytic functions give sections of the structure sheaf for any complex model. -/
def ofContMDiff {U : Opens X} (f : U → ℂ)
    (hf : ContMDiff I 𝓘(ℂ) ω f) :
    (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X) U) :=
  (⟨f, hf⟩ : C^ω⟮I, U; ℂ⟯)

@[simp]
theorem ofContMDiff_apply {U : Opens X} (f : U → ℂ)
    (hf : ContMDiff I 𝓘(ℂ) ω f) (x : U) :
    ofContMDiff f hf x = f x := (rfl)

variable (I X) in
/-- The ring of sections of the structure sheaf over `U` is the ring of bundled complex analytic
functions on `U`. -/
def sectionsRingEquiv (U : Opens X) :
    (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X) U) ≃+* C^ω⟮I, U; ℂ⟯ :=
  RingEquiv.refl C^ω⟮I, U; ℂ⟯

@[simp]
theorem sectionsRingEquiv_apply_apply {U : Opens X}
    (f : (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X) U)) (x : U) :
    sectionsRingEquiv I X U f x = toFun I X (op U) f x := (rfl)

@[simp]
theorem sectionsRingEquiv_symm_apply_apply {U : Opens X} (f : C^ω⟮I, U; ℂ⟯) (x : U) :
    toFun I X (op U) ((sectionsRingEquiv I X U).symm f) x = f x := (rfl)

/-- Holomorphic functions on a complex curve give sections of its structure sheaf. -/
def ofMDifferentiable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {U : Opens X} (f : U → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    (holomorphicStructureSheaf 𝓘(ℂ) X).obj.obj (op (α := Opens X) U) := ofContMDiff f hf.contMDiff

@[simp]
theorem ofMDifferentiable_apply {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {U : Opens X} (f : U → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : U) :
    ofMDifferentiable f hf x = f x := ofContMDiff_apply f hf.contMDiff x

open CategoryTheory.Limits

variable (I X)

/-- Evaluation of germs at their base point, as a morphism of commutative rings. -/
def evalHom (x : X) : (holomorphicStructureSheaf I X).presheaf.stalk x ⟶ CommRingCat.of ℂ :=
  colimit.desc _
    { pt := CommRingCat.of ℂ
      ι :=
        { app := fun U ↦ CommRingCat.ofHom (ContMDiffMap.evalRingHom ⟨x, (unop U).property⟩)
          naturality := by
            intro U V h
            apply CommRingCat.hom_ext
            apply RingHom.ext
            intro f
            -- Both categorical composites evaluate the restriction at the base point.
            exact map_apply (I := I) (X := X)
              (U := op (α := Opens X) (unop U).val)
              (V := op (α := Opens X) (unop V).val)
              ((OpenNhds.inclusion (X := TopCat.of X) x).map h.unop).op f ⟨x, (unop V).property⟩ } }

/-- The ring homomorphism evaluating a holomorphic germ at its base point. -/
def eval (x : X) : (holomorphicStructureSheaf I X).presheaf.stalk x →+* ℂ :=
  (evalHom I X x).hom

/-- Evaluation after the germ map is evaluation on the original section. -/
@[simp, reassoc]
theorem germ_evalHom (U : Opens X) (x : X) (hx : x ∈ U) :
    (holomorphicStructureSheaf I X).presheaf.germ U x hx ≫ evalHom I X x =
      eqToHom (obj_eq I X (op (α := Opens X) U)) ≫
        CommRingCat.ofHom (ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℂ))
          (n := ω) (R := ℂ) (⟨x, hx⟩ : U)) :=
  colimit.ι_desc _ _

/-- Evaluation of a germ, in the categorical form of the stalk evaluation map. -/
theorem evalHom_germ (U : Opens X) (x : X) (hx : x ∈ U)
    (f : (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X) U)) :
    ConcreteCategory.hom (evalHom I X x)
      (no_index (ConcreteCategory.hom
        ((holomorphicStructureSheaf I X).presheaf.germ U x hx) f)) =
      toFun I X (op (α := Opens X) U) f ⟨x, hx⟩ := (by
  rw [← ConcreteCategory.comp_apply, germ_evalHom]
  -- Mathlib's evaluation homomorphism evaluates the bundled section's underlying function.
  rfl)

-- Avoid indexing on carrier projections that normalize differently after import.
/-- Evaluating the germ of a section returns its value at the base point. -/
@[simp]
theorem eval_germ (U : Opens X) (x : X) (hx : x ∈ U)
    (f : (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X) U)) :
    eval I X x
      (no_index (ConcreteCategory.hom
        ((holomorphicStructureSheaf I X).presheaf.germ U x hx) f)) =
      toFun I X (op (α := Opens X) U) f ⟨x, hx⟩ := (by
  unfold eval
  exact evalHom_germ I X U x hx f)

/-- Every complex number is the value of a constant holomorphic germ. -/
theorem eval_surjective (x : X) : Function.Surjective (eval I X x) := by
  intro c
  refine ⟨(holomorphicStructureSheaf I X).presheaf.germ ⊤ x trivial (algebraMap ℂ _ c), ?_⟩
  exact (eval_germ I X ⊤ x trivial _).trans (algebraMap_apply (op ⊤) c ⟨x, trivial⟩)

instance (x : X) : Nontrivial ((holomorphicStructureSheaf I X).presheaf.stalk x) :=
  (eval_surjective I X x).nontrivial

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Precomposition by a complex analytic map, on the rings of holomorphic sections. -/
def precomp (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (holomorphicStructureSheaf J Y).obj.obj U →+*
      (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X)
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) :=
    { toFun := fun g ↦ ofContMDiff (fun x ↦ g ⟨f x.val, x.property⟩) (by
        apply (contMDiff g).comp (I' := J)
        exact (TauCeti.ContMDiff.subtypeVal_comp_iff (unop U) _).mp
          (hf.comp contMDiff_subtypeVal))
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

-- Index on evaluation rather than the categorical preimage and carrier projections.
@[simp]
theorem precomp_apply (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ)
    (g : (holomorphicStructureSheaf J Y).obj.obj U)
    (x : ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) :
    toFun I X (no_index (op (α := Opens X)
      ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))))
      (no_index (precomp I X f hf U g)) x = toFun J Y U g ⟨f x.val, x.property⟩ := (rfl)

/-- Precomposition by a complex analytic map preserves constant functions. -/
@[simp]
theorem precomp_algebraMap (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) (c : ℂ) :
    precomp I X f hf U (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  ext fun x ↦ (precomp_apply I X f hf U _ x).trans
    ((algebraMap_apply U c _).trans (algebraMap_apply _ c x).symm)

/-- Precomposition by a complex analytic map on holomorphic sections, bundled as a `ℂ`-algebra
homomorphism. -/
def precompAlgHom (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (holomorphicStructureSheaf J Y).obj.obj U →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X)
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) :=
  { precomp I X f hf U with commutes' := precomp_algebraMap I X f hf U }

/-- As a function, `precompAlgHom` is `precomp`. -/
@[simp]
theorem precompAlgHom_apply (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ)
    (g : (holomorphicStructureSheaf J Y).obj.obj U) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (precompAlgHom I X f hf U) g = precomp I X f hf U g := (rfl)

/-- The ring homomorphism underlying `precompAlgHom` is `precomp`. -/
@[simp]
theorem coe_precompAlgHom_ringHom (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    RingHomClass.toRingHom (F := no_index _) (α := no_index _) (β := no_index _)
      (precompAlgHom I X f hf U) = precomp I X f hf U := (rfl)

/-- Precomposition by a complex analytic map, on the rings of global holomorphic functions. Unlike
`precomp I X f hf (op ⊤)`, whose codomain is the ring of sections over the preimage of `⊤`, its
codomain is the ring of global sections, so that it maps ideals of global sections to ideals of
global sections. -/
def precompTop (f : X → Y) (hf : ContMDiff I J ω f) :
    (holomorphicStructureSheaf J Y).presheaf.obj (op ⊤) →+*
      (holomorphicStructureSheaf I X).presheaf.obj (op ⊤) :=
  precomp I X f hf (op ⊤)

/-- Pointwise, `precompTop I X f hf` sends a global holomorphic function `g` to `g ∘ f`. -/
@[simp]
theorem precompTop_apply (f : X → Y) (hf : ContMDiff I J ω f)
    (g : (holomorphicStructureSheaf J Y).presheaf.obj (op ⊤)) (x : ↥(⊤ : Opens X)) :
    toFun I X (op ⊤) (precompTop I X f hf g) x = toFun J Y (op ⊤) g ⟨f x.val, trivial⟩ := (rfl)

/-- Precomposition of global holomorphic functions preserves constants. -/
@[simp]
theorem precompTop_algebraMap (f : X → Y) (hf : ContMDiff I J ω f) (c : ℂ) :
    precompTop I X f hf (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  precomp_algebraMap I X f hf (op ⊤) c

/-- Precomposition by a complex analytic map on global holomorphic functions, bundled as a
`ℂ`-algebra homomorphism. -/
def precompTopAlgHom (f : X → Y) (hf : ContMDiff I J ω f) :
    (holomorphicStructureSheaf J Y).presheaf.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).presheaf.obj (op ⊤) :=
  precompAlgHom I X f hf (op ⊤)

/-- As a function, `precompTopAlgHom` is `precompTop`. -/
@[simp]
theorem precompTopAlgHom_apply (f : X → Y) (hf : ContMDiff I J ω f)
    (g : (holomorphicStructureSheaf J Y).presheaf.obj (op ⊤)) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (precompTopAlgHom I X f hf) g = precompTop I X f hf g := (rfl)

/-- The ring homomorphism underlying `precompTopAlgHom` is `precompTop`. -/
@[simp]
theorem coe_precompTopAlgHom_ringHom (f : X → Y) (hf : ContMDiff I J ω f) :
    RingHomClass.toRingHom (F := no_index _) (α := no_index _) (β := no_index _)
      (precompTopAlgHom I X f hf) = precompTop I X f hf := (rfl)

/-- A complex analytic map induces a morphism `𝒪_Y ⟶ f_*𝒪_X` by precomposition. -/
def homOfContMDiff (f : X → Y) (hf : ContMDiff I J ω f) :
    holomorphicStructureSheaf J Y ⟶
      (TopCat.Sheaf.pushforward CommRingCat (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (holomorphicStructureSheaf I X) where
  hom.app U := CommRingCat.ofHom (precomp I X f hf U)
  hom.naturality := by
    intro U V h
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro g
    apply holomorphicStructureSheaf.ext
    intro x
    -- Expose composition and pushforward so the section simp rules match directly.
    change precomp I X f hf V ((holomorphicStructureSheaf J Y).obj.map h g) x =
      (holomorphicStructureSheaf I X).obj.map
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).map h.unop).op
        (precomp I X f hf U g) x
    simp only [precomp_apply, map_apply]

@[simp]
theorem homOfContMDiff_app (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (homOfContMDiff I X f hf).hom.app U = CommRingCat.ofHom (precomp I X f hf U) := (rfl)

/-- A holomorphic map between complex curves induces a morphism of structure sheaves. -/
def homOfMDifferentiable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X]
    [IsManifold 𝓘(ℂ) 1 Y] (f : X → Y) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    holomorphicStructureSheaf 𝓘(ℂ) Y ⟶
      (TopCat.Sheaf.pushforward CommRingCat (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (holomorphicStructureSheaf 𝓘(ℂ) X) :=
  homOfContMDiff 𝓘(ℂ) X f hf.contMDiff

@[simp]
theorem homOfMDifferentiable_app {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X]
    [IsManifold 𝓘(ℂ) 1 Y] (f : X → Y) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (U : (Opens Y)ᵒᵖ) :
    (homOfMDifferentiable f hf).hom.app U =
      CommRingCat.ofHom (precomp 𝓘(ℂ) X f hf.contMDiff U) := (by
  unfold homOfMDifferentiable
  exact homOfContMDiff_app 𝓘(ℂ) X f hf.contMDiff U)

/-- A complex analytic map `f` pulls holomorphic germs at `f x` back to holomorphic germs at `x`,
by precomposition: the stalk map of `homOfContMDiff`. -/
def stalkPrecomp (f : X → Y) (hf : ContMDiff I J ω f) (x : X) :
    (holomorphicStructureSheaf J Y).presheaf.stalk (f x) →+*
      (holomorphicStructureSheaf I X).presheaf.stalk x :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat (f x)).map (homOfContMDiff I X f hf).hom ≫
    (holomorphicStructureSheaf I X).presheaf.stalkPushforward CommRingCat
      (TopCat.ofHom ⟨f, hf.continuous⟩) x).hom

/-- The pullback of the germ of a section is the germ of the precomposed section. -/
theorem stalkPrecomp_germ (f : X → Y) (hf : ContMDiff I J ω f) (x : X) (U : Opens Y)
    (hx : f x ∈ U) (g : (holomorphicStructureSheaf J Y).obj.obj (op U)) :
    stalkPrecomp I X f hf x
      (ConcreteCategory.hom ((holomorphicStructureSheaf J Y).presheaf.germ U (f x) hx) g) =
      ConcreteCategory.hom ((holomorphicStructureSheaf I X).presheaf.germ
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) x hx) (precomp I X f hf (op U) g) :=
  (congrArg ((holomorphicStructureSheaf I X).presheaf.stalkPushforward CommRingCat
      (TopCat.ofHom ⟨f, hf.continuous⟩) x)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U (f x) hx (homOfContMDiff I X f hf).hom g)).trans
    (TopCat.Presheaf.stalkPushforward_germ_apply CommRingCat (TopCat.ofHom ⟨f, hf.continuous⟩)
      (holomorphicStructureSheaf I X).presheaf U x hx (precomp I X f hf (op U) g))

/-- The pullback of the germ of a global section is the germ of the precomposed global section. -/
theorem stalkPrecomp_germ_top (f : X → Y) (hf : ContMDiff I J ω f) (x : X)
    (g : (holomorphicStructureSheaf J Y).presheaf.obj (op ⊤)) :
    stalkPrecomp I X f hf x
      (ConcreteCategory.hom ((holomorphicStructureSheaf J Y).presheaf.germ ⊤ (f x) trivial) g) =
      ConcreteCategory.hom ((holomorphicStructureSheaf I X).presheaf.germ ⊤ x trivial)
        (precompTop I X f hf g) :=
  stalkPrecomp_germ I X f hf x ⊤ trivial g

/-- Pulling a germ back along `f` preserves its value: the value at `x` of the pullback is the
value at `f x` of the germ. -/
@[simp]
theorem eval_stalkPrecomp (f : X → Y) (hf : ContMDiff I J ω f) (x : X)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f x)) :
    eval I X x (stalkPrecomp I X f hf x s) = eval J Y (f x) s := by
  obtain ⟨U, hx, g, rfl⟩ := (holomorphicStructureSheaf J Y).presheaf.exists_germ_eq s
  rw [stalkPrecomp_germ, eval_germ]
  exact (eval_germ I X _ x hx _).trans (precomp_apply I X f hf (op U) g ⟨x, hx⟩)

/-- Pulling holomorphic functions back along the identity does nothing. The direct image along the
identity of `X` is the sheaf itself, by definition. -/
@[simp]
theorem homOfContMDiff_id :
    homOfContMDiff I X id contMDiff_id = 𝟙 (holomorphicStructureSheaf I X) := by
  ext U : 3
  refine (homOfContMDiff_app I X id contMDiff_id U).trans ?_
  exact CommRingCat.hom_ext <| RingHom.ext fun h ↦ ext fun x ↦
    precomp_apply I X id contMDiff_id U h x

/-- Pulling global holomorphic functions back along the identity does nothing. -/
@[simp]
theorem precompTop_id : precompTop I X id contMDiff_id = RingHom.id _ := by
  apply RingHom.ext
  intro g
  apply holomorphicStructureSheaf.ext
  intro x
  rw [precompTop_apply, RingHom.id_apply]
  obtain ⟨x, hx⟩ := x
  rfl

/-- Pulling germs back along the identity does nothing. -/
@[simp]
theorem stalkPrecomp_id (x : X) : stalkPrecomp I X id contMDiff_id x = RingHom.id _ := by
  ext s
  obtain ⟨U, hx, g, rfl⟩ := (holomorphicStructureSheaf I X).presheaf.exists_germ_eq s
  exact stalkPrecomp_germ I X id contMDiff_id x U hx g

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- Pulling holomorphic functions back along `g ∘ f` is pulling back along `g` and then along `f`.
The direct image along `g ∘ f` is the direct image along `g` of that along `f`, by definition. -/
theorem homOfContMDiff_comp (g : Y → Z) (hg : ContMDiff J K ω g) (f : X → Y)
    (hf : ContMDiff I J ω f) :
    homOfContMDiff I X (g ∘ f) (hg.comp hf) = homOfContMDiff J Y g hg ≫
      (TopCat.Sheaf.pushforward CommRingCat (TopCat.ofHom ⟨g, hg.continuous⟩)).map
        (homOfContMDiff I X f hf) := by
  ext U : 3
  -- By definition, the component of the composite over `U` is precomposition with `g` over `U`
  -- followed by precomposition with `f` over `g⁻¹ U`.
  exact CommRingCat.hom_ext <| RingHom.ext fun h ↦ ext fun x ↦
    (precomp_apply I X (g ∘ f) (hg.comp hf) U h x).trans
      ((precomp_apply I X f hf (op ((Opens.map (TopCat.ofHom ⟨g, hg.continuous⟩)).obj U.unop))
        (precomp J Y g hg U h) x).trans (precomp_apply J Y g hg U h ⟨f x.val, x.property⟩)).symm

/-- Pulling germs back along `g ∘ f` is pulling back along `g` and then along `f`. -/
theorem stalkPrecomp_comp (g : Y → Z) (hg : ContMDiff J K ω g) (f : X → Y)
    (hf : ContMDiff I J ω f) (x : X)
    (s : (holomorphicStructureSheaf K Z).presheaf.stalk (g (f x))) :
    stalkPrecomp I X (g ∘ f) (hg.comp hf) x s =
      stalkPrecomp I X f hf x (stalkPrecomp J Y g hg (f x) s) := by
  obtain ⟨U, hx, h, rfl⟩ := (holomorphicStructureSheaf K Z).presheaf.exists_germ_eq s
  rw [stalkPrecomp_germ J Y g hg (f x) U hx h]
  exact (stalkPrecomp_germ I X (g ∘ f) (hg.comp hf) x U hx h).trans
    (stalkPrecomp_germ I X f hf x ((Opens.map (TopCat.ofHom ⟨g, hg.continuous⟩)).obj U) hx
      (precomp J Y g hg (op U) h)).symm

end holomorphicStructureSheaf

end RingSheaf

namespace holomorphicStructureSheaf

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- Evaluation of a holomorphic section over `U` at a point `x ∈ U`, bundled as a unital
`ℂ`-algebra homomorphism. -/
def sectionEvalAlgHom (U : Opens X) (x : X) (hx : x ∈ U) :
    (holomorphicStructureSheaf I X).obj.obj (op U) →ₐ[ℂ] ℂ :=
  ContMDiffMap.evalAlgHom (⟨x, hx⟩ : U)

-- Avoid indexing on carrier projections that normalize differently after import.
/-- Point evaluation sends a holomorphic section to its value at `⟨x, hx⟩`. -/
@[simp]
theorem sectionEvalAlgHom_apply (U : Opens X) (x : X) (hx : x ∈ U)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (sectionEvalAlgHom I X U x hx) s = s ⟨x, hx⟩ :=
  ContMDiffMap.evalAlgHom_apply ℂ (⟨x, hx⟩ : U) s

/-- Evaluating on `V` after restricting along `V ≤ U` agrees with evaluating on `U`. -/
@[simp]
theorem sectionEvalAlgHom_comp_restrictAlgHom {U V : Opens X} (h : V ≤ U) (x : X) (hx : x ∈ V) :
    AlgHom.comp (R := ℂ) (A := no_index _) (B := no_index _) (C := ℂ)
        (sectionEvalAlgHom I X V x hx) (restrictAlgHom I h) =
      sectionEvalAlgHom I X U x (h hx) := by
  ext s
  exact (sectionEvalAlgHom_apply I X V x hx _).trans
    ((restrictAlgHom_apply h s ⟨x, hx⟩).trans (sectionEvalAlgHom_apply I X U x (h hx) s).symm)

/-- Composing stalk evaluation at `x` with the germ map on `U` gives `sectionEvalAlgHom` as a ring
homomorphism. -/
@[simp]
theorem eval_comp_germ (U : Opens X) (x : X) (hx : x ∈ U) :
    RingHom.comp (α := no_index _) (β := no_index _) (γ := ℂ) (eval I X x)
        (CommRingCat.Hom.hom (R := no_index _) (S := no_index _)
          ((holomorphicStructureSheaf I X).presheaf.germ U x hx)) =
      (sectionEvalAlgHom I X U x hx : (holomorphicStructureSheaf I X).obj.obj (op U) →+* ℂ) := by
  ext s
  exact (eval_germ I X U x hx s).trans (sectionEvalAlgHom_apply I X U x hx s).symm

/-- Point evaluation of holomorphic sections over `U` at `x ∈ U` is surjective onto `ℂ`. -/
theorem sectionEvalAlgHom_surjective (U : Opens X) (x : X) (hx : x ∈ U) :
    Function.Surjective (sectionEvalAlgHom I X U x hx) := fun c ↦
  ⟨algebraMap ℂ _ c, (sectionEvalAlgHom I X U x hx).commutes c⟩

/-- Evaluation of a global holomorphic section at `x : X`, as a unital `ℂ`-algebra homomorphism
`𝒪_X(⊤) →ₐ[ℂ] ℂ`. -/
def evalTopAlgHom (x : X) :
    (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ :=
  sectionEvalAlgHom I X ⊤ x trivial

theorem evalTopAlgHom_def (x : X) :
    evalTopAlgHom I X x = sectionEvalAlgHom I X ⊤ x trivial := (rfl)

/-- Global point evaluation sends a section `s` to `s ⟨x, trivial⟩`. -/
@[simp]
theorem evalTopAlgHom_apply (x : X) (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (evalTopAlgHom I X x) s = s ⟨x, trivial⟩ :=
  sectionEvalAlgHom_apply I X ⊤ x trivial s

/-- Evaluating at `x` after precomposing a global holomorphic function with `f` evaluates at
`f x`. -/
@[simp]
theorem evalTopAlgHom_toRingHom_comp_precompTop {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] (f : X → Y) (hf : ContMDiff I J ω f)
    (x : X) :
    RingHom.comp (α := no_index _) (β := no_index _) (γ := ℂ)
        (evalTopAlgHom I X x : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →+* ℂ)
        (precompTop I X f hf) =
      (evalTopAlgHom J Y (f x) : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →+* ℂ) := by
  ext s
  rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, evalTopAlgHom_apply,
    evalTopAlgHom_apply]
  exact precompTop_apply I X f hf s ⟨x, trivial⟩

end Evaluation

/-- An ambient function analytic on an open set defines a holomorphic section there. -/
def ofAnalyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Opens E} (f : E → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op U) :=
  ofContMDiff (fun x : U ↦ f x.val) fun x ↦
    (TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.2 (hf x.val x.property)).comp x
      contMDiff_subtypeVal.contMDiffAt

/-- The section associated to an ambient analytic function evaluates to that function. -/
@[simp]
theorem ofAnalyticOnNhd_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Opens E} (f : E → ℂ) (hf : AnalyticOnNhd ℂ f U) (x : U) :
    toFun (no_index 𝓘(ℂ, E)) (no_index E) (no_index (op U))
      (ofAnalyticOnNhd f hf) (no_index x) = f x.val :=
  ofContMDiff_apply _ _ x

/-- Extend a holomorphic section by zero outside its open domain. -/
def extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {U : Opens X}
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) : X → ℂ :=
  Function.extend Subtype.val s 0

/-- Extension by zero agrees with the original section on its domain. -/
@[simp]
theorem extend_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {U : Opens X}
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : U) :
    extend s x.val = s x :=
  Subtype.val_injective.extend_apply s 0 x

/-- Extension by zero vanishes outside the domain of the section. -/
@[simp]
theorem extend_apply_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {U : Opens X}
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) {x : X} (hx : x ∉ U) :
    extend s x = 0 :=
  Function.extend_apply' s (0 : X → ℂ) x fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- Extension by zero is holomorphic at each point of the section's open domain. -/
theorem contMDiffAt_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {U : Opens X}
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : U) :
    ContMDiffAt I 𝓘(ℂ) ω (extend s) x.val :=
  (contMDiff s x).extend_subtypeVal 0

/-- Extension by zero of a holomorphic section on an open subset of a normed space is analytic
on that open set. -/
theorem analyticOnNhd_extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Opens E} (s : (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op U)) :
    AnalyticOnNhd ℂ (extend s) U := fun x hx ↦
  TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.1
    (contMDiffAt_extend s ⟨x, hx⟩)

end holomorphicStructureSheaf

section ModuleSheaf

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type u) [TopologicalSpace X] [ChartedSpace H X]

/-- The sheaf of complex analytic functions `U → ℂ`, bundled as `C^ω` maps.
For a manifold in universe zero, its underlying presheaf agrees with the ring sheaf
`holomorphicStructureSheaf` (`holomorphicStructureSheafModules.forget_eq`). -/
def holomorphicStructureSheafModules : TopCat.Sheaf (ModuleCat.{u} ℂ) (TopCat.of X) where
  obj :=
    { obj := fun U ↦ ModuleCat.of ℂ C^ω⟮I, (unop U : Opens X); ℂ⟯
      map := fun h ↦ ModuleCat.ofHom
        { toFun := ContMDiffMap.restrictRingHom I 𝓘(ℂ) ℂ (leOfHom h.unop)
          map_add' := fun f g ↦ map_add _ f g
          map_smul' := fun _ _ ↦ rfl }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{u} ℂ))]
    exact (TopCat.subsheafToTypes (contMDiffLocalPredicate I 𝓘(ℂ) ω X ℂ)).property

namespace holomorphicStructureSheafModules

/-- The function underlying a section of the holomorphic module sheaf. -/
def toFun (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheafModules I X).obj.obj U → ↥(unop U) → ℂ :=
  (DFunLike.coe : C^ω⟮I, (unop U : Opens X); ℂ⟯ → ↥(unop U) → ℂ)

instance holomorphicModuleSectionsCoeFun (U : (Opens (TopCat.of X))ᵒᵖ) :
    CoeFun ((holomorphicStructureSheafModules I X).obj.obj U) (fun _ ↦ ↥(unop U) → ℂ) where
  coe := toFun I X U

variable {I X}

/-- A section of the module sheaf is complex analytic on its domain. -/
theorem contMDiff {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheafModules I X).obj.obj U) : ContMDiff I 𝓘(ℂ) ω f :=
  -- The module object is defined with carrier `C^ω⟮I, U; ℂ⟯`. Select that bundled-map type
  -- to apply its regularity field before elaborating the module-section function coercion.
  (show C^ω⟮I, (unop U : Opens X); ℂ⟯ from f).contMDiff

/-- A section of the module sheaf is holomorphic on its domain. -/
theorem mdifferentiable {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheafModules I X).obj.obj U) : MDifferentiable I 𝓘(ℂ) f :=
  (contMDiff f).mdifferentiable (by simp)

/-- A section of the module sheaf of a complex manifold modelled on `E`, as a smooth function of
the underlying real manifold. -/
def toContMDiffMap {Z : Type u} [TopologicalSpace Z] [ChartedSpace E Z] {U : Opens Z}
    (f : (holomorphicStructureSheafModules 𝓘(ℂ, E) Z).obj.obj (op (α := Opens Z) U)) :
    C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨f, by simpa only [modelWithCornersSelf_restrictScalars] using
    ((contMDiff f).of_le le_top).restrictScalars ℝ⟩

/-- Regarding a holomorphic section as a real smooth function preserves its values. -/
@[simp]
theorem toContMDiffMap_apply {Z : Type u} [TopologicalSpace Z] [ChartedSpace E Z] {U : Opens Z}
    (f : (holomorphicStructureSheafModules 𝓘(ℂ, E) Z).obj.obj (op (α := Opens Z) U)) (x : U) :
    toContMDiffMap f x = f x :=
  (rfl)

/-- Complex analytic functions give sections of the module sheaf for any complex model. -/
def ofContMDiff {U : Opens X} (f : U → ℂ) (hf : ContMDiff I 𝓘(ℂ) ω f) :
    (holomorphicStructureSheafModules I X).obj.obj (op (α := Opens X) U) :=
  ⟨f, hf⟩

@[simp]
theorem ofContMDiff_apply {U : Opens X} (f : U → ℂ)
    (hf : ContMDiff I 𝓘(ℂ) ω f) (x : U) :
    ofContMDiff f hf x = f x := by
  unfold ofContMDiff toFun
  rfl

@[simp]
theorem zero_apply {U : (Opens (TopCat.of X))ᵒᵖ} (x : ↥(unop U)) :
    (0 : (holomorphicStructureSheafModules I X).obj.obj U) x = 0 := by
  unfold toFun
  rfl

@[simp]
theorem add_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f g : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (f + g) x = f x + g x := by
  unfold toFun
  rfl

@[simp]
theorem neg_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (-f) x = -f x := by
  unfold toFun
  rfl

@[simp]
theorem sub_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f g : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (f - g) x = f x - g x := by
  unfold toFun
  rfl

@[simp]
theorem smul_apply {U : (Opens (TopCat.of X))ᵒᵖ} (c : ℂ)
    (f : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (c • f) x = c • f x := by
  unfold toFun
  rfl

/-- Sections of the module sheaf are equal if they agree at every point. -/
@[ext]
theorem ext {U : (Opens (TopCat.of X))ᵒᵖ}
    {f g : (holomorphicStructureSheafModules I X).obj.obj U}
    (h : ∀ x, f x = g x) : f = g := ContMDiffMap.ext h

variable (I X)

@[simp]
theorem map_apply {U V : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ V)
    (f : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop V)) :
    (holomorphicStructureSheafModules I X).obj.map h f x =
      f (Opens.inclusion (leOfHom h.unop) x) := (rfl)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Precomposition by a complex analytic map `f`, on the complex vector spaces of holomorphic
sections over an open set `U` and over its inverse image, by composition of the original
analytic maps. -/
def precompLinearMap (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (holomorphicStructureSheafModules J Y).obj.obj U →ₗ[ℂ]
      (holomorphicStructureSheafModules I X).obj.obj
        (op (α := Opens X) ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) where
  toFun := fun g ↦ ofContMDiff (fun x ↦ g ⟨f x.val, x.property⟩) (by
    apply (contMDiff g).comp (I' := J)
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff (unop U) _).mp
      (hf.comp contMDiff_subtypeVal))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem precompLinearMap_apply (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ)
    (g : (holomorphicStructureSheafModules J Y).obj.obj U)
    (x : ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) :
    precompLinearMap I X f hf U g x = g ⟨f x.val, x.property⟩ := by
  unfold precompLinearMap toFun ofContMDiff
  rfl

/-- A complex analytic map `f` induces a morphism `𝒪_Y ⟶ f_*𝒪_X` of presheaves of complex vector
spaces by precomposition. On a universe-zero manifold it is the linear counterpart of
`holomorphicStructureSheaf.homOfContMDiff`. -/
def homOfContMDiff (f : X → Y) (hf : ContMDiff I J ω f) :
    (holomorphicStructureSheafModules J Y).obj ⟶
      (TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (holomorphicStructureSheafModules I X).obj where
  app U := ModuleCat.ofHom (precompLinearMap I X f hf U)
  naturality _ _ _ := rfl

@[simp]
theorem homOfContMDiff_app (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (homOfContMDiff I X f hf).app U = ModuleCat.ofHom (precompLinearMap I X f hf U) :=
  (rfl)

/-- Precomposition by a complex analytic map `f` with a complex analytic inverse `g` is bijective
on sections: a holomorphic function `h` on `f ⁻¹' U` is the pullback of the holomorphic function
`y ↦ h (g y)` on `U`, and only of it. -/
theorem precompLinearMap_bijective (f : X → Y) (hf : ContMDiff I J ω f) (g : Y → X)
    (hg : ContMDiff J I ω g) (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f)
    (U : (Opens Y)ᵒᵖ) : Function.Bijective (precompLinearMap I X f hf U) := by
  -- `g` maps `U` into its inverse image under `f`.
  let k : ↥(unop U) → ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U)) :=
    fun y ↦ ⟨g y.val, ((hfg y.val).symm ▸ y.property : f (g y.val) ∈ unop U)⟩
  have hk : ContMDiff J I ω k := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hg.comp contMDiff_subtypeVal
  have hfk (y : ↥(unop U)) : (⟨f (k y).val, (k y).property⟩ : ↥(unop U)) = y := Subtype.ext
      (hfg y.val)
  refine ⟨fun h₁ h₂ h ↦ ext fun y ↦ ?_, fun h ↦ ⟨ofContMDiff (fun y ↦ h (k y))
    ((contMDiff h).comp hk), ext fun x ↦ ?_⟩⟩
  · simpa only [precompLinearMap_apply, hfk] using congr($h (k y))
  · rw [precompLinearMap_apply, ofContMDiff_apply]
    exact congrArg h (Subtype.ext (hgf x.val))

/-- Precomposition by a complex analytic map `f` with a complex analytic inverse `g` identifies
`𝒪_Y` with `f_*𝒪_X`. -/
theorem isIso_homOfContMDiff (f : X → Y) (hf : ContMDiff I J ω f) (g : Y → X)
    (hg : ContMDiff J I ω g) (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    IsIso (homOfContMDiff I X f hf) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun U ↦ ?_
  rw [homOfContMDiff_app, ConcreteCategory.isIso_iff_bijective]
  exact precompLinearMap_bijective I X f hf g hg hgf hfg U

/-- Pulling holomorphic functions back along the identity does nothing. The direct image along the
identity of `X` is the presheaf itself, by definition. -/
@[simp]
theorem homOfContMDiff_id :
    homOfContMDiff I X id contMDiff_id = 𝟙 (holomorphicStructureSheafModules I X).obj := by
  ext U : 2
  refine (homOfContMDiff_app I X id contMDiff_id U).trans ?_
  exact ModuleCat.hom_ext <| LinearMap.ext fun h ↦ ext fun x ↦
    precompLinearMap_apply I X id contMDiff_id U h x

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- Pulling holomorphic functions back along `g ∘ f` is pulling back along `g` and then along `f`.
The direct image along `g ∘ f` is the direct image along `g` of that along `f`, by definition. -/
theorem homOfContMDiff_comp (g : Y → Z) (hg : ContMDiff J K ω g) (f : X → Y)
    (hf : ContMDiff I J ω f) :
    homOfContMDiff I X (g ∘ f) (hg.comp hf) = homOfContMDiff J Y g hg ≫
      (TopCat.Presheaf.pushforward (ModuleCat ℂ) (TopCat.ofHom ⟨g, hg.continuous⟩)).map
        (homOfContMDiff I X f hf) := by
  ext U : 2
  -- By definition, the component of the composite over `U` is precomposition with `g` over `U`
  -- followed by precomposition with `f` over `g⁻¹ U`.
  exact ModuleCat.hom_ext <| LinearMap.ext fun h ↦ ext fun x ↦
    (precompLinearMap_apply I X (g ∘ f) (hg.comp hf) U h x).trans
      ((precompLinearMap_apply I X f hf
        (op ((Opens.map (TopCat.ofHom ⟨g, hg.continuous⟩)).obj U.unop))
        (precompLinearMap J Y g hg U h) x).trans
          (precompLinearMap_apply J Y g hg U h ⟨f x.val, x.property⟩)).symm

end holomorphicStructureSheafModules

end ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

namespace holomorphicStructureSheafModules

/-- Sections of the module sheaf are the same complex vector spaces as the ring sections. -/
theorem obj_eq (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheafModules I X).obj.obj U =
      ModuleCat.of ℂ ((holomorphicStructureSheaf I X).obj.obj U) := (rfl)

/-- Ring sections and module sections have the same complex vector space structure. -/
def sectionsLinearEquiv (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheafModules I X).obj.obj U ≃ₗ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj U :=
  LinearEquiv.refl ℂ _

@[simp]
theorem sectionsLinearEquiv_apply (U : (Opens (TopCat.of X))ᵒᵖ)
    (f : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    sectionsLinearEquiv I X U f x = f x := (rfl)

@[simp]
theorem sectionsLinearEquiv_symm_apply (U : (Opens (TopCat.of X))ᵒᵖ)
    (f : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    (sectionsLinearEquiv I X U).symm f x = f x := (rfl)

/-- Forgetting the ring or module structure gives the same presheaf of functions. -/
theorem forget_eq :
    (holomorphicStructureSheafModules I X).obj ⋙ forget (ModuleCat ℂ) =
      (holomorphicStructureSheaf I X).obj ⋙ forget CommRingCat := (rfl)

end holomorphicStructureSheafModules

namespace holomorphicStructureSheaf

variable {I X} in
/-- A global section of the structure sheaf is complex analytic as a function on `X`. -/
theorem contMDiff_top (f : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    ContMDiff I 𝓘(ℂ) ω (fun x : X ↦ f ⟨x, trivial⟩) :=
  (contMDiff f).comp (I' := I)
    ((TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) ⊤ _).mp contMDiff_id)

/-- Global sections of the holomorphic structure sheaf are isomorphic as a `ℂ`-algebra to the
bundled global complex analytic functions `C^ω⟮I, X; ℂ⟯`. -/
def globalSectionsContMDiffMapEquiv :
    (holomorphicStructureSheaf I X).obj.obj (op ⊤) ≃ₐ[ℂ] C^ω⟮I, X; ℂ⟯ where
  toFun f := ⟨fun x ↦ f ⟨x, trivial⟩, contMDiff_top f⟩
  invFun g := ofContMDiff (fun x : (⊤ : Opens X) ↦ g x.val)
    (g.contMDiff.comp contMDiff_subtypeVal)
  left_inv _ := ext fun x ↦ ofContMDiff_apply (I := I) _ _ x
  right_inv g := ContMDiffMap.ext fun x ↦ ofContMDiff_apply (I := I)
    (fun y : (⊤ : Opens X) ↦ g y.val) (g.contMDiff.comp contMDiff_subtypeVal) ⟨x, trivial⟩
  map_mul' f g := ContMDiffMap.ext fun x ↦ mul_apply (I := I) f g ⟨x, trivial⟩
  map_add' f g := ContMDiffMap.ext fun x ↦ add_apply (I := I) f g ⟨x, trivial⟩
  map_smul' c f := ContMDiffMap.ext fun x ↦ smul_apply (I := I) c f ⟨x, trivial⟩

/-- The analytic function associated with a global section has the same values. -/
@[simp]
theorem globalSectionsContMDiffMapEquiv_apply
    (f : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) (x : X) :
    (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (globalSectionsContMDiffMapEquiv I X) f : C^ω⟮I, X; ℂ⟯) x = f ⟨x, trivial⟩ :=
  (rfl)

/-- The global section associated with an analytic function has the same values. -/
@[simp]
theorem globalSectionsContMDiffMapEquiv_symm_apply
    (g : C^ω⟮I, X; ℂ⟯) (x : (⊤ : Opens X)) :
    (globalSectionsContMDiffMapEquiv I X).symm g x = g x.val :=
  ofContMDiff_apply (I := I) _ _ x

/-- On a discrete charted space, every function `X → ℂ` is complex analytic, identifying global
sections of the holomorphic structure sheaf with `X → ℂ` as a `ℂ`-algebra. -/
def globalSectionsEquivPi [DiscreteTopology X] :
    (holomorphicStructureSheaf I X).obj.obj (op ⊤) ≃ₐ[ℂ] (X → ℂ) where
  toFun f x := f ⟨x, trivial⟩
  invFun g := ofContMDiff (fun x : (⊤ : Opens X) ↦ g x.val) contMDiff_of_discreteTopology
  left_inv _ := ext fun x ↦ ofContMDiff_apply (I := I) _ _ x
  right_inv _ := funext fun x ↦ ofContMDiff_apply (I := I) _ _ ⟨x, trivial⟩
  map_mul' f g := funext fun x ↦ mul_apply (I := I) f g ⟨x, trivial⟩
  map_add' f g := funext fun x ↦ add_apply (I := I) f g ⟨x, trivial⟩
  map_smul' c f := funext fun x ↦ smul_apply (I := I) c f ⟨x, trivial⟩

/-- The function on a discrete space associated with a global section has the same values. -/
@[simp]
theorem globalSectionsEquivPi_apply [DiscreteTopology X]
    (f : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) (x : X) :
    (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (globalSectionsEquivPi I X) f : X → ℂ) x = f ⟨x, trivial⟩ :=
  (rfl)

/-- The global section associated with a function on a discrete space has the same values. -/
@[simp]
theorem globalSectionsEquivPi_symm_apply [DiscreteTopology X]
    (g : X → ℂ) (x : (⊤ : Opens X)) :
    (globalSectionsEquivPi I X).symm g x = g x.val :=
  ofContMDiff_apply (I := I) _ _ x

variable [I.Boundaryless] [IsManifold I 1 X] [CompactSpace X] [PreconnectedSpace X]

section Nonempty

variable [Nonempty X]

/-- On a nonempty compact connected complex manifold, every global holomorphic section
is a unique constant section. -/
theorem algebraMap_bijective :
    Function.Bijective (algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤))) := by
  constructor
  · intro c d h
    simpa only [algebraMap_apply] using
      congrArg (fun f ↦ f ⟨Classical.arbitrary X, trivial⟩) h
  · intro f
    obtain ⟨c, hc⟩ :=
      ((contMDiff_top f).mdifferentiable (by simp)).exists_eq_const_of_compactSpace
    refine ⟨c, holomorphicStructureSheaf.ext fun x ↦ ?_⟩
    rw [algebraMap_apply]
    exact (congrFun hc x).symm

/-- Constants identify the global sections of the holomorphic structure sheaf with `ℂ`. -/
def globalSectionsEquiv :
    ℂ ≃ₐ[ℂ] ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) :=
  AlgEquiv.ofBijective (Algebra.ofId ℂ _) (algebraMap_bijective I X)

-- Avoid indexing on the unexposed section representation inside the equivalence type.
@[simp]
theorem globalSectionsEquiv_apply (c : ℂ) :
    DFunLike.coe (F := no_index (ℂ ≃ₐ[ℂ]
      ((holomorphicStructureSheaf I X).obj.obj (op ⊤))))
      (globalSectionsEquiv I X) c = algebraMap ℂ _ c := by
  simpa only [Algebra.algebraMap_self_apply] using (globalSectionsEquiv I X).commutes c

/-- Evaluation at any point is the inverse of the constant-section isomorphism. -/
theorem globalSectionsEquiv_symm_apply
    (f : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) (x : (⊤ : Opens X)) :
    (globalSectionsEquiv I X).symm f = f x := by
  obtain ⟨c, rfl⟩ := (globalSectionsEquiv I X).surjective f
  rw [AlgEquiv.symm_apply_apply, globalSectionsEquiv_apply, algebraMap_apply]

section CompactAlgHom

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℂ E' H')
  (Y : Type) [TopologicalSpace Y] [ChartedSpace H' Y]

/-- On a compact connected boundaryless complex manifold `Y`, every unital `ℂ`-algebra homomorphism
out of `𝒪_Y(⊤)` evaluates a global section `s` at any point `y : Y` and maps that constant into
`A`. -/
theorem algHom_apply_of_compactSpace [J.Boundaryless] [IsManifold J 1 Y] [CompactSpace Y]
    [PreconnectedSpace Y] {A : Type*} [Semiring A] [Algebra ℂ A]
    (φ : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →ₐ[ℂ] A)
    (s : (holomorphicStructureSheaf J Y).obj.obj (op ⊤)) (y : Y) :
    φ s = algebraMap ℂ A (s ⟨y, trivial⟩) := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨c, rfl⟩ := (globalSectionsEquiv J Y).surjective s
  rw [globalSectionsEquiv_apply, φ.commutes, algebraMap_apply]

/-- When `Y` is a nonempty compact connected boundaryless complex manifold, there is a unique
unital `ℂ`-algebra homomorphism from `𝒪_Y(⊤)` to any `ℂ`-algebra `A`, sending each constant section
to the corresponding scalar in `A`. -/
@[instance_reducible]
def uniqueAlgHomOfCompactSpace [J.Boundaryless] [IsManifold J 1 Y] [CompactSpace Y]
    [PreconnectedSpace Y] [Nonempty Y] (A : Type*) [Semiring A] [Algebra ℂ A] :
    Unique ((holomorphicStructureSheaf J Y).obj.obj (op ⊤) →ₐ[ℂ] A) where
  default := (Algebra.ofId ℂ A).comp (globalSectionsEquiv J Y).symm.toAlgHom
  uniq φ := AlgHom.ext fun s ↦ by
    let y : Y := Classical.arbitrary Y
    exact (algHom_apply_of_compactSpace J Y φ s y).trans
      (algHom_apply_of_compactSpace J Y _ s y).symm

end CompactAlgHom

instance : FiniteDimensional ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) :=
  (globalSectionsEquiv I X).toLinearEquiv.finiteDimensional

/-- The space of global holomorphic sections on a nonempty compact connected complex
manifold is one-dimensional over `ℂ`. -/
@[simp]
theorem finrank_globalSections :
    Module.finrank ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) = 1 := by
  rw [← (globalSectionsEquiv I X).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℂ

/-- On a nonempty compact connected boundaryless complex manifold, the only character of
`𝒪_X(⊤)` is point evaluation, at any point. -/
instance instUniqueGlobalSectionsAlgHom :
    Unique ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
  uniqueAlgHomOfCompactSpace I X ℂ

end Nonempty

/-- On a compact connected boundaryless complex manifold with at least two points, point evaluation
into the characters of `𝒪_X(⊤)` is not injective. -/
theorem not_injective_evalTopAlgHom [Nontrivial X] :
    ¬ Function.Injective (evalTopAlgHom I X) :=
  fun h ↦ not_subsingleton X h.subsingleton

end holomorphicStructureSheaf

namespace holomorphicStructureSheafModules

variable [I.Boundaryless] [IsManifold I 1 X] [CompactSpace X] [PreconnectedSpace X]
  [Nonempty X]

instance : FiniteDimensional ℂ
    ((holomorphicStructureSheafModules I X).obj.obj (op (α := Opens X) ⊤)) :=
  (sectionsLinearEquiv I X (op (α := Opens X) ⊤)).symm.finiteDimensional

/-- The module sheaf's global sections on a nonempty compact connected complex manifold
form a one-dimensional complex vector space. -/
@[simp]
theorem finrank_globalSections :
    Module.finrank ℂ
      ((holomorphicStructureSheafModules I X).obj.obj (op (α := Opens X) ⊤)) = 1 := by
  rw [(sectionsLinearEquiv I X (op (α := Opens X) ⊤)).finrank_eq]
  exact holomorphicStructureSheaf.finrank_globalSections I X

end holomorphicStructureSheafModules

end TauCeti
