/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Opens
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.FiberBundle.Separation

/-!
# The sheaf of holomorphic sections of a holomorphic vector bundle

Let `V` be a complex vector bundle with model fibre `F` over a complex manifold `X` with model
`I`. Its sheaf of holomorphic sections assigns to an open set `U` the complex vector space of
sections `s : (x : U) → V x` whose bundled map `x ↦ ⟨x, s x⟩` into the total space is complex
analytic. When the coordinate changes of `V` are holomorphic (Mathlib's
`ContMDiffVectorBundle ω F V I`), this is the sheaf of sections of the holomorphic bundle `V`; for
`F = ℂ` it is the sheaf of sections of a holomorphic line bundle `L`, the sheaf `𝒪(L)` of
Forster's *Lectures on Riemann Surfaces*, §29. The construction itself needs only a vector bundle
structure on `V`: sums and scalar multiples of analytic sections are analytic by Mathlib's
`ContMDiffAt.add_section` and `ContMDiffAt.const_smul_section`.

The underlying sheaf of types is Mathlib's `TopCat.subsheafToTypes` for the local predicate
`TauCeti.holomorphicSectionLocalPredicate`. Analyticity of the bundled map is local, using
`TauCeti.contMDiffLocalPredicate` with independent source and target universes. The sheaf of complex
vector spaces has exactly this underlying presheaf of types, which gives its sheaf condition, as for
`TauCeti.holomorphicStructureSheafModules`.

## Main definitions

* `Bundle.Trivialization.holomorphicSectionLinearEquiv`: a holomorphic rank-one frame and
  model coordinate identify native bundle sections with native holomorphic functions inside
  its base set; this commutes with restriction and makes no integrability assertion.

* `TauCeti.holomorphicSectionSheaf.contMDiff_mk_iff_extendSection`: analyticity of a section over
  an open set, read through its extension by zero `TauCeti.extendSectionByZero`.
* `TauCeti.holomorphicBundleSections`: the holomorphic sections of `V` over an open set, as a
  complex subspace of all sections.
* `TauCeti.holomorphicBundleSections.topEquivContMDiffSection`: global holomorphic sections
  identified with native analytic sections, preserving their values in the original fibres.
* `TauCeti.holomorphicSectionSheaf`: the sheaf of holomorphic sections, as a
  `TopCat.Sheaf (ModuleCat.{max u v} ℂ)`.
* `TauCeti.holomorphicSectionSheaf.sectionEval`: evaluation of the sections over an open set at
  one of its points, a linear map to the fibre.
* `TauCeti.holomorphicSectionSheaf.instModuleHolomorphic`: the sections over an open set are a
  module over the holomorphic functions on it, compatibly with restriction
  (`TauCeti.holomorphicSectionSheaf.map_holomorphic_smul`).
* `TauCeti.holomorphicSectionSheaf.homOfLinearMap`: the sheaf morphism induced by a fibrewise
  linear map whose total-space map is analytic.
* `TauCeti.holomorphicSectionSheaf.isoOfLinearEquiv`: the sheaf isomorphism induced by an
  isomorphism of holomorphic vector bundles.
* `TauCeti.holomorphicSectionSheaf.trivialIso`: the sheaf of the trivial line bundle is the
  holomorphic structure sheaf `TauCeti.holomorphicStructureSheafModules`.
* `TauCeti.holomorphicSectionSheaf.prodFst`, `prodSnd`, `prodInl`, `prodInr` and
  `TauCeti.holomorphicSectionSheaf.prodBicone`: the projections and inclusions of a direct sum
  `V₁ ×ᵇ V₂` on sheaves of sections.

## Main results

* `TauCeti.holomorphicSectionSheaf.existsUnique_gluing`: holomorphic sections that agree on
  overlaps glue uniquely; restriction is `TauCeti.holomorphicSectionSheaf.map_apply`.
  `TauCeti.holomorphicSectionSheaf.exists_gluing_of_le` restricts the glued section to any open
  set covered by the family.
* `TauCeti.holomorphicSectionSheaf.contMDiffOn_extendSectionByZero` and
  `TauCeti.holomorphicSectionSheaf.contMDiffOn_real_extendSectionByZero`: a section over an open
  set, extended by zero, is analytic on that set, and smooth there over `ℝ`.
* `TauCeti.holomorphicSectionSheaf.ext_nhdsNE`, `TauCeti.holomorphicSectionSheaf.eq_of_forall_ne`:
  over a base without isolated points, sections over an open set that agree on a punctured
  neighbourhood of every point, or off one point, are equal.
* `Bundle.Trivialization.sectionEval_surjective`: in a holomorphic frame, sections over an open
  set in the frame domain take every value in each fibre.
* `TauCeti.holomorphicSectionSheaf.sum_hom_app_apply` and
  `TauCeti.holomorphicSectionSheaf.comp_hom_app_apply`: finite sums and composites of morphisms of
  sheaves of holomorphic sections act pointwise on values.
* `TauCeti.holomorphicSectionSheaf.sectionEval_surjective_iff_of_linearEquiv`: isomorphic
  holomorphic vector bundles have sections taking every value at the same points; a bundle whose
  global sections take every value at every point is globally generated.
* `TauCeti.holomorphicSectionSheaf.prodBiconeIsBilimit`: the sheaf of sections of a direct sum
  `V₁ ×ᵇ V₂` is the biproduct of the two sheaves of sections.
* `TauCeti.holomorphicSectionSheaf.prodIso`: the resulting isomorphism with `⊞`. Finite direct
  sums are iterated binary ones.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §29.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type v) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- Analyticity of the bundled map `x ↦ ⟨x, s x⟩` into the total space, as a local predicate on
sections of `V` over open sets. -/
def holomorphicSectionLocalPredicate : TopCat.LocalPredicate (fun x : TopCat.of X ↦ V x) where
  pred {U} s := ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))
  res {U W} i f h := by
    have hf := (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω)
      (fun x : W ↦ TotalSpace.mk' F (x : X) (f x))).mpr h
    exact (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω) _).mp
      ((contMDiffLocalPredicate I (I.prod 𝓘(ℂ, F)) ω X (TotalSpace F V)).res i _ hf)
  locality {U} f w := by
    apply (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω) _).mp
    apply (contMDiffLocalPredicate I (I.prod 𝓘(ℂ, F)) ω X (TotalSpace F V)).locality
    intro x
    obtain ⟨W, hx, i, hW⟩ := w x
    exact ⟨W, hx, i,
      (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω) _).mpr hW⟩

@[simp]
theorem holomorphicSectionLocalPredicate_pred {U : Opens (TopCat.of X)} (s : (x : U) → V x) :
    (holomorphicSectionLocalPredicate I F V).pred s ↔
      ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x)) :=
  Iff.rfl

variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

namespace holomorphicSectionSheaf

variable {I F V}

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- A section over an open set is analytic exactly when its extension by zero is analytic at
every point of the open set. -/
theorem contMDiff_mk_iff_extendSection {U : Opens X} (s : (x : U) → V x) :
    ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x)) ↔
      ∀ x : U, ContMDiffAt I (I.prod 𝓘(ℂ, F)) ω
        (fun y : X ↦ TotalSpace.mk' F y (extendSectionByZero s y)) x :=
  forall_congr' (contMDiffAt_mk_subtype_iff_extendSectionByZero s)

end holomorphicSectionSheaf

open holomorphicSectionSheaf in
/-- The holomorphic sections of `V` over an open set `U`, as a complex subspace of all sections:
those whose bundled map into the total space is complex analytic. -/
def holomorphicBundleSections (U : Opens X) : Submodule ℂ ((x : U) → V x) where
  carrier := {s | ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))}
  zero_mem' := (contMDiff_zeroSection ℂ V).comp contMDiff_subtypeVal
  add_mem' {s t} hs ht := by
    refine (contMDiff_mk_iff_extendSection _).2 fun x ↦ ?_
    refine (((contMDiff_mk_iff_extendSection s).1 hs x).add_section
      ((contMDiff_mk_iff_extendSection t).1 ht x)).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.property] with y (hy : y ∈ U)
    simp [extendSectionByZero_of_mem _ hy]
  smul_mem' c s hs := by
    refine (contMDiff_mk_iff_extendSection _).2 fun x ↦ ?_
    refine (((contMDiff_mk_iff_extendSection s).1 hs x).const_smul_section
      (a := c)).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.property] with y (hy : y ∈ U)
    simp [extendSectionByZero_of_mem _ hy]

namespace holomorphicBundleSections

/-- Global sections of the holomorphic section sheaf are exactly the native analytic bundle
sections, with the same values in every original fibre. -/
def topEquivContMDiffSection :
    holomorphicBundleSections I F V ⊤ ≃ₗ[ℂ] Cₛ^ω⟮I; F, V⟯ where
  toFun s :=
    { toFun x := s.val ⟨x, trivial⟩
      contMDiff_toFun x := by
        apply (contMDiffAt_subtype_iff (U := ⊤) (x := ⟨x, trivial⟩)).mp
        exact s.property ⟨x, trivial⟩ }
  invFun s := ⟨fun x ↦ s x, s.contMDiff.comp contMDiff_subtypeVal⟩
  left_inv s := Subtype.ext (funext fun _ ↦ rfl)
  right_inv s := ContMDiffSection.ext fun _ ↦ rfl
  map_add' s t := ContMDiffSection.ext fun _ ↦ rfl
  map_smul' c s := ContMDiffSection.ext fun _ ↦ rfl

@[simp]
theorem topEquivContMDiffSection_apply (s : holomorphicBundleSections I F V ⊤) (x : X) :
    topEquivContMDiffSection I F V s x = s.val ⟨x, trivial⟩ := (rfl)

@[simp]
theorem topEquivContMDiffSection_symm_apply (s : Cₛ^ω⟮I; F, V⟯) (x : (⊤ : Opens X)) :
    ((topEquivContMDiffSection I F V).symm s).val x = s x := (rfl)

end holomorphicBundleSections

theorem mem_holomorphicBundleSections_iff {U : Opens X} {s : (x : U) → V x} :
    s ∈ holomorphicBundleSections I F V U ↔
      ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x)) :=
  Iff.rfl

/-- The sheaf of holomorphic sections of a vector bundle `V` over a complex manifold, as a sheaf
of complex vector spaces. Its sections over `U` are the sections of `V` over `U` whose bundled
map into the total space is complex analytic. -/
def holomorphicSectionSheaf : TopCat.Sheaf (ModuleCat.{max u v} ℂ) (TopCat.of X) where
  obj :=
    { obj := fun U ↦ ModuleCat.of ℂ (holomorphicBundleSections I F V (unop U))
      map := fun h ↦ ModuleCat.ofHom
        { toFun := (TopCat.subsheafToTypes (holomorphicSectionLocalPredicate I F V)).obj.map h
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    have : HasLimitsOfSize.{u, u} (ModuleCat.{max u v} ℂ) :=
      ModuleCat.hasLimitsOfSize.{u, u, max u v, 0}
    apply (Presheaf.isSheaf_iff_isSheaf_comp
      (Opens.grothendieckTopology (TopCat.of X)) _ (forget (ModuleCat.{max u v} ℂ))).2
    exact (TopCat.subsheafToTypes (holomorphicSectionLocalPredicate I F V)).property

namespace holomorphicSectionSheaf

/-- Sections of the sheaf are the holomorphic sections of `V` over the open set. -/
theorem obj_eq (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicSectionSheaf I F V).obj.obj U =
      ModuleCat.of ℂ (holomorphicBundleSections I F V (unop U)) := (rfl)

/-- The section of `V` underlying a section of the sheaf. -/
def toFun {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F V).obj.obj U) :
    (x : ↥(unop U)) → V x :=
  Subtype.val (p := (· ∈ holomorphicBundleSections I F V (unop U))) s

instance (U : (Opens (TopCat.of X))ᵒᵖ) :
    CoeFun ((holomorphicSectionSheaf I F V).obj.obj U) (fun _ ↦ (x : ↥(unop U)) → V x) where
  coe := toFun I F V

variable {I F V}

/-- Sections of the sheaf are equal if they agree at every point. -/
@[ext]
theorem ext {U : (Opens (TopCat.of X))ᵒᵖ} {s t : (holomorphicSectionSheaf I F V).obj.obj U}
    (h : ∀ x, s x = t x) : s = t :=
  Subtype.ext (funext h)

/-- The bundled map of a section of the sheaf into the total space is complex analytic. -/
theorem contMDiff {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F V).obj.obj U) :
    ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : ↥(unop U) ↦ TotalSpace.mk' F (x : X) (s x)) :=
  s.property

/-- A section of the sheaf over an open set, extended by zero, is complex analytic on that set. -/
theorem contMDiffOn_extendSectionByZero {U : Opens X}
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U)) :
    ContMDiffOn I (I.prod 𝓘(ℂ, F)) ω (fun x ↦ TotalSpace.mk' F x (extendSectionByZero ⇑s x)) U :=
  fun x hx ↦ ((contMDiff_mk_iff_extendSection _).1 (contMDiff s) ⟨x, hx⟩).contMDiffWithinAt

/-- A section of the sheaf over an open set of a complex manifold modelled on `E`, extended by zero,
is `C^n` on that set, for every `n`, as a section of the underlying real bundle. -/
theorem contMDiffOn_real_extendSectionByZero {n : ℕ∞ω} [ChartedSpace E X] {U : Opens X}
    (s : (holomorphicSectionSheaf 𝓘(ℂ, E) F V).obj.obj (op U)) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      (fun x ↦ TotalSpace.mk' F x (extendSectionByZero ⇑s x)) U := by
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    ((contMDiffOn_extendSectionByZero s).of_le le_top).restrictScalars ℝ

/-- Over a base without isolated points, two sections of the sheaf over an open set which agree on
a punctured neighbourhood of every point of the set are equal: at each point both values are limits
along the punctured neighbourhood (`Bundle.apply_eq_of_eventually_nhdsNE`). -/
theorem ext_nhdsNE [PerfectSpace X] {U : (Opens (TopCat.of X))ᵒᵖ}
    {s t : (holomorphicSectionSheaf I F V).obj.obj U}
    (h : ∀ x : ↥(unop U), ∀ᶠ y in 𝓝[≠] x, s y = t y) : s = t :=
  ext fun z ↦ by
    -- the open embedding of `U` carries punctured neighbourhoods to punctured neighbourhoods
    have hz : ∀ᶠ y in 𝓝[≠] (z : X), extendSectionByZero ⇑s y = extendSectionByZero ⇑t y := by
      rw [← (unop U).isOpen.isOpenEmbedding_subtypeVal.map_nhdsNE_eq, Filter.eventually_map]
      filter_upwards [h z] with y hy
      rw [extendSectionByZero_apply_coe, extendSectionByZero_apply_coe, hy]
    simpa only [extendSectionByZero_apply_coe] using Bundle.apply_eq_of_eventually_nhdsNE
      ((contMDiff_mk_iff_extendSection _).1 (contMDiff s) z).continuousAt
      ((contMDiff_mk_iff_extendSection _).1 (contMDiff t) z).continuousAt hz

/-- Over a base without isolated points, two sections of the sheaf over an open set that agree
off a point are equal. This is the sheaf analogue of `ContMDiffSection.eq_of_forall_ne`: as the
base is `T1`, the sections agree on a punctured neighbourhood of every point
(`TauCeti.holomorphicSectionSheaf.ext_nhdsNE`). -/
theorem eq_of_forall_ne [PerfectSpace X] {U : (Opens (TopCat.of X))ᵒᵖ}
    {s t : (holomorphicSectionSheaf I F V).obj.obj U} {x : X}
    (h : ∀ z : ↥(unop U), (z : X) ≠ x → s z = t z) : s = t := by
  have := I.t1Space X
  refine ext_nhdsNE fun z ↦ ?_
  filter_upwards [(tendsto_subtype_val_nhdsNE z).eventually
    ((Filter.eventually_cofinite_ne x).filter_mono (nhdsNE_le_cofinite _))] with y hy
  exact h y hy

/-- A section of `V` over `U` whose bundled map is complex analytic, as a section of the sheaf. -/
def ofContMDiff {U : Opens X} (s : (x : U) → V x)
    (hs : ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))) :
    (holomorphicSectionSheaf I F V).obj.obj (op U) :=
  ⟨s, hs⟩

@[simp]
theorem ofContMDiff_apply {U : Opens X} (s : (x : U) → V x)
    (hs : ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))) (x : U) :
    ofContMDiff s hs x = s x := (rfl)

/-- The underlying section of `ofContMDiff s hs` is `s`. -/
@[simp]
theorem coe_ofContMDiff {U : Opens X} (s : (x : U) → V x)
    (hs : ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))) :
    ⇑(ofContMDiff s hs) = s := (rfl)

@[simp]
theorem zero_apply {U : (Opens (TopCat.of X))ᵒᵖ} (x : ↥(unop U)) :
    (0 : (holomorphicSectionSheaf I F V).obj.obj U) x = 0 := (rfl)

@[simp]
theorem add_apply {U : (Opens (TopCat.of X))ᵒᵖ} (s t : (holomorphicSectionSheaf I F V).obj.obj U)
    (x : ↥(unop U)) : (s + t) x = s x + t x := (rfl)

@[simp]
theorem neg_apply {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F V).obj.obj U)
    (x : ↥(unop U)) : (-s) x = -s x := (rfl)

@[simp]
theorem sub_apply {U : (Opens (TopCat.of X))ᵒᵖ} (s t : (holomorphicSectionSheaf I F V).obj.obj U)
    (x : ↥(unop U)) : (s - t) x = s x - t x := (rfl)

@[simp]
theorem smul_apply {U : (Opens (TopCat.of X))ᵒᵖ} (c : ℂ)
    (s : (holomorphicSectionSheaf I F V).obj.obj U) (x : ↥(unop U)) : (c • s) x = c • s x := (rfl)

/-- Finite sums of holomorphic sections are evaluated pointwise. -/
@[simp]
theorem sum_apply {ι : Type*} {U : (Opens (TopCat.of X))ᵒᵖ} (t : Finset ι)
    (s : ι → (holomorphicSectionSheaf I F V).obj.obj U) (x : ↥(unop U)) :
    (∑ i ∈ t, s i) x = ∑ i ∈ t, s i x :=
  map_sum (M := (holomorphicSectionSheaf I F V).obj.obj U)
    { toFun := fun s ↦ s x
      map_zero' := zero_apply x
      map_add' := fun s t ↦ add_apply s t x : _ →+ V x } s t

/-- Restriction of sections of the sheaf restricts the underlying sections of `V`. -/
@[simp]
theorem map_apply {U W : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ W)
    (s : (holomorphicSectionSheaf I F V).obj.obj U) (x : ↥(unop W)) :
    (holomorphicSectionSheaf I F V).obj.map h s x = s (Opens.inclusion (leOfHom h.unop) x) :=
  (rfl)

/-- **Gluing.** Holomorphic sections over the members of a family of open sets that agree on all
overlaps glue to a unique holomorphic section over the union. -/
theorem existsUnique_gluing {ι : Type*} (U : ι → Opens X)
    (s : ∀ i, (holomorphicSectionSheaf I F V).obj.obj (op (U i)))
    (h : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j), s i ⟨x, hi⟩ = s j ⟨x, hj⟩) :
    ∃! t : (holomorphicSectionSheaf I F V).obj.obj (op (iSup U)),
      ∀ i (x : U i), t ⟨x, le_iSup U i x.property⟩ = s i x := by
  have : HasLimitsOfSize.{u, u} (ModuleCat.{max u v} ℂ) :=
    ModuleCat.hasLimitsOfSize.{u, u, max u v, 0}
  have hc : TopCat.Presheaf.IsCompatible (holomorphicSectionSheaf I F V).obj U s :=
    fun i j ↦ ext fun x ↦ h i j x.val _ _
  obtain ⟨t, ht, hu⟩ := (holomorphicSectionSheaf I F V).existsUnique_gluing U s hc
  refine ⟨t, fun i x ↦ congrArg (fun r ↦ toFun I F V r x) (ht i), fun t' ht' ↦ hu t' ?_⟩
  exact fun i ↦ ext fun x ↦ ht' i x

/-- **Gluing over a covered open set.** Holomorphic sections over the members of a family of open
sets that agree on all overlaps glue to a holomorphic section over any open set `W` covered by the
family, agreeing with each member of the family on its part of `W`. -/
theorem exists_gluing_of_le {ι : Type*} (U : ι → Opens X)
    (s : ∀ i, (holomorphicSectionSheaf I F V).obj.obj (op (U i)))
    (h : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j), s i ⟨x, hi⟩ = s j ⟨x, hj⟩)
    {W : Opens X} (hW : W ≤ iSup U) :
    ∃ t : (holomorphicSectionSheaf I F V).obj.obj (op W),
      ∀ i (x : X) (hxW : x ∈ W) (hx : x ∈ U i), t ⟨x, hxW⟩ = s i ⟨x, hx⟩ := by
  obtain ⟨t, ht, -⟩ := existsUnique_gluing U s h
  exact ⟨(holomorphicSectionSheaf I F V).obj.map (homOfLE hW).op t, fun i x _ hx ↦
    (map_apply _ t _).trans (ht i ⟨x, hx⟩)⟩

variable (I F V) in
/-- Evaluation of holomorphic sections of `V` over an open set `U` at a point `x ∈ U`, as a linear
map to the fibre `V x`. -/
def sectionEval (U : Opens X) (x : X) (hx : x ∈ U) :
    (holomorphicSectionSheaf I F V).obj.obj (op U) →ₗ[ℂ] V x where
  toFun s := s ⟨x, hx⟩
  map_add' _ _ := add_apply _ _ _
  map_smul' _ _ := smul_apply _ _ _

@[simp]
theorem sectionEval_apply (U : Opens X) (x : X) (hx : x ∈ U)
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U)) :
    sectionEval I F V U x hx s = s ⟨x, hx⟩ := (rfl)

section LocalCoordinates

variable [ContMDiffVectorBundle ω F V I]
  (τ : Trivialization F (π F V)) [τ.IsLinear ℂ] (q : F ≃L[ℂ] ℂ)
  (hτa : τ.toOpenPartialHomeomorph ∈
    (contMDiffFiberwiseLinear X F I ω).maximalAtlas (TotalSpace F V))
  {U U' : Opens X}

/-- A holomorphic trivialization and a scalar model coordinate identify native holomorphic
bundle sections with native holomorphic functions on an open inside the frame's base set.
This is an equivalence of holomorphic sections, with no integrability assertion. -/
def _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv
    (hτ : (U : Set X) ⊆ τ.baseSet) :
    (holomorphicSectionSheaf I F V).obj.obj (op U) ≃ₗ[ℂ]
      (holomorphicStructureSheafModules I X).obj.obj (op U) where
  toFun s := holomorphicStructureSheafModules.ofContMDiff
    (fun x : U ↦ q (τ.continuousLinearMapAt ℂ x (s x))) (by
      have hc := fun x : U ↦ ((τ.contMDiffAt_iff_of_mem_maximalAtlas hτa
        (f := fun x : U ↦ TotalSpace.mk' F (x : X) (s x))
        ((τ.mem_source).2 (hτ x.property))).1 ((contMDiff s) x)).2
      refine (q.contDiff.contMDiff.comp hc).congr fun x ↦ ?_
      simp only [Function.comp_apply]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ τ (hτ x.property)])
  invFun f := ofContMDiff (fun x : U ↦ τ.symmL ℂ x (q.symm (f x))) (by
    intro x
    refine (τ.contMDiffAt_iff_of_mem_maximalAtlas hτa
      ((τ.mem_source).2 (hτ x.property))).2 ⟨contMDiff_subtypeVal x, ?_⟩
    refine ((q.symm.contDiff.contMDiff).contMDiffAt.comp x
      ((holomorphicStructureSheafModules.contMDiff f) x)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      simp only [Function.comp_apply]
      rw [τ.symmL_apply (hτ y.property), τ.apply_mk_symm (hτ y.property)])
  left_inv s := by
    apply Subtype.ext
    funext x
    simp only [toFun, ofContMDiff, holomorphicStructureSheafModules.ofContMDiff_apply,
      q.symm_apply_apply, τ.symmL_continuousLinearMapAt (hτ x.property)]
  right_inv f := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp only [toFun, ofContMDiff, holomorphicStructureSheafModules.ofContMDiff_apply,
      τ.continuousLinearMapAt_symmL (hτ x.property), q.apply_symm_apply]
  map_add' s t := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp only [holomorphicStructureSheafModules.ofContMDiff_apply,
      holomorphicStructureSheafModules.add_apply, add_apply, map_add]
  map_smul' c s := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp only [holomorphicStructureSheafModules.ofContMDiff_apply,
      holomorphicStructureSheafModules.smul_apply, smul_apply, map_smul, RingHom.id_apply]

/-- Evaluation of a holomorphic section in a scalar frame coordinate. -/
@[simp]
theorem _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv_apply
    (hτ : (U : Set X) ⊆ τ.baseSet)
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U)) (x : U) :
    τ.holomorphicSectionLinearEquiv q hτa hτ s x = q (τ.continuousLinearMapAt ℂ x (s x)) := by
  exact holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

/-- Evaluation of a holomorphic function as a section in its actual frame. -/
@[simp]
theorem _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv_symm_apply
    (hτ : (U : Set X) ⊆ τ.baseSet)
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U)) (x : U) :
    toFun I F V ((τ.holomorphicSectionLinearEquiv q hτa hτ).symm f) x =
      τ.symmL ℂ x (q.symm (f x)) := by rfl

/-- The local scalar coordinate of a native section commutes with native restriction. -/
theorem _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv_restrict
    (hτ : (U : Set X) ⊆ τ.baseSet) (h : U' ≤ U)
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U)) :
    τ.holomorphicSectionLinearEquiv q hτa ((SetLike.coe_subset_coe.2 h).trans hτ)
        ((holomorphicSectionSheaf I F V).obj.map (homOfLE h).op s) =
      (holomorphicStructureSheafModules I X).obj.map (homOfLE h).op
        (τ.holomorphicSectionLinearEquiv q hτa hτ s) := by
  apply holomorphicStructureSheafModules.ext
  intro x
  rw [holomorphicStructureSheafModules.map_apply,
    Trivialization.holomorphicSectionLinearEquiv_apply,
    Trivialization.holomorphicSectionLinearEquiv_apply, map_apply]

end LocalCoordinates

/-- In a holomorphic frame, sections over any open in the frame domain take every value in
each fibre. -/
theorem _root_.Bundle.Trivialization.sectionEval_surjective [ContMDiffVectorBundle ω F V I]
    (τ : Trivialization F (π F V)) [MemTrivializationAtlas τ] {U : Opens X}
    (hU : (U : Set X) ⊆ τ.baseSet) (p : X) (hp : p ∈ U) :
    Function.Surjective (sectionEval I F V U p hp) := by
  intro v
  let c := (τ ⟨p, v⟩).2
  refine ⟨ofContMDiff (fun y ↦ τ.symm y c) ?_, ?_⟩
  · intro y
    rw [contMDiffAt_mk_subtype_iff _ (fun z ↦ τ.symm z c) (fun _ ↦ rfl)]
    rw [τ.contMDiffAt_section_iff (hU y.property)]
    refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [τ.open_baseSet.mem_nhds (hU y.property)] with z hz
    rw [τ.apply_mk_symm hz]
  · -- `rw` cannot see through the carrier `obj (op U)` to apply `ofContMDiff_apply`.
    rw [sectionEval_apply]
    exact (ofContMDiff_apply _ _ _).trans (τ.symm_apply_apply_mk (hU hp) v)

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {V₁ : X → Type v} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {V₂ : X → Type v} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]

/-- Two morphisms between sheaves of holomorphic sections are equal if they agree on the values
of all sections. -/
theorem hom_ext {f g : holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₂ V₂}
    (h : ∀ (U : (Opens (TopCat.of X))ᵒᵖ) (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U) (x),
      f.hom.app U s x = g.hom.app U s x) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact ext (h U s)

/-- The identity of a sheaf of holomorphic sections does not change the values of a section. -/
@[simp]
theorem id_hom_app_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U) (x : ↥(unop U)) :
    (𝟙 (holomorphicSectionSheaf I F₁ V₁) :
      holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₁ V₁).hom.app U s x = s x :=
  (rfl)

/-- A composite of morphisms between sheaves of holomorphic sections acts on sections by
composition. -/
@[simp]
theorem comp_hom_app_apply {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    {V₃ : X → Type v} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, TopologicalSpace (V₃ x)]
    [FiberBundle F₃ V₃] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℂ (V₃ x)] [VectorBundle ℂ F₃ V₃]
    (f : holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₂ V₂)
    (g : holomorphicSectionSheaf I F₂ V₂ ⟶ holomorphicSectionSheaf I F₃ V₃)
    {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U)
    (x : ↥(unop U)) :
    (f ≫ g).hom.app U s x = g.hom.app U (f.hom.app U s) x :=
  (rfl)

/-- The zero morphism between sheaves of holomorphic sections sends every section to the zero
section. -/
-- Not simp: simp already proves it, through `Limits.zero_app` and `zero_apply`.
theorem zero_hom_app_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U) (x : ↥(unop U)) :
    (0 : holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₂ V₂).hom.app U s x = 0 :=
  (rfl)

/-- A sum of two morphisms between sheaves of holomorphic sections acts on the values of a
section as the sum of the values. -/
-- Not simp: simp already proves it, through `Sheaf.Hom.add_app` and `add_apply`.
theorem add_hom_app_apply (f g : holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₂ V₂)
    {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U)
    (x : ↥(unop U)) :
    (f + g).hom.app U s x = f.hom.app U s x + g.hom.app U s x :=
  (rfl)

/-- A finite sum of morphisms between sheaves of holomorphic sections acts on the values of a
section as the sum of the values. -/
@[simp]
theorem sum_hom_app_apply {ι : Type*} (t : Finset ι)
    (f : ι → (holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₂ V₂))
    {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U)
    (x : ↥(unop U)) :
    (∑ i ∈ t, f i).hom.app U s x = ∑ i ∈ t, (f i).hom.app U s x :=
  map_sum ({ toFun := fun g ↦ g.hom.app U s x
             map_zero' := zero_hom_app_apply s x
             map_add' := fun f g ↦ add_hom_app_apply f g s x } :
    (holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₂ V₂) →+ V₂ x) f t

/-- A fibrewise linear map `φ : V₁ x → V₂ x` whose total-space map is complex analytic induces a
morphism of sheaves of holomorphic sections, by `s ↦ (x ↦ φ x (s x))`. -/
def homOfLinearMap (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd))) :
    holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I F₂ V₂ where
  hom.app _ := ModuleCat.ofHom
    { toFun := fun s ↦ ⟨fun x ↦ φ x (s.val x), hφ.comp s.property⟩
      map_add' := fun s t ↦ Subtype.ext <| funext fun x ↦ map_add (φ x) (s.val x) (t.val x)
      map_smul' := fun c s ↦ Subtype.ext <| funext fun x ↦ map_smul (φ x) c (s.val x) }
  hom.naturality _ _ _ := rfl

@[simp]
theorem homOfLinearMap_app_apply (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U)
    (x : ↥(unop U)) :
    (homOfLinearMap φ hφ).hom.app U s x = φ x (s x) := (rfl)

/-- The fibrewise identity induces the identity of the sheaf of holomorphic sections. -/
@[simp]
theorem homOfLinearMap_id
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₁ v.proj (LinearMap.id (R := ℂ) v.snd))) :
    homOfLinearMap (fun _ ↦ LinearMap.id) hφ = 𝟙 (holomorphicSectionSheaf I F₁ V₁) :=
  hom_ext fun _ _ _ ↦ rfl

/-- Fibrewise composition of linear maps induces composition of sheaf morphisms. -/
@[reassoc (attr := simp)]
theorem homOfLinearMap_comp {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    {V₃ : X → Type v} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, TopologicalSpace (V₃ x)]
    [FiberBundle F₃ V₃] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℂ (V₃ x)] [VectorBundle ℂ F₃ V₃]
    (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (ψ : ∀ x, V₂ x →ₗ[ℂ] V₃ x)
    (hψ : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₃)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₃ v.proj (ψ v.proj v.snd))) :
    homOfLinearMap φ hφ ≫ homOfLinearMap ψ hψ =
      homOfLinearMap (fun x ↦ ψ x ∘ₗ φ x) (hψ.comp hφ) :=
  hom_ext fun _ _ _ ↦ rfl

/-- An isomorphism of holomorphic vector bundles, given as fibrewise linear isomorphisms whose
total-space maps in both directions are complex analytic, induces an isomorphism of the sheaves
of holomorphic sections. -/
def isoOfLinearEquiv (φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (hφ' : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd))) :
    holomorphicSectionSheaf I F₁ V₁ ≅ holomorphicSectionSheaf I F₂ V₂ where
  hom := homOfLinearMap (fun x ↦ (φ x).toLinearMap) hφ
  inv := homOfLinearMap (fun x ↦ (φ x).symm.toLinearMap) hφ'
  hom_inv_id := hom_ext fun _ _ x ↦ (φ x).symm_apply_apply _
  inv_hom_id := hom_ext fun _ _ x ↦ (φ x).apply_symm_apply _

@[simp]
theorem isoOfLinearEquiv_hom_app_apply (φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (hφ' : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd)))
    {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U)
    (x : ↥(unop U)) :
    (isoOfLinearEquiv φ hφ hφ').hom.hom.app U s x = φ x (s x) := (rfl)

@[simp]
theorem isoOfLinearEquiv_inv_app_apply (φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (hφ' : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd)))
    {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F₂ V₂).obj.obj U)
    (x : ↥(unop U)) :
    (isoOfLinearEquiv φ hφ hφ').inv.hom.app U s x = (φ x).symm (s x) := (rfl)

/-- If the sections of `V₁` over `U` take every value at `x`, and a fibrewise linear map
`φ : V₁ → V₂` with analytic total-space map is onto at `x`, then the sections of `V₂` over `U`
take every value at `x`. -/
theorem sectionEval_surjective_of_homOfLinearMap (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    {U : Opens X} {x : X} (hx : x ∈ U) (hφx : Function.Surjective (φ x))
    (h : Function.Surjective (sectionEval I F₁ V₁ U x hx)) :
    Function.Surjective (sectionEval I F₂ V₂ U x hx) := by
  intro w
  obtain ⟨v, rfl⟩ := hφx w
  obtain ⟨s, rfl⟩ := h v
  exact ⟨(homOfLinearMap φ hφ).hom.app (op U) s, homOfLinearMap_app_apply φ hφ s ⟨x, hx⟩⟩

/-- Isomorphic holomorphic vector bundles have sections taking every value at the same points. -/
theorem sectionEval_surjective_iff_of_linearEquiv (φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (hφ' : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd)))
    {U : Opens X} {x : X} (hx : x ∈ U) :
    Function.Surjective (sectionEval I F₁ V₁ U x hx) ↔
      Function.Surjective (sectionEval I F₂ V₂ U x hx) :=
  ⟨sectionEval_surjective_of_homOfLinearMap (fun x ↦ (φ x).toLinearMap) hφ hx (φ x).surjective,
    sectionEval_surjective_of_homOfLinearMap (fun x ↦ (φ x).symm.toLinearMap) hφ' hx
      (φ x).symm.surjective⟩

/-! ### Multiplication by holomorphic functions -/

section HolomorphicSMul

-- The ring of holomorphic functions on an open subset of `X` is in the universe of `ℂ`, so that `X`
-- is in `Type`.
variable {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {V : X → Type v} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

/-- Holomorphic functions on `U` multiply the holomorphic sections of `V` over `U` pointwise. -/
instance instSMulHolomorphic {U : (Opens (TopCat.of X))ᵒᵖ} :
    SMul ((holomorphicStructureSheaf I X).obj.obj U)
      ((holomorphicSectionSheaf I F V).obj.obj U) where
  smul f s := ofContMDiff (fun x ↦ f x • s x) <| (contMDiff_mk_iff_extendSection _).2 fun x ↦ by
    refine (((holomorphicStructureSheaf.contMDiffAt_extend f x).smul_section
      ((contMDiff_mk_iff_extendSection _).1 (contMDiff s) x))).congr_of_eventuallyEq ?_
    filter_upwards [(unop U).isOpen.mem_nhds x.property] with y (hy : y ∈ unop U)
    have hf := holomorphicStructureSheaf.extend_apply f ⟨y, hy⟩
    simp [extendSectionByZero_of_mem _ hy, ← hf]

/-- A holomorphic function multiplies the values of a holomorphic section. -/
@[simp]
theorem holomorphic_smul_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheaf I X).obj.obj U) (s : (holomorphicSectionSheaf I F V).obj.obj U)
    (x : ↥(unop U)) : (f • s) x = f x • s x :=
  ofContMDiff_apply _ _ x

/-- The holomorphic sections of `V` over `U` are a module over the holomorphic functions on `U`. -/
instance instModuleHolomorphic {U : (Opens (TopCat.of X))ᵒᵖ} :
    Module ((holomorphicStructureSheaf I X).obj.obj U)
      ((holomorphicSectionSheaf I F V).obj.obj U) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_smul]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_smul]
  zero_smul _ := ext fun _ ↦ by simp

/-- Multiplication by a constant is multiplication by the constant holomorphic function. -/
instance instIsScalarTowerHolomorphic {U : (Opens (TopCat.of X))ᵒᵖ} :
    IsScalarTower ℂ ((holomorphicStructureSheaf I X).obj.obj U)
      ((holomorphicSectionSheaf I F V).obj.obj U) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [mul_smul]

/-- Restriction of sections is semilinear for restriction of holomorphic functions. -/
theorem map_holomorphic_smul {U W : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ W)
    (f : (holomorphicStructureSheaf I X).obj.obj U)
    (s : (holomorphicSectionSheaf I F V).obj.obj U) :
    (holomorphicSectionSheaf I F V).obj.map h (f • s) =
      (holomorphicStructureSheaf I X).obj.map h f • (holomorphicSectionSheaf I F V).obj.map h s :=
  ext fun x ↦ by
    rw [map_apply, holomorphic_smul_apply, holomorphic_smul_apply, map_apply,
      holomorphicStructureSheaf.map_apply]

/-- The morphism of sheaves induced by a fibrewise linear map is linear over the holomorphic
functions. -/
theorem homOfLinearMap_app_holomorphic_smul
    {V₁ : X → Type v} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
    {V₂ : X → Type v} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]
    (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    {U : (Opens (TopCat.of X))ᵒᵖ} (f : (holomorphicStructureSheaf I X).obj.obj U)
    (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U) :
    (homOfLinearMap φ hφ).hom.app U (f • s) = f • (homOfLinearMap φ hφ).hom.app U s :=
  ext fun x ↦ by simp

end HolomorphicSMul

/-! ### The trivial line bundle -/

section Trivial

/-- The holomorphic sections of the trivial line bundle over `U` are the holomorphic functions on
`U`. -/
private def trivialSectionsEquiv (U : Opens X) :
    (holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.obj (op U) ≃ₗ[ℂ]
      (holomorphicStructureSheafModules I X).obj.obj (op U) where
  toFun s := holomorphicStructureSheafModules.ofContMDiff (fun x ↦ s x)
    (Trivial.contMDiff_mk_iff.1 (contMDiff s)).2
  invFun f := ofContMDiff (fun x ↦ f x)
    (Trivial.contMDiff_mk_iff.2
      ⟨contMDiff_subtypeVal, holomorphicStructureSheafModules.contMDiff f⟩)
  map_add' _ _ := holomorphicStructureSheafModules.ext fun _ ↦ by simp
  map_smul' _ _ := holomorphicStructureSheafModules.ext fun _ ↦ by simp
  left_inv _ := ext fun _ ↦ by simp
  right_inv _ := holomorphicStructureSheafModules.ext fun _ ↦ by simp

variable (I X) in
/-- The sheaf of holomorphic sections of the trivial line bundle `X × ℂ` is the holomorphic
structure sheaf, as a sheaf of complex vector spaces. -/
def trivialIso :
    holomorphicSectionSheaf I ℂ (Trivial X ℂ) ≅ holomorphicStructureSheafModules I X :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U ↦ (trivialSectionsEquiv U.unop).toModuleIso) fun {U W} h ↦ by
      induction U using Opposite.rec
      induction W using Opposite.rec
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      refine holomorphicStructureSheafModules.ext fun x ↦ ?_
      -- Erase the sheaf-to-presheaf and `ModuleCat` compositions, so that the evaluation lemmas
      -- of both sheaves apply.
      change trivialSectionsEquiv _ ((holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.map h s) x =
        (holomorphicStructureSheafModules I X).obj.map h (trivialSectionsEquiv _ s) x
      simp [trivialSectionsEquiv]

-- Through the unexposed coercion of the structure sheaf, simp uses this lemma when it is given
-- its arguments, as in simp only [trivialIso_hom_app_apply s x].
/-- The isomorphism with the structure sheaf does not change the values of sections. -/
@[simp]
theorem trivialIso_hom_app_apply {U : Opens X}
    (s : (holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.obj (op U)) (x : U) :
    (no_index (ConcreteCategory.hom ((trivialIso I X).hom.hom.app (op U)) s)) x = s x :=
  holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

-- Index past the unexposed section carriers, so that simp applies the lemma.
/-- The inverse of the isomorphism with the structure sheaf does not change the values of
sections. -/
@[simp]
theorem trivialIso_inv_app_apply {U : Opens X}
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U)) (x : U) :
    (no_index (ConcreteCategory.hom ((trivialIso I X).inv.hom.app (op U)) f)) x = f x := (rfl)

end Trivial

/-! ### Direct sums -/

section Prod

variable (I F₁ V₁ F₂ V₂)

/-- The projection of the sheaf of sections of a direct sum `V₁ ×ᵇ V₂` onto the first sheaf. -/
def prodFst : holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂) ⟶ holomorphicSectionSheaf I F₁ V₁ :=
  homOfLinearMap (fun x ↦ LinearMap.fst ℂ (V₁ x) (V₂ x)) Bundle.Prod.contMDiff_fst

/-- The projection of the sheaf of sections of a direct sum `V₁ ×ᵇ V₂` onto the second sheaf. -/
def prodSnd : holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂) ⟶ holomorphicSectionSheaf I F₂ V₂ :=
  homOfLinearMap (fun x ↦ LinearMap.snd ℂ (V₁ x) (V₂ x)) Bundle.Prod.contMDiff_snd

/-- The inclusion of the first sheaf into the sheaf of sections of a direct sum `V₁ ×ᵇ V₂`. -/
def prodInl : holomorphicSectionSheaf I F₁ V₁ ⟶ holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂) :=
  homOfLinearMap (fun x ↦ LinearMap.inl ℂ (V₁ x) (V₂ x)) Bundle.Prod.contMDiff_inl

/-- The inclusion of the second sheaf into the sheaf of sections of a direct sum `V₁ ×ᵇ V₂`. -/
def prodInr : holomorphicSectionSheaf I F₂ V₂ ⟶ holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂) :=
  homOfLinearMap (fun x ↦ LinearMap.inr ℂ (V₁ x) (V₂ x)) Bundle.Prod.contMDiff_inr

variable {I F₁ V₁ F₂ V₂}

@[simp]
theorem prodFst_app_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (s : (holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂)).obj.obj U) (x : ↥(unop U)) :
    (prodFst I F₁ V₁ F₂ V₂).hom.app U s x = (s x).1 := (rfl)

@[simp]
theorem prodSnd_app_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (s : (holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂)).obj.obj U) (x : ↥(unop U)) :
    (prodSnd I F₁ V₁ F₂ V₂).hom.app U s x = (s x).2 := (rfl)

@[simp]
theorem prodInl_app_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (s : (holomorphicSectionSheaf I F₁ V₁).obj.obj U) (x : ↥(unop U)) :
    (prodInl I F₁ V₁ F₂ V₂).hom.app U s x = (s x, 0) := (rfl)

@[simp]
theorem prodInr_app_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (s : (holomorphicSectionSheaf I F₂ V₂).obj.obj U) (x : ↥(unop U)) :
    (prodInr I F₁ V₁ F₂ V₂).hom.app U s x = (0, s x) := (rfl)

@[reassoc (attr := simp)]
theorem prodInl_prodFst : prodInl I F₁ V₁ F₂ V₂ ≫ prodFst I F₁ V₁ F₂ V₂ = 𝟙 _ :=
  hom_ext fun _ _ _ ↦ rfl

@[reassoc (attr := simp)]
theorem prodInl_prodSnd : prodInl I F₁ V₁ F₂ V₂ ≫ prodSnd I F₁ V₁ F₂ V₂ = 0 :=
  hom_ext fun _ _ _ ↦ rfl

@[reassoc (attr := simp)]
theorem prodInr_prodFst : prodInr I F₁ V₁ F₂ V₂ ≫ prodFst I F₁ V₁ F₂ V₂ = 0 :=
  hom_ext fun _ _ _ ↦ rfl

@[reassoc (attr := simp)]
theorem prodInr_prodSnd : prodInr I F₁ V₁ F₂ V₂ ≫ prodSnd I F₁ V₁ F₂ V₂ = 𝟙 _ :=
  hom_ext fun _ _ _ ↦ rfl

/-- The projections and inclusions of a direct sum add up to the identity of the sheaf of
sections of the direct sum. -/
theorem prodFst_prodInl_add_prodSnd_prodInr :
    prodFst I F₁ V₁ F₂ V₂ ≫ prodInl I F₁ V₁ F₂ V₂ + prodSnd I F₁ V₁ F₂ V₂ ≫ prodInr I F₁ V₁ F₂ V₂ =
      𝟙 _ :=
  hom_ext fun _ _ _ ↦ Prod.ext (add_zero _) (zero_add _)

variable (I F₁ V₁ F₂ V₂) in
/-- The sheaf of holomorphic sections of a direct sum `V₁ ×ᵇ V₂`, with the morphisms induced by
the fibrewise projections and inclusions, as a bicone over the two sheaves of sections. -/
-- Exposed so that the cone point is visibly the sheaf of the direct sum: otherwise the legs
-- cannot be stated as `prodFst`, `prodSnd`, `prodInl` and `prodInr` in the simp lemmas.
@[expose, simps]
def prodBicone :
    BinaryBicone (holomorphicSectionSheaf I F₁ V₁) (holomorphicSectionSheaf I F₂ V₂) where
  pt := holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂)
  fst := prodFst I F₁ V₁ F₂ V₂
  snd := prodSnd I F₁ V₁ F₂ V₂
  inl := prodInl I F₁ V₁ F₂ V₂
  inr := prodInr I F₁ V₁ F₂ V₂
  inl_fst := prodInl_prodFst
  inl_snd := prodInl_prodSnd
  inr_fst := prodInr_prodFst
  inr_snd := prodInr_prodSnd

variable (I F₁ V₁ F₂ V₂) in
/-- The sheaf of holomorphic sections of a direct sum `V₁ ×ᵇ V₂` is the biproduct of the two
sheaves of holomorphic sections. -/
def prodBiconeIsBilimit : (prodBicone I F₁ V₁ F₂ V₂).IsBilimit :=
  isBinaryBilimitOfTotal _ prodFst_prodInl_add_prodSnd_prodInr

/-- The two sheaves of holomorphic sections have a biproduct, the sheaf of holomorphic sections
of the direct sum. -/
instance hasBinaryBiproduct :
    HasBinaryBiproduct (holomorphicSectionSheaf I F₁ V₁) (holomorphicSectionSheaf I F₂ V₂) :=
  HasBinaryBiproduct.mk ⟨_, prodBiconeIsBilimit I F₁ V₁ F₂ V₂⟩

variable (I F₁ V₁ F₂ V₂) in
/-- The sheaf of holomorphic sections of a direct sum `V₁ ×ᵇ V₂` is isomorphic to the biproduct
`⊞` of the two sheaves of holomorphic sections. -/
def prodIso :
    holomorphicSectionSheaf I (F₁ × F₂) (V₁ ×ᵇ V₂) ≅
      holomorphicSectionSheaf I F₁ V₁ ⊞ holomorphicSectionSheaf I F₂ V₂ :=
  biprod.uniqueUpToIso _ _ (prodBiconeIsBilimit I F₁ V₁ F₂ V₂)

/-- The isomorphism with the biproduct is given by the two projections. -/
@[simp]
theorem prodIso_hom :
    (prodIso I F₁ V₁ F₂ V₂).hom = biprod.lift (prodFst I F₁ V₁ F₂ V₂) (prodSnd I F₁ V₁ F₂ V₂) :=
  (rfl)

/-- The inverse of the isomorphism with the biproduct is given by the two inclusions. -/
@[simp]
theorem prodIso_inv :
    (prodIso I F₁ V₁ F₂ V₂).inv = biprod.desc (prodInl I F₁ V₁ F₂ V₂) (prodInr I F₁ V₁ F₂ V₂) :=
  (rfl)

end Prod

end holomorphicSectionSheaf

end TauCeti
