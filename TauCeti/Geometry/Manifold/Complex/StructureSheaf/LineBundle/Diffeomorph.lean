/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.Sheaves.Cech.Pushforward

/-!
# Holomorphic sections and their cohomology under a biholomorphism of the base

Let `φ : Y ≃ X` be a biholomorphism of complex manifolds and `V` a holomorphic vector bundle on
`X`. Pulling back along `φ` identifies the holomorphic sections of `V` over an open set `U ⊆ X`
with the holomorphic sections of the pullback bundle `φ* V` over `φ⁻¹ U`, by `s ↦ s ∘ φ`
(`TauCeti.holomorphicSectionSheaf.pullbackSectionsEquiv`): a section is holomorphic at `φ y`
exactly when its pullback is holomorphic at `y`, since `φ` is a local biholomorphism
(`IsLocalDiffeomorphAt.contMDiffAt_section_iff_pullback`). These identifications commute with
restriction, so the sheaf of holomorphic sections of `V` is the direct image along `φ` of the sheaf
of holomorphic sections of `φ* V` (`TauCeti.holomorphicSectionSheaf.pushforwardIso`).

Two consequences transport statements proved on one model of a complex manifold to another:

* the first Čech cohomology of `V` vanishes when that of `φ* V` does, because degree one Čech
  cohomology vanishes for a direct image (`TauCeti.Topology.isZero_cechCohomology_one_pushforward`)
  (`TauCeti.holomorphicSectionCechCohomology.isZero_one_of_pullback`);
* the global holomorphic sections of `V` take every value at `φ y` exactly when those of `φ* V`
  take every value at `y` (`TauCeti.holomorphicSectionSheaf.sectionEval_surjective_pullback_iff`).

The file also records that bundles isomorphic through a holomorphic family of fibrewise linear
isomorphisms have isomorphic cohomology
(`TauCeti.holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv`).

For instance, Tau Ceti states the vanishing `H¹(ℂℙ¹, ℓ* TℂPⁿ) = 0` along lines on the
projectivization `ℙ ℂ (Fin 2 → ℂ)`, while the components of a genus-zero stable map are Riemann
spheres `OnePoint ℂ`, or any complex manifold biholomorphic to them; this file moves such
statements between the models.

## Main definitions

* `TauCeti.holomorphicSectionSheaf.pullbackSectionsEquiv`: holomorphic sections of `V` over `U`
  are holomorphic sections of `φ* V` over `φ⁻¹ U`.
* `TauCeti.holomorphicSectionSheaf.pushforwardIso`: the sheaf of holomorphic sections of `V` is the
  direct image along `φ` of the sheaf of holomorphic sections of `φ* V`.

## Main results

* `TauCeti.holomorphicSectionCechCohomology.isZero_one_of_pullback`: `H¹(Y, φ* V) = 0` implies
  `H¹(X, V) = 0`.
* `TauCeti.holomorphicSectionSheaf.sectionEval_surjective_pullback_iff`: global generation of `V`
  at `φ y` is global generation of `φ* V` at `y`.
* `TauCeti.holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv`: isomorphic
  holomorphic vector bundles have isomorphic Čech cohomology.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§12, 29.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  (φ : Y ≃ₘ^ω⟮J, I⟯ X)

namespace holomorphicSectionSheaf

/-- Extension by zero of a section of `V` over an open set. -/
private def extendSection {Z : Type*} {W : Z → Type*} [∀ z, Zero (W z)] {U : Set Z}
    (s : (z : U) → W z) (z : Z) : W z :=
  open Classical in if h : z ∈ U then s ⟨z, h⟩ else 0

omit [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
private theorem extendSection_of_mem {U : Set X} (s : (x : U) → V x) {x : X} (hx : x ∈ U) :
    extendSection s x = s ⟨x, hx⟩ := by
  simp [extendSection, hx]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- A section over an open set `U` is holomorphic exactly when its extension by zero is
holomorphic at every point of `U`. -/
private theorem contMDiff_mk_iff {U : Opens X} (s : (x : U) → V x) :
    ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x)) ↔
      ∀ x ∈ U, ContMDiffAt I (I.prod 𝓘(ℂ, F)) ω
        (fun y : X ↦ TotalSpace.mk' F y (extendSection s y)) x := by
  have hs : (fun x : U ↦ TotalSpace.mk' F (x : X) (s x)) =
      fun x : U ↦ TotalSpace.mk' F (x : X) (extendSection s x) :=
    funext fun x ↦ by rw [extendSection_of_mem s x.property]; rfl
  rw [hs, Subtype.forall']
  exact forall_congr' fun x ↦
    contMDiffAt_subtype_iff (f := fun y : X ↦ TotalSpace.mk' F y (extendSection s y))

/-- The pullback `y ↦ s (φ y)` of a section `s` of `V` over `U`, as a section of `φ* V` over
`φ⁻¹ U`. -/
private def pullbackSection {U : Opens X} (s : (x : U) → V x) :
    (y : (Opens.map (TopCat.ofHom ⟨φ, φ.continuous⟩)).obj U) →
      ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V) y :=
  fun y ↦ s ⟨φ y, y.property⟩

/-- The section of `V` over `U` whose pullback is a given section `t` of `φ* V` over `φ⁻¹ U`: its
value at `x` is the value of `t` at `φ⁻¹ x`, transported along `φ (φ⁻¹ x) = x`. -/
private def pushSection {U : Opens X}
    (t : (y : (Opens.map (TopCat.ofHom ⟨φ, φ.continuous⟩)).obj U) →
      ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V) y) :
    (x : U) → V x :=
  fun x ↦ cast (congrArg V (φ.apply_symm_apply x))
    (t ⟨φ.symm x, show φ (φ.symm x) ∈ U by rw [φ.apply_symm_apply]; exact x.property⟩)

omit [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
private theorem pushSection_apply {U : Opens X}
    (t : (y : (Opens.map (TopCat.ofHom ⟨φ, φ.continuous⟩)).obj U) →
      ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V) y) (y : Y)
    (hy : φ y ∈ U) : pushSection φ t ⟨φ y, hy⟩ = t ⟨y, hy⟩ := by
  -- The value is read at `φ⁻¹ (φ y)`, which is `y`; once the two points are identified the
  -- transport is along a reflexive equation.
  have key : ∀ (y' : Y) (h : y' = y) (h₁ : φ y' ∈ U),
      cast (congrArg V (congrArg φ h)) (t ⟨y', h₁⟩) = t ⟨y, hy⟩ := by
    rintro _ rfl _
    rfl
  exact key _ (φ.symm_apply_apply y) _

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- A section of `V` over `U` is holomorphic at `φ y` exactly when its pullback, a section of
`φ* V`, is holomorphic at `y`, through the extensions by zero. -/
private theorem contMDiffAt_extendSection_iff {U : Opens X}
    (s : (x : U) → V x) (y : Y) :
    ContMDiffAt I (I.prod 𝓘(ℂ, F)) ω (fun x : X ↦ TotalSpace.mk' F x (extendSection s x)) (φ y) ↔
      ContMDiffAt J (J.prod 𝓘(ℂ, F)) ω
        (fun y : Y ↦ (TotalSpace.mk' F y (extendSection (pullbackSection φ s) y) :
          TotalSpace F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V))) y := by
  have : ∀ x, Nonempty (V x) := fun _ ↦ ⟨0⟩
  exact (φ.isLocalDiffeomorph y).contMDiffAt_section_iff_pullback
    (f := (φ : C^ω⟮J, Y; I, X⟯)) le_rfl

private theorem toFun_ofContMDiff {U : Opens X} (s : (x : U) → V x)
    (hs : ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))) :
    toFun I F V (ofContMDiff s hs) = s :=
  funext (ofContMDiff_apply s hs)

/-- **Holomorphic sections under a biholomorphism of the base.** For a biholomorphism
`φ : Y ≃ X`, pulling back by `s ↦ s ∘ φ` identifies the holomorphic sections of `V` over an open
set `U ⊆ X` with the holomorphic sections of the pullback bundle `φ* V` over `φ⁻¹ U`. -/
def pullbackSectionsEquiv (U : Opens X) :
    (holomorphicSectionSheaf I F V).obj.obj (op U) ≃ₗ[ℂ]
      (holomorphicSectionSheaf J F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V)).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨φ, φ.continuous⟩)).obj U)) where
  toFun s := ofContMDiff (pullbackSection φ s) <| by
    refine (contMDiff_mk_iff _).2 fun y hy ↦ ?_
    exact (contMDiffAt_extendSection_iff φ s y).1
      ((contMDiff_mk_iff s).1 (holomorphicSectionSheaf.contMDiff s) _ hy)
  invFun t := ofContMDiff (pushSection φ t) <| by
    refine (contMDiff_mk_iff _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := φ.surjective x
    refine (contMDiffAt_extendSection_iff φ _ y).2 ?_
    -- The pullback of the transported section is `t` itself, through the extensions by zero.
    have ht : extendSection (pullbackSection φ (pushSection φ t)) = extendSection t := by
      funext y'
      simp only [extendSection]
      split_ifs with hy'
      · exact pushSection_apply φ t y' hy'
      · rfl
    rw [ht]
    exact (contMDiff_mk_iff t).1 (holomorphicSectionSheaf.contMDiff t) y hx
  map_add' a b := ext fun y ↦ by
    rw [add_apply, ofContMDiff_apply, ofContMDiff_apply, ofContMDiff_apply]
    exact add_apply a b _
  map_smul' c a := ext fun y ↦ by
    rw [smul_apply, ofContMDiff_apply, ofContMDiff_apply]
    exact smul_apply c a _
  left_inv s := ext fun x ↦ by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := φ.surjective x
    rw [ofContMDiff_apply, toFun_ofContMDiff]
    exact pushSection_apply φ (pullbackSection φ s) y hx
  right_inv t := ext fun y ↦ by
    rw [ofContMDiff_apply]
    exact (congrFun (toFun_ofContMDiff _ _) _).trans (pushSection_apply φ t y y.property)

-- Not simp: the bundle `φ *ᵖ V` in its statement, pulled back along the coercion of `φ` to an
-- analytic map, is rewritten by `Diffeomorph.coe_coe`, so the left-hand side is not in simp-normal
-- form.
/-- The pullback of a section `s` is `y ↦ s (φ y)`. -/
theorem pullbackSectionsEquiv_apply (U : Opens X)
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U))
    (y : (Opens.map (TopCat.ofHom ⟨φ, φ.continuous⟩)).obj U) :
    pullbackSectionsEquiv φ U s y = s ⟨φ y, y.property⟩ :=
  ofContMDiff_apply _ _ y

-- Not simp, for the same reason as `pullbackSectionsEquiv_apply`.
/-- The section of `V` whose pullback is `t` takes the value `t y` at `φ y`. -/
theorem pullbackSectionsEquiv_symm_apply_apply (U : Opens X)
    (t : (holomorphicSectionSheaf J F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V)).obj.obj
      (op ((Opens.map (TopCat.ofHom ⟨φ, φ.continuous⟩)).obj U))) (y : Y) (hy : φ y ∈ U) :
    (pullbackSectionsEquiv φ U).symm t ⟨φ y, hy⟩ = t ⟨y, hy⟩ :=
  (ofContMDiff_apply _ _ _).trans (pushSection_apply φ t y hy)

/-- **The sheaf of holomorphic sections is a direct image.** For a biholomorphism `φ : Y ≃ X`,
the sheaf of holomorphic sections of `V` is the direct image along `φ` of the sheaf of holomorphic
sections of the pullback bundle `φ* V`, by `s ↦ s ∘ φ` on every open set. -/
def pushforwardIso :
    (holomorphicSectionSheaf I F V).obj ≅
      TopCat.ofHom ⟨φ, φ.continuous⟩ _*
        (holomorphicSectionSheaf J F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V)).obj :=
  NatIso.ofComponents (fun U ↦ (pullbackSectionsEquiv φ (unop U)).toModuleIso)
    fun i ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ ext fun y ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
      rw [pullbackSectionsEquiv_apply, map_apply, TopCat.Presheaf.pushforward_obj_map, map_apply,
        pullbackSectionsEquiv_apply]

/-- On the open set `U`, the isomorphism `pushforwardIso` is the pullback of sections
`pullbackSectionsEquiv`. -/
theorem pushforwardIso_hom_app (U : (Opens (TopCat.of X))ᵒᵖ) :
    (pushforwardIso (F := F) (V := V) φ).hom.app U =
      (pullbackSectionsEquiv φ (unop U)).toModuleIso.hom :=
  (rfl)

/-- **Global generation under a biholomorphism of the base.** For a biholomorphism `φ : Y ≃ X`, the
global holomorphic sections of `V` take every value at `φ y` exactly when the global holomorphic
sections of the pullback bundle `φ* V` take every value at `y`. -/
theorem sectionEval_surjective_pullback_iff (y : Y) :
    Function.Surjective (sectionEval I F V ⊤ (φ y) (Opens.mem_top _)) ↔
      Function.Surjective
        (sectionEval J F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V) ⊤ y (Opens.mem_top y)) := by
  -- The preimage of `⊤` is `⊤` by definition, so the pullback of a global section is global.
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨s, hs⟩ := h v
    exact ⟨pullbackSectionsEquiv φ ⊤ s, (sectionEval_apply _ _ _ _).trans
      ((pullbackSectionsEquiv_apply φ ⊤ s ⟨y, Opens.mem_top _⟩).trans
        ((sectionEval_apply _ _ _ _).symm.trans hs))⟩
  · obtain ⟨t, ht⟩ := h v
    exact ⟨(pullbackSectionsEquiv φ ⊤).symm t, (sectionEval_apply _ _ _ _).trans
      ((pullbackSectionsEquiv_symm_apply_apply φ ⊤ t y (Opens.mem_top _)).trans
        ((sectionEval_apply _ _ _ _).symm.trans ht))⟩

end holomorphicSectionSheaf

namespace holomorphicSectionCechCohomology

/-- **Isomorphic holomorphic vector bundles have isomorphic cohomology.** If fibrewise linear
isomorphisms `V₁ x ≃ V₂ x` form a complex analytic map of total spaces, and the model fibre of
`V₁` is finite-dimensional, then `Hⁿ(X, V₁)` vanishes exactly when `Hⁿ(X, V₂)` does. -/
theorem isZero_iff_of_continuousLinearEquiv
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
    {V₁ : X → Type} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {V₂ : X → Type} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]
    (e : ∀ x, V₁ x ≃L[ℂ] V₂ x)
    (he : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))) (n : ℕ) :
    IsZero (holomorphicSectionCechCohomology I F₁ V₁ n) ↔
      IsZero (holomorphicSectionCechCohomology I F₂ V₂ n) :=
  Iso.isZero_iff ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso (holomorphicSectionSheaf.isoOfLinearEquiv
      (fun x ↦ (e x).toLinearEquiv) he (contMDiff_bundle_symm e he))))

/-- **Vanishing of `H¹` under a biholomorphism of the base.** For a biholomorphism `φ : Y ≃ X`, if
the first Čech cohomology of the sheaf of holomorphic sections of the pullback bundle `φ* V`
vanishes, so does that of `V`: the sheaf of `V` is the direct image of the sheaf of `φ* V`
(`TauCeti.holomorphicSectionSheaf.pushforwardIso`), and degree one Čech cohomology vanishes for
direct images. -/
theorem isZero_one_of_pullback
    (h : IsZero (holomorphicSectionCechCohomology J F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V) 1)) :
    IsZero (holomorphicSectionCechCohomology I F V 1) :=
  (Topology.isZero_cechCohomology_one_pushforward _ (TopCat.ofHom ⟨φ, φ.continuous⟩)
    h).of_iso
    ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).mapIso
      (holomorphicSectionSheaf.pushforwardIso φ))

end holomorphicSectionCechCohomology

end TauCeti
