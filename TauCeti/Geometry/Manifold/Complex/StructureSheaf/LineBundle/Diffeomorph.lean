/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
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
    -- Membership in the preimage `(Opens.map φ).obj U` unfolds to membership of the image in `U`.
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

omit [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- The extension by zero of the pullback of `s` is the extension by zero of `s` read through
`φ`. -/
private theorem extendSectionByZero_pullbackSection {U : Opens X} (s : (x : U) → V x) (y : Y) :
    extendSectionByZero (pullbackSection φ s) y = extendSectionByZero s (φ y) := by
  -- Membership in the preimage `(Opens.map φ).obj U` unfolds to membership of the image in `U`.
  by_cases hy : φ y ∈ U
  · exact (extendSectionByZero_of_mem _ (x := y) hy).trans
      (extendSectionByZero_of_mem s hy).symm
  · exact (extendSectionByZero_of_notMem _ (x := y) hy).trans
      (extendSectionByZero_of_notMem s hy).symm

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- A section of `V` over `U` is holomorphic at `φ y` exactly when its pullback, a section of
`φ* V`, is holomorphic at `y`, through the extensions by zero. -/
private theorem contMDiffAt_extendSectionByZero_iff {U : Opens X}
    (s : (x : U) → V x) (y : Y) :
    ContMDiffAt I (I.prod 𝓘(ℂ, F)) ω
        (fun x : X ↦ TotalSpace.mk' F x (extendSectionByZero s x)) (φ y) ↔
      ContMDiffAt J (J.prod 𝓘(ℂ, F)) ω
        (fun y : Y ↦ (TotalSpace.mk' F y (extendSectionByZero (pullbackSection φ s) y) :
          TotalSpace F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V))) y := by
  have : ∀ x, Nonempty (V x) := fun _ ↦ ⟨0⟩
  -- Mathlib's criterion reads the pullback side as `y ↦ extendSectionByZero s (φ y)`.
  rw [show (fun y : Y ↦ (TotalSpace.mk' F y (extendSectionByZero (pullbackSection φ s) y) :
      TotalSpace F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V))) = fun y ↦ TotalSpace.mk' F y
        (extendSectionByZero s (φ y)) from
    funext fun y ↦ congrArg (TotalSpace.mk' F y) (extendSectionByZero_pullbackSection φ s y)]
  exact (φ.isLocalDiffeomorph y).contMDiffAt_section_iff_pullback
    (f := (φ : C^ω⟮J, Y; I, X⟯)) le_rfl

/-- **Holomorphic sections under a biholomorphism of the base.** For a biholomorphism
`φ : Y ≃ X`, pulling back by `s ↦ s ∘ φ` identifies the holomorphic sections of `V` over an open
set `U ⊆ X` with the holomorphic sections of the pullback bundle `φ* V` over `φ⁻¹ U`. -/
def pullbackSectionsEquiv (U : Opens X) :
    (holomorphicSectionSheaf I F V).obj.obj (op U) ≃ₗ[ℂ]
      (holomorphicSectionSheaf J F ((φ : C^ω⟮J, Y; I, X⟯) *ᵖ V)).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨φ, φ.continuous⟩)).obj U)) where
  toFun s := ofContMDiff (pullbackSection φ s) <| by
    refine (contMDiff_mk_iff_extendSectionByZero _).2 fun y ↦ ?_
    exact (contMDiffAt_extendSectionByZero_iff φ s y).1
      ((contMDiff_mk_iff_extendSectionByZero s).1 (holomorphicSectionSheaf.contMDiff s)
        ⟨_, y.property⟩)
  invFun t := ofContMDiff (pushSection φ t) <| by
    refine (contMDiff_mk_iff_extendSectionByZero _).2 fun x ↦ ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := φ.surjective x
    refine (contMDiffAt_extendSectionByZero_iff φ _ y).2 ?_
    -- The pullback of the transported section is `t` itself, through the extensions by zero.
    have ht :
        extendSectionByZero (pullbackSection φ (pushSection φ t)) = extendSectionByZero t := by
      funext y'
      rw [extendSectionByZero_pullbackSection]
      by_cases hy' : φ y' ∈ U
      · rw [extendSectionByZero_of_mem _ hy', pushSection_apply φ t y' hy',
          extendSectionByZero_of_mem t (x := y') hy']
      · exact (extendSectionByZero_of_notMem _ hy').trans
          (extendSectionByZero_of_notMem t hy').symm
    rw [ht]
    exact (contMDiff_mk_iff_extendSectionByZero t).1 (holomorphicSectionSheaf.contMDiff t)
      ⟨y, hx⟩
  map_add' a b := ext fun y ↦ by
    rw [add_apply, ofContMDiff_apply, ofContMDiff_apply, ofContMDiff_apply]
    exact add_apply a b _
  map_smul' c a := ext fun y ↦ by
    rw [smul_apply, ofContMDiff_apply, ofContMDiff_apply]
    exact smul_apply c a _
  left_inv s := ext fun x ↦ by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := φ.surjective x
    rw [ofContMDiff_apply, coe_ofContMDiff]
    exact pushSection_apply φ (pullbackSection φ s) y hx
  right_inv t := ext fun y ↦ by
    rw [ofContMDiff_apply]
    exact (congrFun (coe_ofContMDiff _ _) _).trans (pushSection_apply φ t y y.property)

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
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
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
