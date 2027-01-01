/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Sheaf
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Global sections of the sheaf of an invariant divisor

Let `Φ` be a nonempty finite fan, `R` a commutative ring and `D = ∑ a_ρ D_ρ` an invariant divisor
with integer ray coefficients. The sheaf `O(D)` on the toric scheme `X_{Φ,R}`
(`TauCeti.Toric.Fan.divisorSheaf`) is glued from the sheaves `S_σ(D)~` of monomial sections on
the affine charts. This file identifies its global sections with the module
`S_R(D) = ⊕_{u ∈ W_Φ(D)} R χ^u ⊆ R[M]` of Laurent polynomials supported on the characters
satisfying the divisor inequalities on every ray (`TauCeti.Toric.Fan.divisorSections`).

A global section of `O(D)` is a family of global sections of the `S_σ(D)~`, compatible under
face restriction. A global section of `S_σ(D)~` over the affine chart `Spec R[P_σ]` is an element
of `S_σ(D)` (`tilde.isoTop`). Face restriction keeps every coefficient, so a compatible family
is one Laurent polynomial lying in every `S_σ(D)`, that is, in `S_R(D)`.

The fan must be nonempty: the empty fan gives the empty scheme, whose sections vanish, while
`S_R(D) = R[M]` since there are no ray inequalities.

## Main declarations

* `TauCeti.Toric.Fan.divisorSheafGlobalSectionsLinearEquiv`: `Γ(X_{Φ,R}, O(D)) ≃ S_R(D)` as
  `R`-modules.
* `TauCeti.Toric.Fan.toOpen_divisorSectionsRestrict_divisorSheafGlobalSectionsLinearEquiv`: the
  projection of a global section of `O(D)` to the chart of `σ` is the section of the
  corresponding Laurent polynomial in `S_σ(D)`.
* `TauCeti.Toric.Fan.restrictDivisorSheafIso_hom_app_top_restrict`: the same for the restriction
  of a global section to the chart of `σ`, read through the chart isomorphism of `O(D)`.
* `TauCeti.Toric.Fan.divisorSheafCharacterSection`: the global section `χ^u` of `O(D)` for a
  character `u ∈ W_Φ(D)`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §8, Definition/Proposition 8.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.3.3.
* W. Fulton, *Introduction to Toric Varieties*, §3.4.
-/

public section

noncomputable section

open AddMonoidAlgebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- On the whole chart of `σ`, the sections of `S_σ(D)~` are the monomial sections on `σ`. -/
private theorem bijective_toOpen_preimage_top (a : Φ.Ray → ℤ) (σ : Φ.cones) :
    Function.Bijective (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
      (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ ⊤)) :=
  -- The preimage of the whole scheme is the whole chart by `Scheme.Hom.preimage_top`.
  ConcreteCategory.bijective_of_isIso (tilde.isoTop (Φ.coneDivisorSectionsModuleCat R σ a)).hom

/-- A global monomial section gives a compatible family of global sections of the chart sheaves,
hence a global section of `O(D)`. -/
private theorem exists_π_app_eq_toOpen (a : Φ.Ray → ℤ) (g : Φ.divisorSections R a) :
    ∃ s : Γ((Φ.divisorSheafGlueData R a).glued, ⊤),
      ∀ σ, ((Φ.divisorSheafGlueData R a).π σ).app ⊤ s =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
        (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ ⊤) (divisorSectionsRestrict σ a g) :=
  (Φ.divisorSheafGlueData R a).exists_π_app _ fun {τ σ} f ↦ by
    rw [divisorSheafGlueData_transition_toOpen]
    congr 1
    apply Subtype.ext
    simp

/-- The global section of `O(D)` of a global monomial section. -/
private def toGlobalSections (a : Φ.Ray → ℤ) (g : Φ.divisorSections R a) :
    Γ((Φ.divisorSheafGlueData R a).glued, ⊤) :=
  (Φ.exists_π_app_eq_toOpen R a g).choose

private theorem π_app_toGlobalSections (a : Φ.Ray → ℤ) (g : Φ.divisorSections R a)
    (σ : Φ.cones) :
    ((Φ.divisorSheafGlueData R a).π σ).app ⊤ (Φ.toGlobalSections R a g) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
        (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ ⊤) (divisorSectionsRestrict σ a g) :=
  (Φ.exists_π_app_eq_toOpen R a g).choose_spec σ

private theorem toGlobalSections_add (a : Φ.Ray → ℤ) (g h : Φ.divisorSections R a) :
    Φ.toGlobalSections R a (g + h) = Φ.toGlobalSections R a g + Φ.toGlobalSections R a h :=
  (Φ.divisorSheafGlueData R a).π_ext fun σ ↦ by
    simp only [map_add, π_app_toGlobalSections]
    -- The two sums are formed in the sections of the pushforward of `S_σ(D)~` and in those of
    -- `S_σ(D)~` over the preimage, which are the same abelian group up to unfolding.
    rfl

private theorem toGlobalSections_smul (a : Φ.Ray → ℤ) (r : R) (g : Φ.divisorSections R a) :
    Φ.toGlobalSections R a (r • g) =
      r • show Γ(Φ.divisorSheaf R a, ⊤) from Φ.toGlobalSections R a g :=
  (Φ.divisorSheafGlueData R a).π_ext fun σ ↦ by
    rw [π_app_toGlobalSections, map_smul,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul _ _ _).symm
    rw [π_app_toGlobalSections]
    exact (AlgebraicGeometry.tilde.toOpen_smul R _ _ (Φ.affineChartι R σ ⁻¹ᵁ ⊤) r _).trans
      (Scheme.Modules.pushforward_baseRingToStructurePresheaf_smul R (Φ.affineChartι R σ)
        (tilde (Φ.coneDivisorSectionsModuleCat R σ a)) ⊤ r _).symm

private theorem injective_toGlobalSections [Nonempty Φ.cones] (a : Φ.Ray → ℤ) :
    Function.Injective (Φ.toGlobalSections R a) := by
  intro g h hgh
  obtain ⟨σ⟩ := ‹Nonempty Φ.cones›
  have := congrArg (((Φ.divisorSheafGlueData R a).π σ).app ⊤) hgh
  rw [π_app_toGlobalSections, π_app_toGlobalSections] at this
  simpa using congrArg Subtype.val ((Φ.bijective_toOpen_preimage_top R a σ).1 this)

private theorem surjective_toGlobalSections [Nonempty Φ.cones] (a : Φ.Ray → ℤ) :
    Function.Surjective (Φ.toGlobalSections R a) := by
  intro s
  let D := Φ.divisorSheafGlueData R a
  -- Each projection of `s` is the section of a monomial section on the chart.
  choose x hx using fun σ ↦ (Φ.bijective_toOpen_preimage_top R a σ).2 ((D.π σ).app ⊤ s)
  -- These monomial sections are compatible under face restriction.
  have hres {τ σ : Φ.cones} (f : τ ⟶ σ) :
      coneDivisorSectionsRestrictHom R (leOfHom f) a (x σ) = x τ := by
    apply (Φ.bijective_toOpen_preimage_top R a τ).1
    rw [hx τ, ← D.transition_app_π_app f, ← hx σ, divisorSheafGlueData_transition_toOpen]
  have hagree (σ τ : Φ.cones) :
      coneDivisorSectionsRestrict (inf_le_left : σ ⊓ τ ≤ σ) a (x σ) =
        coneDivisorSectionsRestrict (inf_le_right : σ ⊓ τ ≤ τ) a (x τ) := by
    apply Subtype.ext
    rw [coe_coneDivisorSectionsRestrict, coe_coneDivisorSectionsRestrict,
      ← coe_coneDivisorSectionsRestrictHom_apply R inf_le_left,
      ← coe_coneDivisorSectionsRestrictHom_apply R inf_le_right]
    exact congrArg Subtype.val ((hres (homOfLE inf_le_left)).trans
      (hres (homOfLE inf_le_right)).symm)
  obtain ⟨g, hg, -⟩ := existsUnique_divisorSections_of_agree x hagree
  refine ⟨g, D.π_ext fun σ ↦ ?_⟩
  rw [π_app_toGlobalSections, hg σ, hx σ]

variable [Nonempty Φ.cones]

/-- **Global sections of `O(D)`.** For a nonempty fan, the `R`-module of global sections of the
sheaf `O(D)` of the invariant divisor with integer ray coefficients `a` on `X_{Φ,R}` is the module
of Laurent polynomials supported on the characters `u` with `u v_ρ ≥ -a_ρ` for every ray `ρ`. A
global section corresponds to the Laurent polynomial whose sections on the affine charts are its
projections
(`TauCeti.Toric.Fan.toOpen_divisorSectionsRestrict_divisorSheafGlobalSectionsLinearEquiv`).
-/
def divisorSheafGlobalSectionsLinearEquiv (a : Φ.Ray → ℤ) :
    Γ(Φ.divisorSheaf R a, ⊤) ≃ₗ[R] Φ.divisorSections R a :=
  (LinearEquiv.ofBijective
    ({ toFun := Φ.toGlobalSections R a
       map_add' := Φ.toGlobalSections_add R a
       map_smul' := Φ.toGlobalSections_smul R a } :
      Φ.divisorSections R a →ₗ[R] Γ(Φ.divisorSheaf R a, ⊤))
    ⟨Φ.injective_toGlobalSections R a, Φ.surjective_toGlobalSections R a⟩).symm

/-- The global section of `O(D)` of a Laurent polynomial in `S_R(D)` projects on the chart of `σ`
to the section of the same Laurent polynomial, regarded in `S_σ(D)`. -/
-- Not `@[simp]`: simp rewrites the pushforward in the implicit codomain of the projection.
theorem π_app_divisorSheafGlobalSectionsLinearEquiv_symm (a : Φ.Ray → ℤ)
    (g : Φ.divisorSections R a) (σ : Φ.cones) :
    ((Φ.divisorSheafGlueData R a).π σ).app ⊤
        ((Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
        (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ ⊤) (divisorSectionsRestrict σ a g) :=
  Φ.π_app_toGlobalSections R a g σ

/-- Restricting a global section of `O(D)` to the chart of `σ` and reading it through the chart
isomorphism of `O(D)` gives the section of its Laurent polynomial, regarded in `S_σ(D)`. -/
theorem restrictDivisorSheafIso_hom_app_top_restrict (σ : Φ.cones) (a : Φ.Ray → ℤ)
    (g : Φ.divisorSections R a) :
    (Φ.restrictDivisorSheafIso R a σ).hom.app ⊤
        (((Φ.divisorSheaf R a).restrictAppIso (Φ.affineChartι R σ) ⊤).inv
          ((Φ.divisorSheaf R a).presheaf.map (homOfLE le_top).op
            ((Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g))) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a) ⊤ (divisorSectionsRestrict σ a g) := by
  rw [restrictDivisorSheafIso_hom_app_apply]
  have hnat := ((Φ.divisorSheafGlueData R a).π σ).naturality_apply
    (homOfLE (le_top : Φ.affineChartι R σ ''ᵁ ⊤ ≤ ⊤))
    ((Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g)
  have hπ := Φ.π_app_divisorSheafGlobalSectionsLinearEquiv_symm R a g σ
  -- Both restrictions of the section of a Laurent polynomial are sections of the same polynomial
  -- (`tilde.toOpen_res`). That lemma is about the restriction maps of `modulesSpecToSheaf.obj
  -- (tilde _)`, to which those of `(tilde _).presheaf` and of its pushforward to the toric scheme
  -- unfold, so it is applied as a term rather than by `rw`.
  refine (congrArg _ (hnat.trans (congrArg _ hπ))).trans ?_
  exact (congrArg _ (ConcreteCategory.congr_hom (tilde.toOpen_res _ _ _ (homOfLE ?_)) _)).trans
    (ConcreteCategory.congr_hom (tilde.toOpen_res _ _ _ _) _)

/-- A global section of `O(D)` projects on the chart of `σ` to the section of its Laurent
polynomial, regarded in `S_σ(D)`. This characterizes the Laurent polynomial of a global section. -/
theorem toOpen_divisorSectionsRestrict_divisorSheafGlobalSectionsLinearEquiv (a : Φ.Ray → ℤ)
    (s : Γ(Φ.divisorSheaf R a, ⊤)) (σ : Φ.cones) :
    tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
        (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ ⊤)
        (divisorSectionsRestrict σ a (Φ.divisorSheafGlobalSectionsLinearEquiv R a s)) =
      ((Φ.divisorSheafGlueData R a).π σ).app ⊤ s := by
  conv_rhs => rw [← (Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm_apply_apply s]
  rw [π_app_divisorSheafGlobalSectionsLinearEquiv_symm]

/-- The global section `χ^u` of `O(D)` given by a character `u ∈ W_Φ(D)`. -/
def divisorSheafCharacterSection {a : Φ.Ray → ℤ} {u : N →+ ℤ} (hu : u ∈ Φ.divisorWeights a) :
    Γ(Φ.divisorSheaf R a, ⊤) :=
  (Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm
    ⟨single u 1, single_mem_supported (R := R) 1 hu⟩

/-- The Laurent polynomial of the character section `χ^u` is the monomial `χ^u`. -/
@[simp]
theorem divisorSheafGlobalSectionsLinearEquiv_divisorSheafCharacterSection {a : Φ.Ray → ℤ}
    {u : N →+ ℤ} (hu : u ∈ Φ.divisorWeights a) :
    Φ.divisorSheafGlobalSectionsLinearEquiv R a (Φ.divisorSheafCharacterSection R hu) =
      ⟨single u 1, single_mem_supported (R := R) 1 hu⟩ :=
  LinearEquiv.apply_symm_apply _ _

end TauCeti.Toric.Fan
