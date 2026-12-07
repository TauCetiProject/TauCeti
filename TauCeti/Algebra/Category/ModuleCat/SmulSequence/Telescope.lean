/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.SmulSequence
public import TauCeti.LinearAlgebra.Pi.Telescope

/-!
# Maps out of the telescope of a sequence of multiplications

Let `a` be a sequence of elements of a commutative ring `A`. The colimit of the sequence
`A →a₀ A →a₁ A → ⋯` of multiplications by the terms of `a` has the telescope resolution
`0 → ⨁ₖ A → ⨁ₖ A → c.pt → 0` (`ModuleCat.telescopeShortComplex`), whose terms are free. Maps from
`⨁ₖ A` to a module `N` are sequences in `N`, through the images of the basis vectors, and under
this identification precomposition with the first map of the resolution is the telescope map
`(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of `a` (`TauCeti.seqTelescope`). So `Hom` and `Ext¹` from the colimit
to `N`, for instance from the localization at a multiplicative set in which `a` is cofinal, are the
kernel and cokernel of the telescope map.

## Main results

* `ModuleCat.bijective_telescopeShortComplex_f_comp_iff`: precomposition with the first map of the
  telescope resolution is bijective on maps to `N` if and only if the telescope map of `a` is
  bijective on `N`.
-/

public section

open CategoryTheory Limits DirectSum

universe u

namespace ModuleCat

variable {A : Type u} [CommRing A] (a : ℕ → A)

/-- Precomposition with the first map `⨁ₖ A → ⨁ₖ A` of the telescope resolution of a colimit of
the sequence `A →a₀ A →a₁ ⋯` is a bijection on maps to `N` if and only if the telescope map
`(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of `a` is bijective on `N`. -/
theorem bijective_telescopeShortComplex_f_comp_iff (c : Cocone ((of A A).smulSequence a))
    (N : ModuleCat.{u} A) :
    Function.Bijective (fun g : (telescopeShortComplex ((of A A).smulSequence a) c).X₂ ⟶ N ↦
      (telescopeShortComplex ((of A A).smulSequence a) c).f ≫ g) ↔
      Function.Bijective (TauCeti.seqTelescope N a) := by
  let F := (of A A).smulSequence a
  -- The definition of `telescopeShortComplex` is not exposed: identify its first two terms with
  -- `⨁ₖ A` and its first map with `telescopeDiff F` through its characteristic lemmas.
  rw [telescopeShortComplex_f]
  generalize telescopeShortComplex_X₁ F c = h₁, telescopeShortComplex_X₂ F c = h₂
  generalize (telescopeShortComplex F c).X₁ = X₁ at h₁ ⊢
  generalize (telescopeShortComplex F c).X₂ = X₂ at h₂ ⊢
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  -- A map out of `⨁ₖ A` is determined by the images of the basis vectors.
  let Ψ : (of A (⨁ n, F.obj n) ⟶ N) → (ℕ → N) := fun g n ↦
    g.hom (lof A ℕ (fun n ↦ F.obj n) n (1 : A))
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun g g' h ↦ hom_ext (linearMap_ext A fun n ↦ LinearMap.ext_ring (congrFun h n)),
      fun x ↦ ⟨ofHom (toModule A ℕ N fun n ↦ LinearMap.toSpanSingleton A N (x n)), ?_⟩⟩
    funext n
    simp only [Ψ, hom_ofHom, toModule_lof]
    -- Every stage of `ModuleCat.smulSequence` is definitionally `A`, so this is `1 • x n = x n`.
    exact one_smul A (x n)
  have hcomm : Ψ ∘ (fun g ↦ ofHom (telescopeDiff F) ≫ g) = TauCeti.seqTelescope N a ∘ Ψ := by
    funext g n
    -- The transition `Fₙ → Fₙ₊₁` is multiplication by `aₙ`.
    have h : F.map (homOfLE (n.le_add_right 1)) (1 : A) = a n • (1 : A) := by
      simp [F]
    simp only [Function.comp_apply, Ψ, hom_comp, hom_ofHom, LinearMap.comp_apply,
      telescopeDiff_lof, map_sub, h, map_smul, TauCeti.seqTelescope_apply]
  rw [← Function.Bijective.of_comp_iff' hΨ, hcomm, Function.Bijective.of_comp_iff _ hΨ]

end ModuleCat
