/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology

import TauCeti.AlgebraicGeometry.Morphisms.ElementaryEtale.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Detection

/-!
# Étale-local refinement of fppf covering sieves by finite locally free morphisms

Let `X` be a scheme, and consider the category `Over X` of `X`-schemes with the big étale topology
`etaleTopology.over X` and the finer big fppf topology `fppfTopology.over X`. This file proves
property (5) of Stacks, Cohomology on Sites, Situation 21.30.1, for the comparison
`ε : (Sch/X)_fppf → (Sch/X)_ét` and the class of finite morphisms, which Stacks, Lemma 59.100.5
(0F0H), deduces from Lemma 37.48.1 (0DET): every fppf covering sieve `R` of an `X`-scheme `U` is
refined, étale locally on `U`, by single surjective finite locally free morphisms. That is, there
is an étale covering sieve `S` of `U` such that every member `g : V ⟶ U` of `S` admits a morphism
`f : W ⟶ V` of `X`-schemes that is finite, flat, locally of finite presentation and surjective,
with `f ≫ g` in `R`
(`AlgebraicGeometry.Scheme.exists_etale_isFinite_refinement_of_mem_fppfTopology_over`).
The singleton `{f}` is an fppf covering of `V`
(`AlgebraicGeometry.Scheme.generate_singleton_mem_fppfTopology_over`), so in Stacks' notation the
refinement is `{V_j ⟶ U}` étale, `{W_j ⟶ V_j}` a single finite fppf covering, and the trivial
covering of `W_j`, which is stronger than property (5) asks.

The statement is the site-theoretic form of Stacks, More on Morphisms, Lemma 37.48.1 (0DET),
`AlgebraicGeometry.Scheme.exists_etaleCover_isFinite_flat_surjective`, applied to an fppf cover of
`U` contained in `R`. Over a member `g` of the étale sieve factoring through a member `𝒰.f j` of
the étale cover as `g = a ≫ 𝒰.f j`, the morphism `f` is the base change along `a` of the finite
locally free surjection `p : W_j ⟶ 𝒰.X j` provided by 0DET, which factors through a member of the
fppf cover.

Combined with local vanishing of cohomology, this gives the first reduction in the proof of
Stacks, Cohomology on Sites, Lemma 21.30.7 (0EZE) for `ε`: every positive-degree fppf cohomology
class of an `X`-scheme `U` is killed, étale locally on `U`, by a single surjective finite locally
free morphism
(`AlgebraicGeometry.Scheme.fppfCohomology.exists_etale_isFinite_restrict_eq_zero`). Since the
covering of `W` in the refinement is trivial, the class vanishes on `W` itself, so the step of
that proof for a class vanishing only on an étale covering of `W` (Lemmas 21.30.5 and 21.30.6) is
not needed for `ε`. The induction `(V_n) ⇒ (V_{n+1})` then reduces to showing that a class of `V`
killed by a finite fppf covering `W ⟶ V` is étale locally trivial.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_etale_isFinite_refinement_of_mem_fppfTopology_over`: Situation
  21.30.1 (5) for `ε` and finite morphisms.
* `AlgebraicGeometry.Scheme.fppfCohomology.exists_etale_isFinite_restrict_eq_zero`: positive-degree
  fppf cohomology classes vanish, étale locally, after restriction along a single surjective finite
  locally free morphism.

## References

* [Stacks Project, Lemma 59.100.5](https://stacks.math.columbia.edu/tag/0F0H).
* [Stacks Project, Lemma 37.48.1](https://stacks.math.columbia.edu/tag/0DET).
* [Stacks Project, Situation 21.30.1](https://stacks.math.columbia.edu/tag/0EZ3).
* [Stacks Project, Lemma 21.30.7](https://stacks.math.columbia.edu/tag/0EZE).
-/

public section

open CategoryTheory Limits TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}}

/-- **Fppf coverings are refined étale locally by finite locally free surjections** (Stacks,
Cohomology on Sites, Situation 21.30.1 (5), for the comparison of the big fppf and étale sites and
the class of finite morphisms, as in Stacks, Lemma 59.100.5). For every fppf covering sieve `R` of
an `X`-scheme `U` there is an étale covering sieve `S` of `U` such that every member `g : V ⟶ U`
of `S` admits a finite, flat, surjective morphism `f : W ⟶ V` of `X`-schemes, locally of finite
presentation, with `f ≫ g` in `R`. -/
theorem exists_etale_isFinite_refinement_of_mem_fppfTopology_over {U : Over X} {R : Sieve U}
    (hR : R ∈ (fppfTopology.over X) U) :
    ∃ S ∈ (etaleTopology.over X) U, ∀ ⦃V : Over X⦄ (g : V ⟶ U), S g →
      ∃ (W : Over X) (f : W ⟶ V), IsFinite f.left ∧ Flat f.left ∧ Surjective f.left ∧
        LocallyOfFinitePresentation f.left ∧ R (f ≫ g) := by
  -- An fppf cover `𝒱` of `U.left` has its members in `R`.
  obtain ⟨𝒱, h𝒱⟩ := exists_cover_of_mem_grothendieckTopology
    (P := @Flat ⊓ @LocallyOfFinitePresentation) ((GrothendieckTopology.mem_over_iff _ R).mp hR)
  have (i : 𝒱.I₀) : Flat (𝒱.f i) := (𝒱.map_prop i).1
  have (i : 𝒱.I₀) : LocallyOfFinitePresentation (𝒱.f i) := (𝒱.map_prop i).2
  -- Stacks 0DET refines `𝒱`, étale locally on `U.left`, by finite locally free surjections.
  obtain ⟨𝒰, h𝒰⟩ := exists_etaleCover_isFinite_flat_surjective 𝒱.f 𝒱.exists_eq
  refine ⟨(Sieve.overEquiv U).symm (Sieve.ofArrows 𝒰.X 𝒰.f),
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _ 𝒰.mem_grothendieckTopology,
    fun V g hg ↦ ?_⟩
  obtain ⟨j, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ((Sieve.overEquiv_symm_iff _ g).mp hg)
  obtain ⟨W, p, i, q, _, _, _, _, hq⟩ := h𝒰 j
  -- `f` is the base change of `p : W ⟶ 𝒰.X j` along `a : V.left ⟶ 𝒰.X j`.
  refine ⟨Over.mk (pullback.snd p a ≫ V.hom), Over.homMk (pullback.snd p a), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Over.homMk_left]; infer_instance
  · dsimp only [Over.homMk_left]; infer_instance
  · dsimp only [Over.homMk_left]; infer_instance
  · dsimp only [Over.homMk_left]; infer_instance
  -- The underlying morphism of `f ≫ g` factors through the member `𝒱.f i` of `R`.
  rw [← (Sieve.overEquiv U).symm_apply_apply R, Sieve.overEquiv_symm_iff, Over.comp_left]
  dsimp only [Over.homMk_left]
  rw [ha, ← pullback.condition_assoc, ← hq, ← Category.assoc]
  exact (Sieve.overEquiv U R).downward_closed (h𝒱 _ _ (Presieve.ofArrows.mk i)) _

/-- **Fppf classes vanish étale locally along finite locally free surjections.** Every
positive-degree fppf cohomology class `x` of an `X`-scheme `U` is killed, étale locally on `U`, by
a single finite, flat, surjective morphism locally of finite presentation: there is an étale
covering sieve `S` of `U` such that every member `g : V ⟶ U` of `S` admits such a morphism
`f : W ⟶ V` of `X`-schemes with `x` restricting to zero on `W`. This is the first reduction in the
proof of Stacks, Cohomology on Sites, Lemma 21.30.7, for the comparison of fppf and étale
cohomology (Stacks, Lemma 59.100.6). -/
theorem fppfCohomology.exists_etale_isFinite_restrict_eq_zero
    (F : Sheaf (fppfTopology.over X) AddCommGrpCat.{u + 1}) {U : Over X} {n : ℕ}
    (x : fppfCohomology F U (n + 1)) :
    ∃ S ∈ (etaleTopology.over X) U, ∀ ⦃V : Over X⦄ (g : V ⟶ U), S g →
      ∃ (W : Over X) (f : W ⟶ V), IsFinite f.left ∧ Flat f.left ∧ Surjective f.left ∧
        LocallyOfFinitePresentation f.left ∧ fppfCohomology.restrict F (f ≫ g) (n + 1) x = 0 := by
  obtain ⟨R, hR, hx⟩ := exists_mem_ext_uliftFreeYonedaSheaf_restrict_eq_zero x
  obtain ⟨S, hS, hSR⟩ := exists_etale_isFinite_refinement_of_mem_fppfTopology_over hR
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨W, f, h₁, h₂, h₃, h₄, hf⟩ := hSR g hg
  exact ⟨W, f, h₁, h₂, h₃, h₄, (fppfCohomology.restrict_apply _ _).trans (hx _ hf)⟩

end AlgebraicGeometry.Scheme
