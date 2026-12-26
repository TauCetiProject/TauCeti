/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Section
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Section
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.FiniteEtale

/-!
# Sections of étale morphisms of adic spaces

Every section `s : Y ⟶ X` of an étale morphism `f : X ⟶ Y` of analytic adic spaces is an open
immersion. Around `s y` the morphism `f` factors as `U ⟶ W ⟶ V ⟶ Y` with `U ⟶ W` and `V ⟶ Y` open
immersions and `W ⟶ V` finite étale. The open `s⁻¹(U)` of `Y` is also an open of `V`, over which
`s` gives a section of the base change of `W ⟶ V`. That base change is finite étale
(`TauCeti.AdicSpace.IsFiniteEtale.of_isPullback_of_isOpenImmersion`), so the section is an open
immersion (`TauCeti.AdicSpace.IsFiniteEtale.isOpenImmersion_of_comp_eq_id`).

No sheafiness is assumed beyond that `X` and `Y` are adic spaces.

## Main results

* `TauCeti.AdicSpace.IsEtaleLocalDescription.isOpenImmersion_of_comp_eq_id`: sections of étale
  morphisms are open immersions.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §1.2, Definition 1.2.2, §2.6, Proposition 2.6.4, and §8.2, Definition 8.2.16.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

universe u

variable {X Y : AdicSpace.{u}} {f : X ⟶ Y} {s : Y ⟶ X}

/-- **Every section of an étale morphism of adic spaces is an open immersion.** -/
theorem IsEtaleLocalDescription.isOpenImmersion_of_comp_eq_id (hf : IsEtaleLocalDescription f)
    (hs : s ≫ f = 𝟙 Y) : PreAdicSpace.IsOpenImmersion s.hom := by
  refine isOpenImmersion_of_comp_eq_id_of_forall_exists_isOpenImmersion hs fun y ↦ ?_
  obtain ⟨U, V, W, u, i, j, g, hu, hy, hi, hj, hg, hfac⟩ :=
    ((isEtaleLocalDescription_iff f).mp hf).2.2 (s.hom.base y)
  refine ⟨_, pullback.snd u s, by rwa [range_pullback_snd_of_isOpenImmersion_left], ?_⟩
  rw [← pullback.condition]
  -- the open `s⁻¹(U)` of `Y`, viewed as an open of `V`
  let l := pullback.fst u s ≫ j ≫ g
  have hl : l ≫ i = pullback.snd u s := by
    simp only [l, Category.assoc]
    rw [← hfac, pullback.condition_assoc, hs, Category.comp_id]
  have : PreAdicSpace.IsOpenImmersion (l ≫ i).hom := hl ▸ inferInstance
  have : PreAdicSpace.IsOpenImmersion l.hom := isOpenImmersion_of_comp l i
  -- over it, `s` is a section of the base change of the finite étale morphism `g`
  have hg' := hg.of_isPullback_of_isOpenImmersion (.of_hasPullback g l)
  have hσ := hg'.isOpenImmersion_of_comp_eq_id
    (pullback.lift_snd (pullback.fst u s ≫ j) (𝟙 _) (by simp [l]))
  have : PreAdicSpace.IsOpenImmersion (pullback.fst u s ≫ j).hom := by
    rw [← pullback.lift_fst (f := g) (g := l) (pullback.fst u s ≫ j) (𝟙 _) (by simp [l])]
    infer_instance
  have : PreAdicSpace.IsOpenImmersion (pullback.fst u s).hom := isOpenImmersion_of_comp _ j
  infer_instance

end TauCeti.AdicSpace
