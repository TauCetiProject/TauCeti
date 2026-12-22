/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Extending isomorphisms of coherent sheaves to roofs

An isomorphism between the restrictions of two coherent modules `F` and `G` to an open subscheme
of a Noetherian scheme need not extend to a morphism `F ⟶ G`. It extends to a roof `F ← H → G` with
`H` coherent: both legs are isomorphisms over the open subscheme, through which the second leg is
the first followed by the given isomorphism, and `H` is supported in the union of the supports of
`F` and `G`. The module `H` is the image in `F ⊞ G` of a coherent module whose restriction to the
open subscheme is the graph of the isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_roof_of_restrict_iso`.

## References

* [The Stacks Project, Lemma 28.23.4, Tag 01PI](https://stacks.math.columbia.edu/tag/01PI), for
  the extension of coherent modules and their morphisms from open subschemes.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **Isomorphisms over an open subscheme extend to roofs.** Let `F` and `G` be coherent modules on
a Noetherian scheme `X` and `e : F|_U ≅ G|_U` an isomorphism over an open subscheme. There are a
coherent module `H`, supported in the union of the supports of `F` and `G`, and morphisms
`a : H ⟶ F` and `b : H ⟶ G` that are bijective on stalks at the points of `U` and satisfy
`b|_U = a|_U ≫ e`. -/
theorem exists_roof_of_restrict_iso {X U : Scheme.{u}} [IsNoetherian X] (j : U ⟶ X)
    [IsOpenImmersion j] {F G : X.Modules} [F.IsFinitePresentation] [G.IsFinitePresentation]
    (e : F.restrict j ≅ G.restrict j) :
    ∃ (H : X.Modules) (_ : H.IsFinitePresentation) (a : H ⟶ F) (b : H ⟶ G),
      (restrictFunctor j).map b = (restrictFunctor j).map a ≫ e.hom ∧
      (∀ x ∈ j.opensRange, Function.Bijective (a.stalkₗ x) ∧ Function.Bijective (b.stalkₗ x)) ∧
        ∀ x, Nontrivial (H.presheaf.stalk x) →
          Nontrivial (F.presheaf.stalk x) ∨ Nontrivial (G.presheaf.stalk x) := by
  obtain ⟨H', _, ψ₁, ψ₂, e', hψ₁, hψ₂⟩ :=
    exists_isFinitePresentation_restrictFunctor_map_eq_pair j (𝟙 (F.restrict j)) e.hom
  -- Replace `H'` by its image in `F ⊞ G`, which has the right support.
  let ψ : H' ⟶ F ⊞ G := biprod.lift ψ₁ ψ₂
  have : (image ψ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image ψ)).isFinitePresentation
  have hleg {P : X.Modules} (q : F ⊞ G ⟶ P) (hq : IsIso ((restrictFunctor j).map (ψ ≫ q)))
      {x : X} (hx : x ∈ j.opensRange) : Function.Bijective ((image.ι ψ ≫ q).stalkₗ x) := by
    have hbij := (ψ ≫ q).stalkₗ_bijective_of_isIso_restrictFunctor_map j hx
    rw [← image.fac_assoc, Hom.stalkₗ_comp, LinearMap.coe_comp] at hbij
    have hsurj := (factorThruImage ψ).stalkₗ_surjective_of_epi x
    refine ⟨fun u v huv ↦ ?_, hbij.2.of_comp⟩
    obtain ⟨u, rfl⟩ := hsurj u
    obtain ⟨v, rfl⟩ := hsurj v
    exact congrArg _ (hbij.1 huv)
  refine ⟨image ψ, inferInstance, image.ι ψ ≫ biprod.fst, image.ι ψ ≫ biprod.snd, ?_,
    fun x hx ↦ ⟨hleg _ ?_ hx, hleg _ ?_ hx⟩, fun x hx ↦ ?_⟩
  · -- Restriction preserves epimorphisms, so it suffices to compare the composites with `ψ`.
    rw [← cancel_epi ((restrictFunctor j).map (factorThruImage ψ)), ← Functor.map_comp,
      ← Functor.map_comp_assoc, image.fac_assoc, image.fac_assoc, biprod.lift_fst,
      biprod.lift_snd, hψ₁, hψ₂, Category.comp_id]
  · rw [biprod.lift_fst, hψ₁]
    infer_instance
  · rw [biprod.lift_snd, hψ₂]
    infer_instance
  · have : Nontrivial ((F ⊞ G).presheaf.stalk x) :=
      (image.ι ψ).setOf_nontrivial_stalk_subset_of_mono hx
    by_contra! hFG
    have := hFG.1
    have := hFG.2
    have := subsingleton_stalk_biprod (M := F) (N := G) (y := x)
    exact false_of_nontrivial_of_subsingleton ((F ⊞ G).presheaf.stalk x)

end AlgebraicGeometry.Scheme.Modules
