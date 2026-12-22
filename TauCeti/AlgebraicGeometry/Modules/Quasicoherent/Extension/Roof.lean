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
# Extending morphisms of coherent sheaves to roofs

A morphism `φ` from the restriction of a coherent module `F` to that of a quasi-coherent module `G`,
over an open subscheme of a Noetherian scheme, need not extend to a morphism `F ⟶ G`. It extends to
a roof `F ← H → G` with `H` coherent: over the open subscheme the first leg is an isomorphism and
the second leg is the first followed by `φ`, and `H` is supported in the union of the supports of
`F` and `G`. If `φ` is an isomorphism, both legs are bijective on stalks at the points of the open
subscheme. The module `H` is the image in `F ⊞ G` of a coherent module whose restriction to the open
subscheme is the graph of `φ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_roof_of_restrict_hom`: the roof of a morphism.
* `AlgebraicGeometry.Scheme.Modules.exists_roof_of_restrict_iso`: the roof of an isomorphism.

## References

* [The Stacks Project, Lemma 28.23.4, Tag 01PI](https://stacks.math.columbia.edu/tag/01PI), for
  the extension of coherent modules and their morphisms from open subschemes.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X U : Scheme.{u}} [IsNoetherian X] (j : U ⟶ X) [IsOpenImmersion j] {F G : X.Modules}
  [F.IsFinitePresentation] [G.IsQuasicoherent]

/-- **Morphisms over an open subscheme extend to roofs.** Let `F` be a coherent and `G` a
quasi-coherent module on a Noetherian scheme `X`, and `φ : F|_U ⟶ G|_U` a morphism over an open
subscheme. There are a coherent module `H`, supported in the union of the supports of `F` and `G`,
and morphisms `a : H ⟶ F` and `b : H ⟶ G` such that `a|_U` is an isomorphism and `b|_U = a|_U ≫ φ`.
-/
theorem exists_roof_of_restrict_hom (φ : F.restrict j ⟶ G.restrict j) :
    ∃ (H : X.Modules) (_ : H.IsFinitePresentation) (a : H ⟶ F) (b : H ⟶ G),
      IsIso ((restrictFunctor j).map a) ∧
      (restrictFunctor j).map b = (restrictFunctor j).map a ≫ φ ∧
        ∀ x, Nontrivial (H.presheaf.stalk x) →
          Nontrivial (F.presheaf.stalk x) ∨ Nontrivial (G.presheaf.stalk x) := by
  obtain ⟨H', _, ψ₁, ψ₂, e, hψ₁, hψ₂⟩ :=
    exists_isFinitePresentation_restrictFunctor_map_eq_pair j (𝟙 (F.restrict j)) φ
  rw [Category.comp_id] at hψ₁
  -- Replace `H'` by its image in `F ⊞ G`, which has the right support.
  let ψ : H' ⟶ F ⊞ G := biprod.lift ψ₁ ψ₂
  have : (image ψ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image ψ)).isFinitePresentation
  -- Over `U`, the epimorphism `q` from `H'` to the image is the first factor of the isomorphism
  -- `ψ₁`, so `q` and the leg to `F` are isomorphisms.
  let q := (restrictFunctor j).map (factorThruImage ψ)
  have hq₁ : q ≫ (restrictFunctor j).map (image.ι ψ ≫ biprod.fst) = e.hom := by
    rw [← Functor.map_comp, image.fac_assoc, biprod.lift_fst, hψ₁]
  have hq₂ : q ≫ (restrictFunctor j).map (image.ι ψ ≫ biprod.snd) = e.hom ≫ φ := by
    rw [← Functor.map_comp, image.fac_assoc, biprod.lift_snd, hψ₂]
  have : IsSplitMono q := .mk' ⟨(restrictFunctor j).map (image.ι ψ ≫ biprod.fst) ≫ e.inv, by
    rw [reassoc_of% hq₁, e.hom_inv_id]⟩
  have : IsIso q := isIso_of_epi_of_isSplitMono q
  refine ⟨image ψ, inferInstance, image.ι ψ ≫ biprod.fst, image.ι ψ ≫ biprod.snd, ?_, ?_,
    fun x hx ↦ ?_⟩
  · have : IsIso (q ≫ (restrictFunctor j).map (image.ι ψ ≫ biprod.fst)) := by
      rw [hq₁]
      infer_instance
    exact .of_isIso_comp_left q _
  · rw [← cancel_epi q, hq₂, reassoc_of% hq₁]
  · have : Nontrivial ((F ⊞ G).presheaf.stalk x) :=
      (image.ι ψ).setOf_nontrivial_stalk_subset_of_mono hx
    by_contra! hFG
    have := hFG.1
    have := hFG.2
    have := subsingleton_stalk_biprod (M := F) (N := G) (y := x)
    exact false_of_nontrivial_of_subsingleton ((F ⊞ G).presheaf.stalk x)

/-- **Isomorphisms over an open subscheme extend to roofs.** Let `F` be a coherent and `G` a
quasi-coherent module on a Noetherian scheme `X`, and `e : F|_U ≅ G|_U` an isomorphism over an open
subscheme. There are a coherent module `H`, supported in the union of the supports of `F` and `G`,
and morphisms `a : H ⟶ F` and `b : H ⟶ G` that are bijective on stalks at the points of `U` and
satisfy `b|_U = a|_U ≫ e`. -/
theorem exists_roof_of_restrict_iso (e : F.restrict j ≅ G.restrict j) :
    ∃ (H : X.Modules) (_ : H.IsFinitePresentation) (a : H ⟶ F) (b : H ⟶ G),
      (restrictFunctor j).map b = (restrictFunctor j).map a ≫ e.hom ∧
      (∀ x ∈ j.opensRange, Function.Bijective (a.stalkₗ x) ∧ Function.Bijective (b.stalkₗ x)) ∧
        ∀ x, Nontrivial (H.presheaf.stalk x) →
          Nontrivial (F.presheaf.stalk x) ∨ Nontrivial (G.presheaf.stalk x) := by
  obtain ⟨H, hH, a, b, ha, hab, hsupp⟩ := exists_roof_of_restrict_hom j e.hom
  have hb : IsIso ((restrictFunctor j).map b) := by
    rw [hab]
    infer_instance
  exact ⟨H, hH, a, b, hab, fun x hx ↦ ⟨a.stalkₗ_bijective_of_isIso_restrictFunctor_map j hx,
    b.stalkₗ_bijective_of_isIso_restrictFunctor_map j hx⟩, hsupp⟩

end AlgebraicGeometry.Scheme.Modules
