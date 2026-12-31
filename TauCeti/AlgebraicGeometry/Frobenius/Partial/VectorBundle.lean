/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Modules
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Descent of vector bundles along the partial Frobenius

Let `k` be a finite field with `q` elements, `X` a scheme over `k`, `Ω` a `k`-algebra and
`g : P = X ×_k Spec Ω ⟶ X` the projection. The partial Frobenius `φ = id × Frob_Ω` of `P` satisfies
`φ ≫ g = g`, so the pullback `g^* E` of a vector bundle on `X` has a canonical isomorphism
`φ^* g^* E ≅ g^* E`. This file gives the forms for vector bundles of the results on sheaves of
modules in `TauCeti.AlgebraicGeometry.Frobenius.Partial.Modules`. The sheaf on `X` obtained there is
finite locally free, since `g` is an fpqc cover.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_pullback_map_eq_of_partialFrobenius`:
  morphisms compatible with the partial Frobenius come from `X`, if the spectrum of `Ω` is
  connected.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_pullback_iso_of_partialFrobenius`:
  vector bundles with a Frobenius isomorphism come from `X`, if `X` is proper and `Ω` is a separably
  closed field.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

namespace FiniteLocallyFreeSheaf

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [CharP k p] {a : ℕ}
  (ha : Nat.card k = p ^ a) {P X : Scheme.{u}} [X.Over (Spec (.of k))] {g : P ⟶ X}

/-- **Full faithfulness.** Let `k` be a finite field and `Ω` a `k`-algebra with connected spectrum.
A morphism `g^* E ⟶ g^* E'` between the pullbacks to `P = X ×_k Spec Ω` of finite locally free
sheaves on `X` that is compatible with the partial Frobenius is the pullback of a morphism
`E ⟶ E'`. -/
theorem exists_pullback_map_eq_of_partialFrobenius [CommRing Ω]
    [PreconnectedSpace (PrimeSpectrum Ω)] [Algebra k Ω] [P.Over (Spec (.of Ω))]
    (H : IsPullback g (P ↘ Spec (.of Ω)) (X ↘ Spec (.of k)) (Spec.algebraMap k Ω))
    {E E' : FiniteLocallyFreeSheaf X} (β : (pullback g).obj E ⟶ (pullback g).obj E')
    (hβ : (pullback (partialFrobenius H ha)).map β ≫
        (pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E' =
      (pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E ≫ β) :
    ∃ u : E ⟶ E', (pullback g).map u = β := by
  replace hβ := congr(($hβ).hom)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullback_map_hom, pullbackCompIsoOfEq_hom_app_hom, pullbackCompIsoOfEq_hom_app_hom] at hβ
  obtain ⟨u, hu⟩ := Scheme.Modules.exists_pullback_map_eq_of_partialFrobenius ha H
    (E := E.obj) (E' := E'.obj)
    (eqToHom (pullback_obj_obj g E).symm ≫ β.hom ≫ eqToHom (pullback_obj_obj g E')) (by
      have h' := (eqToHom (X := (Scheme.Modules.pullback (partialFrobenius H ha)).obj
        ((Scheme.Modules.pullback g).obj E.obj)) (by simp only [pullback_obj_obj]) ≫= hβ) =≫
          eqToHom (pullback_obj_obj g E')
      simpa [eqToHom_map] using h')
  refine ⟨ObjectProperty.homMk u, ObjectProperty.hom_ext _ ?_⟩
  rw [pullback_map_hom, ObjectProperty.homMk_hom, hu]
  simp

/-- **Descent of vector bundles with a Frobenius isomorphism.** Let `X` be proper over a finite
field `k` and let `Ω` be a separably closed extension of `k`. A finite locally free sheaf `M` on
`P = X ×_k Spec Ω` with an isomorphism `ψ : φ^* M ≅ M`, for `φ` the partial Frobenius, is the
pullback `g^* E` of a finite locally free sheaf `E` on `X`, with its canonical isomorphism
`φ^* g^* E ≅ g^* E`. -/
theorem exists_pullback_iso_of_partialFrobenius [Field Ω] [IsSepClosed Ω] [Algebra k Ω]
    [IsProper (X ↘ Spec (.of k))] [P.Over (Spec (.of Ω))]
    (H : IsPullback g (P ↘ Spec (.of Ω)) (X ↘ Spec (.of k)) (Spec.algebraMap k Ω))
    {M : FiniteLocallyFreeSheaf P}
    (ψ : (pullback (partialFrobenius H ha)).obj M ⟶ M) [hψ : IsIso ψ] :
    ∃ (E : FiniteLocallyFreeSheaf X) (α : (pullback g).obj E ≅ M),
      (pullback (partialFrobenius H ha)).map α.hom ≫ ψ =
        (pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E ≫ α.hom := by
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsIso ψ.hom := inferInstanceAs (IsIso ((Scheme.Modules.isFiniteLocallyFree P).ι.map ψ))
  obtain ⟨E, _, α, hα⟩ := Scheme.Modules.exists_pullback_iso_of_partialFrobenius ha H
    (eqToHom (pullback_obj_obj _ M).symm ≫ ψ.hom)
  -- Finite local freeness descends along the fpqc cover `g`.
  have hE : Scheme.Modules.isFiniteLocallyFree X E :=
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
      (fun _ : Unit ↦ g) g.ofArrows_mem_fpqcTopology E).mpr fun _ ↦
        (Scheme.Modules.isFiniteLocallyFree P).prop_of_iso α.symm M.property
  refine ⟨⟨E, hE⟩, ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj g ⟨E, hE⟩) ≪≫ α),
    ObjectProperty.hom_ext _ ?_⟩
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullback_map_hom, pullbackCompIsoOfEq_hom_app_hom]
  simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom,
    Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← hα]

end FiniteLocallyFreeSheaf

end TauCeti.AlgebraicGeometry
