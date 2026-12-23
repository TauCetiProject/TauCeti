/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.HomGluing
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated

/-!
# Gluing along free generators

A global section `s` of a sheaf of modules `M` on a scheme `X` is a *free generator* of `M` when
the corresponding morphism `𝒪_X ⟶ M` is an isomorphism, that is, when
`IsIso (M.unitHomEquivTop.symm s)` holds. Morphisms out of `M` are then determined by their value
on `s` (`AlgebraicGeometry.Scheme.Modules.hom_ext_of_epi_unitHomEquivTop_symm`).

Let `gᵢ : Uᵢ ⟶ X` be an fpqc covering family and `M`, `N` quasi-coherent modules on `X` with free
generators `sᵢ` of `gᵢ^* M` and `tᵢ` of `gᵢ^* N`. If on every fibre product `Uᵢ ×_X Uⱼ` the
generators `sᵢ`, `sⱼ` and the generators `tᵢ`, `tⱼ` differ by the same function, then there is a
unique isomorphism `M ≅ N` carrying every `sᵢ` to `tᵢ`: line bundles with the same transition
functions are canonically isomorphic. Restrictions to the fibre products are taken by
`AlgebraicGeometry.Scheme.Modules.bigSectionsRestrictLE`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.existsUnique_hom_app_eq_of_ofArrows_mem_fpqcTopology` and
  `TauCeti.AlgebraicGeometry.Descent.existsUnique_iso_app_eq_of_ofArrows_mem_fpqcTopology`:
  morphisms and isomorphisms glue along local free generators with equal transition functions.

## References

* The Stacks Project, Proposition 35.5.2 (023T), descent of quasi-coherent modules along fpqc
  coverings.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory

universe u v

namespace TauCeti.AlgebraicGeometry.Descent

open Scheme.Modules

/-- **Morphisms glue along free generators.** Let `gᵢ : Uᵢ ⟶ X` be an fpqc covering family, let
`sᵢ` be free generators of `gᵢ^* M` and `tᵢ` global sections of `gᵢ^* N`. If on every fibre product
`Uᵢ ×_X Uⱼ` there is a function `r` with `sᵢ = r sⱼ` and `tᵢ = r tⱼ`, there is a unique morphism
`M ⟶ N` whose pullbacks carry `sᵢ` to `tᵢ`. -/
theorem existsUnique_hom_app_eq_of_ofArrows_mem_fpqcTopology {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] {ι : Type v} {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X)
    (hg : Sieve.ofArrows U g ∈ Scheme.fpqcTopology X)
    (s : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj M, ⊤))
    (t : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj N, ⊤))
    (hs : ∀ i, IsIso (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (s i)))
    (h : ∀ i j, ∃ r : Γ(pullback (g i) (g j), ⊤),
      bigSectionsRestrictLE M (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s i) =
        r • bigSectionsRestrictLE M (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s j) ∧
      bigSectionsRestrictLE N (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t i) =
        r • bigSectionsRestrictLE N (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t j)) :
    ∃! θ : M ⟶ N, ∀ i, ((Scheme.Modules.pullback (g i)).map θ).app ⊤ (s i) = t i := by
  let φ (i : ι) : (Scheme.Modules.pullback (g i)).obj M ⟶ (Scheme.Modules.pullback (g i)).obj N :=
    inv (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (s i)) ≫
      Equiv.symm (unitHomEquivTop _) (t i)
  have hφ (i : ι) : (φ i).app ⊤ (s i) = t i := by
    have := hs i
    have h := unitHomEquivTop_comp _ (Equiv.symm (unitHomEquivTop _) (s i)) (φ i)
    rw [Equiv.apply_symm_apply] at h
    rw [← h, ← Equiv.eq_symm_apply]
    exact IsIso.hom_inv_id_assoc (C := (U i).Modules) _ _
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology (M := M)
    (N := N) g hg φ fun i j ↦ by
      have := isIso_unitHomEquivTop_symm_pullbackSectionsLE (pullback.fst (g i) (g j)) (s i) (hs i)
      refine hom_ext_of_epi_unitHomEquivTop_symm
        ((pullback.fst (g i) (g j)).pullbackSectionsLE _ ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s i))
        (IsIso.epi_of_iso (C := (pullback (g i) (g j)).Modules) _) ?_
      obtain ⟨r, hr, hr'⟩ := h i j
      have hs' := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE_eq_smul
        pullback.condition M (s i) (s j) r hr
      have ht' := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE_eq_smul
        pullback.condition N (t i) (t j) r hr'
      rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        hs', Hom.app_smul, Scheme.Hom.pullbackSectionsLE_naturality,
        Scheme.Hom.pullbackSectionsLE_naturality, hφ, hφ, ht']
  refine ⟨θ, fun i ↦ by rw [hθ, hφ], fun θ' hθ' ↦ huniq θ' fun i ↦ ?_⟩
  have := hs i
  exact hom_ext_of_epi_unitHomEquivTop_symm (s i) (IsIso.epi_of_iso (C := (U i).Modules) _)
    ((hθ' i).trans (hφ i).symm)

/-- **Isomorphisms glue along free generators.** Let `gᵢ : Uᵢ ⟶ X` be an fpqc covering family, and
let `sᵢ` and `tᵢ` be free generators of `gᵢ^* M` and `gᵢ^* N`. If on every fibre product
`Uᵢ ×_X Uⱼ` there is a function `r` with `sᵢ = r sⱼ` and `tᵢ = r tⱼ`, there is a unique isomorphism
`M ≅ N` whose pullbacks carry `sᵢ` to `tᵢ`. -/
theorem existsUnique_iso_app_eq_of_ofArrows_mem_fpqcTopology {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] {ι : Type v} {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X)
    (hg : Sieve.ofArrows U g ∈ Scheme.fpqcTopology X)
    (s : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj M, ⊤))
    (t : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj N, ⊤))
    (hs : ∀ i, IsIso (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (s i)))
    (ht : ∀ i, IsIso (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (t i)))
    (h : ∀ i j, ∃ r : Γ(pullback (g i) (g j), ⊤),
      bigSectionsRestrictLE M (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s i) =
        r • bigSectionsRestrictLE M (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s j) ∧
      bigSectionsRestrictLE N (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t i) =
        r • bigSectionsRestrictLE N (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t j)) :
    ∃! θ : M ≅ N, ∀ i, ((Scheme.Modules.pullback (g i)).map θ.hom).app ⊤ (s i) = t i := by
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_hom_app_eq_of_ofArrows_mem_fpqcTopology g hg s t hs h
  have : IsIso θ := Hom.isIso_of_fpqc θ g hg fun i ↦ by
    have := hs i
    have h : Equiv.symm (unitHomEquivTop _) (s i) ≫ (Scheme.Modules.pullback (g i)).map θ =
        Equiv.symm (unitHomEquivTop _) (t i) := by
      rw [Equiv.eq_symm_apply, unitHomEquivTop_comp, Equiv.apply_symm_apply, hθ]
    have : IsIso (C := (U i).Modules)
        (Equiv.symm (unitHomEquivTop _) (s i) ≫ (Scheme.Modules.pullback (g i)).map θ) :=
      h ▸ ht i
    exact IsIso.of_isIso_comp_left (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (s i)) _
  exact ⟨asIso θ, hθ, fun χ hχ ↦ Iso.ext (huniq _ hχ)⟩

end TauCeti.AlgebraicGeometry.Descent
