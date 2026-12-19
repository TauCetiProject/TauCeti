/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Precomp
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Domain
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Holomorphic pullback to the punctured complex plane

Restriction from entire functions on `ℂ` to holomorphic functions on `{p}ᶜ` is injective by the
identity theorem. Its image is proper because `(z - p)⁻¹` has no entire extension. The algebra
equivalence between sections over an open set and global sections on its subtype identifies
this restriction with global pullback along the inclusion.

## Main results

* `TauCeti.holomorphicStructureSheaf.restrictAlgHom_compl_singleton_injective` and
  `TauCeti.holomorphicStructureSheaf.not_surjective_restrictAlgHom_compl_singleton`: restriction
  to the punctured plane is injective with proper image.
* `TauCeti.holomorphicStructureSheaf.precompTopAlgHom_compl_singleton_injective` and
  `TauCeti.holomorphicStructureSheaf.not_surjective_precompTopAlgHom_compl_singleton`: the
  corresponding properties of global pullback along the inclusion.
-/

public noncomputable section

open Opposite Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

/-- Restricting entire functions on `ℂ` to the punctured plane `{p}ᶜ` is injective. -/
theorem restrictAlgHom_compl_singleton_injective (p : ℂ) :
    Function.Injective
      (restrictAlgHom 𝓘(ℂ) (le_top : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) ≤ ⊤)) :=
  restrictAlgHom_injective_of_isPreconnected 𝓘(ℂ) le_top isPreconnected_univ
    ⟨p + 1, by simp⟩

/-- Global pullback of holomorphic functions along the inclusion `{p}ᶜ → ℂ` is injective. -/
theorem precompTopAlgHom_compl_singleton_injective (p : ℂ) :
    Function.Injective
      (precompTopAlgHom 𝓘(ℂ) (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)
        Subtype.val contMDiff_subtypeVal) := by
  rw [← openTopSectionsAlgEquiv_comp_restrictAlgHom_top, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
  exact (openTopSectionsAlgEquiv 𝓘(ℂ) _).injective.comp
    (restrictAlgHom_compl_singleton_injective p)

/-- Restricting entire functions on `ℂ` to the punctured plane `{p}ᶜ` is not surjective: `(z - p)⁻¹`
is holomorphic on `{p}ᶜ` and is not the restriction of any entire function. -/
theorem not_surjective_restrictAlgHom_compl_singleton (p : ℂ) :
    ¬ Function.Surjective
      (restrictAlgHom 𝓘(ℂ) (le_top : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) ≤ ⊤)) := by
  let U : Opens ℂ := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  let s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) :=
    ofContMDiff (fun z : (⊤ : Opens ℂ) ↦ z.val - p)
      ((contDiffOn_id.sub contDiffOn_const).contMDiff_comp_subtypeVal)
  let t : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
    ofContMDiff (fun z : U ↦ (z.val - p)⁻¹)
      (((contDiffOn_id.sub contDiffOn_const).inv
        fun z hz ↦ sub_ne_zero.2 hz).contMDiff_comp_subtypeVal)
  intro hsurj
  obtain ⟨g, hg⟩ := hsurj t
  have hmul : restrictAlgHom 𝓘(ℂ) (le_top : U ≤ ⊤) (s * g) =
      restrictAlgHom 𝓘(ℂ) (le_top : U ≤ ⊤) 1 := by
    rw [map_mul, map_one, hg]
    ext z
    rw [mul_apply, restrictAlgHom_apply, one_apply]
    exact (congrArg₂ (· * ·) (ofContMDiff_apply (I := 𝓘(ℂ)) _ _ _)
      (ofContMDiff_apply (I := 𝓘(ℂ)) _ _ z)).trans (mul_inv_cancel₀ (sub_ne_zero.2 z.property))
  have hsg := restrictAlgHom_compl_singleton_injective p hmul
  have hp := congrArg (fun f : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) ↦ f ⟨p, trivial⟩)
    hsg
  have hs0 : s ⟨p, trivial⟩ = 0 :=
    (ofContMDiff_apply (I := 𝓘(ℂ)) _ _ ⟨p, trivial⟩).trans (sub_self p)
  rw [mul_apply, one_apply, hs0, zero_mul] at hp
  exact zero_ne_one hp

/-- Global pullback of holomorphic functions along the inclusion `{p}ᶜ → ℂ` is not surjective. -/
theorem not_surjective_precompTopAlgHom_compl_singleton (p : ℂ) :
    ¬ Function.Surjective
      (precompTopAlgHom 𝓘(ℂ) (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)
        Subtype.val contMDiff_subtypeVal) := by
  rw [← openTopSectionsAlgEquiv_comp_restrictAlgHom_top, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
  intro hsurj
  apply not_surjective_restrictAlgHom_compl_singleton p
  intro t
  obtain ⟨g, hg⟩ := hsurj (openTopSectionsAlgEquiv 𝓘(ℂ) _ t)
  exact ⟨g, (openTopSectionsAlgEquiv 𝓘(ℂ) _).injective hg⟩

end TauCeti.holomorphicStructureSheaf
