/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Realizing a subquotient as an essential submodule of a quotient

Given a quotient of a submodule of a module, one can choose a quotient of the ambient
module in which the given subquotient embeds essentially. In particular a simple
subquotient becomes the simple socle of such a quotient. The construction uses a pushout
and a maximal disjoint submodule, so all objects stay in the original module universe.

## References

* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Lemma 2.3(1), for the simple subquotient case.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ModuleCat

universe u v

variable {R : Type u} [Ring R] {N M L : ModuleCat.{v} R}

/-- An embedding of modules becomes essential in a suitable quotient of its target. -/
theorem exists_epi_isEssentialMono_comp (s : L ⟶ M) [Mono s] :
    ∃ (X : ModuleCat.{v} R) (q : M ⟶ X), Epi q ∧ IsEssentialMono (s ≫ q) := by
  obtain ⟨K, hK⟩ := zorn_le₀ {K : Submodule R M | Disjoint (LinearMap.range s.hom) K}
    (fun c hcS hc ↦
      ⟨sSup c, hc.directedOn.disjoint_sSup_right.mpr fun _ hL ↦ hcS hL, fun _ hz ↦ le_sSup hz⟩)
  refine ⟨of R (M ⧸ K), ofHom K.mkQ, inferInstance, ?_⟩
  rw [isEssentialMono_iff, hom_comp, hom_ofHom]
  constructor
  · intro x y hxy
    apply (mono_iff_injective s).1 inferInstance
    have hd : Disjoint (LinearMap.range s.hom) (LinearMap.ker K.mkQ) := by
      rw [Submodule.ker_mkQ]
      exact hK.prop
    exact (LinearMap.disjoint_ker_iff_injOn.mp hd)
      (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _) hxy
  · have h := isEssential_range_mkQ_comp_subtype hK
    rwa [LinearMap.range_comp, Submodule.range_subtype, ← LinearMap.range_comp] at h

/-- Realize a quotient of a submodule as an essential submodule of a quotient of the
ambient module, compatibly with the original maps. -/
theorem exists_epi_isEssentialMono_of_mono_epi (f : N ⟶ M) (g : N ⟶ L) [Mono f] [Epi g] :
    ∃ (X : ModuleCat.{v} R) (q : M ⟶ X) (s : L ⟶ X),
      Epi q ∧ IsEssentialMono s ∧ f ≫ q = g ≫ s := by
  obtain ⟨X, p, hp, hs⟩ := exists_epi_isEssentialMono_comp (pushout.inr f g)
  exact ⟨X, pushout.inl f g ≫ p, pushout.inr f g ≫ p, inferInstance, hs,
    pushout.condition_assoc p⟩

end ModuleCat
