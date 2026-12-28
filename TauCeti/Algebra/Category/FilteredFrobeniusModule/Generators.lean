/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Testing generation and filtered Frobenius morphisms on generators

For generators adapted to the filtration, one need only check the divided Frobenius at
one weight per generator. This is the reduction to a system of coordinate equations used in
J.-M. Fontaine, *Schémas propres et lisses sur Z*, §3.4. The generators need not be a basis
over the coefficient ring: in particular they can be a residue-field basis of a torsion object.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

variable {W : Type*} [CommRing W] {σ : W →+* W} {ϖ : W}
  {M N : FilteredFrobeniusModule σ ϖ} {ι : Type*} {e : ι → M} {w : ι → ℤ}

/-- A generator of a filtration given by weights belongs to the step at its own weight. -/
theorem mem_fil_of_fil_eq_span (hspan : ∀ i, M.fil i = Submodule.span W (e '' {t | i ≤ w t}))
    (t : ι) : e t ∈ M.fil (w t) := by
  rw [hspan]
  exact Submodule.subset_span ⟨t, Set.mem_ofPred.2 le_rfl, rfl⟩

/-- Generators adapted to the filtration span the underlying module. -/
theorem span_range_eq_top_of_fil_eq_span
    (hspan : ∀ i, M.fil i = Submodule.span W (e '' {t | i ≤ w t})) :
    Submodule.span W (Set.range e) = ⊤ := by
  refine top_le_iff.mp (M.iSup_fil ▸ iSup_le fun i => ?_)
  rw [hspan]
  exact Submodule.span_mono (Set.image_subset_range _ _)

/-- Generation can be tested using only the divided Frobenius at each generator's weight.
No surjectivity of the scalar endomorphism is needed. -/
theorem isGenerating_iff_of_fil_eq_span
    (hspan : ∀ i, M.fil i = Submodule.span W (e '' {t | i ≤ w t})) :
    M.IsGenerating ↔ Submodule.span W (Set.range fun t =>
      M.phi (w t) ⟨e t, mem_fil_of_fil_eq_span hspan t⟩) = ⊤ := by
  rw [isGenerating_iff]
  apply iff_of_eq
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ hx
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hx
    let P := Submodule.span W (Set.range fun t =>
      M.phi (w t) ⟨e t, mem_fil_of_fil_eq_span hspan t⟩)
    suffices ⊤ ≤ P.comap (M.phi i) from this (Submodule.mem_top (x := x))
    have htop : Submodule.span W ((↑) ⁻¹' (e '' {t | i ≤ w t}) : Set (M.fil i)) = ⊤ := by
      rw [hspan]
      exact Submodule.span_span_coe_preimage
    rw [← htop, Submodule.span_le]
    rintro ⟨y, hy⟩ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap,
      M.phi_eq_pow_toNat_smul ht (mem_fil_of_fil_eq_span hspan t)]
    exact P.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨t, rfl⟩
    exact Set.mem_iUnion.mpr ⟨w t, _, rfl⟩

/-- Filtered Frobenius morphisms agreeing on a spanning family are equal. -/
theorem hom_ext_of_span_range_eq_top (hspan : Submodule.span W (Set.range e) = ⊤)
    {f g : M ⟶ N} (h : ∀ t, f.hom (e t) = g.hom (e t)) : f = g :=
  hom_ext (LinearMap.ext_on_range hspan h)

/-- If a linear map `g` realizes prescribed values on a spanning family, those values determine
a unique filtered Frobenius morphism iff `g` belongs to `homAddSubgroup M N`. -/
theorem existsUnique_hom_apply_eq_iff_of_span_range_eq_top
    (hspan : Submodule.span W (Set.range e) = ⊤) {g : M →ₗ[W] N} {y : ι → N}
    (hg : ∀ t, g (e t) = y t) :
    (∃! f : M ⟶ N, ∀ t, f.hom (e t) = y t) ↔ g ∈ homAddSubgroup M N := by
  constructor
  · rintro ⟨f, hf, -⟩
    have heq : f.hom = g := LinearMap.ext_on_range hspan fun t => (hf t).trans (hg t).symm
    rw [← heq]
    exact f.hom_mem_homAddSubgroup
  · intro hmem
    refine ⟨homOfMem hmem, ?_, fun f hf => hom_ext_of_span_range_eq_top hspan ?_⟩
    · intro t; rw [hom_homOfMem, hg]
    · intro t; rw [hom_homOfMem, hf, hg]

/-- A linear map is a filtered Frobenius morphism iff it respects the filtration and commutes
with `φ` on each generator at its assigned weight, provided the generators of weight at least
`i` span `Filⁱ M` for every `i`. -/
theorem mem_homAddSubgroup_iff_of_fil_eq_span
    (hspan : ∀ i, M.fil i = Submodule.span W (e '' {t | i ≤ w t})) {f : M →ₗ[W] N} :
    f ∈ homAddSubgroup M N ↔ ∀ t, ∃ h : f (e t) ∈ N.fil (w t),
      f (M.phi (w t) ⟨e t, mem_fil_of_fil_eq_span hspan t⟩) = N.phi (w t) ⟨f (e t), h⟩ := by
  rw [mem_homAddSubgroup]
  refine ⟨fun hf t => hf _ _ (mem_fil_of_fil_eq_span hspan t), fun hf i x hx => ?_⟩
  have hfil : M.fil i ≤ (N.fil i).comap f := by
    rw [hspan, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact N.fil_antitone ht (hf t).choose
  have htop : Submodule.span W ((↑) ⁻¹' (e '' {t | i ≤ w t}) : Set (M.fil i)) = ⊤ := by
    rw [hspan]
    exact Submodule.span_span_coe_preimage
  have hcomm : f.comp (M.phi i) = (N.phi i).comp (f.restrict fun _ h => hfil h) := by
    apply LinearMap.ext_on htop
    rintro ⟨y, hy⟩ ⟨t, ht, rfl⟩
    obtain ⟨h, hφ⟩ := hf t
    simp only [LinearMap.comp_apply, LinearMap.restrict_apply]
    rw [M.phi_eq_pow_toNat_smul ht (mem_fil_of_fil_eq_span hspan t),
      N.phi_eq_pow_toNat_smul ht h, map_smul, hφ]
  exact ⟨hfil hx, LinearMap.congr_fun hcomm ⟨x, hx⟩⟩

end TauCeti.FilteredFrobeniusModule
