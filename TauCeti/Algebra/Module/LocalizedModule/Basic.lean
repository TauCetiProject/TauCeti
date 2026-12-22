/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Bijective localization maps, and shrinking the submonoid

If every element of a submonoid `S` of a commutative semiring `R` acts bijectively on an
`R`-module `M`, then localizing `M` at `S` changes nothing: the identity of `M` is a localization
map at `S`. Conversely, a localization map at `S` is bijective only if every element of `S` acts
invertibly.

A localization map at a submonoid `T` is also one at a smaller submonoid `S ≤ T`, as long as every
element of `T` has a multiple in `S`. This is the converse of Mathlib's
`IsLocalizedModule.of_exists_mul_mem`.

## Main statements

* `TauCeti.isLocalizedModule_id_of_bijective_smul`: if every element of a submonoid `S` acts
  bijectively, the identity is a localization map at `S`.
* `IsLocalizedModule.of_isLocalizedModule_of_le_of_exists_mul_mem`: a localization map at `T` is
  one at `S ≤ T` when every element of `T` has a multiple in `S`.
* `IsLocalizedModule.bijective_iff_forall_isUnit`: a localization map at `S` is bijective exactly
  when every element of `S` acts invertibly on its source.
* `IsLocalizedModule.isUnit_algebraMap_end`: an element acting invertibly on a module acts
  invertibly on its localizations.
-/

public section

namespace TauCeti

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If every element of a submonoid `S` acts bijectively on `M`, the identity of `M` is a
localization map at `S`. -/
theorem isLocalizedModule_id_of_bijective_smul {S : Submonoid R}
    (h : ∀ s ∈ S, Function.Bijective fun x : M ↦ s • x) :
    IsLocalizedModule S (LinearMap.id : M →ₗ[R] M) where
  map_units s := by
    rw [Module.End.isUnit_iff, funext (Module.algebraMap_end_apply R R M (s : R))]
    exact h s s.property
  surj x := ⟨⟨x, 1⟩, by simp⟩
  exists_of_eq hxy := ⟨1, by simpa using hxy⟩

end TauCeti

namespace IsLocalizedModule

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

/-- **Shrinking the submonoid of a localization.** If `S ≤ T` and every element of `T` has a
multiple in `S`, a localization map at `T` is also one at `S`. This is the converse of
`IsLocalizedModule.of_exists_mul_mem`. -/
theorem of_isLocalizedModule_of_le_of_exists_mul_mem (S T : Submonoid R) (h : S ≤ T)
    (h' : ∀ t : T, ∃ m : R, m * t ∈ S)
    (f : M →ₗ[R] M') [IsLocalizedModule T f] :
    IsLocalizedModule S f where
  map_units s := IsLocalizedModule.map_units f ⟨s, h s.property⟩
  surj y := by
    obtain ⟨⟨x, t⟩, e⟩ := IsLocalizedModule.surj T f y
    obtain ⟨m, hm⟩ := h' t
    exact ⟨⟨m • x, ⟨_, hm⟩⟩, by simp [Submonoid.smul_def, mul_smul, ← e]⟩
  exists_of_eq {x₁ x₂} e := by
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := T) (f := f) e
    obtain ⟨m, hm⟩ := h' c
    exact ⟨⟨_, hm⟩, by simpa [Submonoid.smul_def, mul_smul] using congr(m • $hc)⟩

/-- A localization map `f : M → M'` at `S` is bijective exactly when every element of `S` acts
invertibly on `M`. -/
theorem bijective_iff_forall_isUnit (S : Submonoid R) (f : M →ₗ[R] M')
    [IsLocalizedModule S f] :
    Function.Bijective f ↔ ∀ s : S, IsUnit (algebraMap R (Module.End R M) s) := by
  refine ⟨fun hf s ↦ ?_, fun h ↦ ?_⟩
  · have hs := (Module.End.isUnit_iff _).1 (map_units f s)
    rw [Module.End.isUnit_iff, ← Function.Bijective.of_comp_iff' hf]
    convert hs.comp hf using 1
    ext x
    simp
  · have := TauCeti.isLocalizedModule_id_of_bijective_smul (M := M) (S := S) fun s hs ↦
      (Module.End.isUnit_iff _).1 (h ⟨s, hs⟩)
    convert (linearEquiv S (LinearMap.id : M →ₗ[R] M) f).bijective using 1
    ext x
    simpa using (linearEquiv_apply S (LinearMap.id : M →ₗ[R] M) f x).symm

/-- If `r` acts invertibly on `M`, it acts invertibly on every localization of `M`. -/
theorem isUnit_algebraMap_end (S : Submonoid R) (f : M →ₗ[R] M') [IsLocalizedModule S f] {r : R}
    (h : IsUnit (algebraMap R (Module.End R M) r)) :
    IsUnit (algebraMap R (Module.End R M') r) := by
  rw [Module.End.isUnit_iff] at h ⊢
  have : algebraMap R (Module.End R M') r = map S f f (algebraMap R (Module.End R M) r) := by
    rw [Module.algebraMap_end_eq_smul_id, Module.algebraMap_end_eq_smul_id, map_smul, map_id]
  rw [this]
  exact ⟨map_injective S f f _ h.1, map_surjective S f f _ h.2⟩

end IsLocalizedModule
