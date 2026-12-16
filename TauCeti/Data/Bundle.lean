/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Bundle

/-!
# Fibre-preserving maps of total spaces

A map of total spaces `Bundle.TotalSpace F₁ E₁ → Bundle.TotalSpace F₂ E₂` covering the identity of
the base is determined by its fibre maps `E₁ x → E₂ x`. It is bijective exactly when each of
its fibre maps is (`TauCeti.bijective_totalSpace_map_iff`).

A family of fibre maps `V (τ x) → V x` indexed by their target points, over an involution `τ` of
the base, induces a map of total spaces covering `τ` (`TauCeti.bundleReflectionMap`). It sends
the graph of a section `σ` composed with `τ` to the graph of the section `x ↦ L x (σ (τ x))`
(`TauCeti.bundleReflectionMap_comp_section`). No topology or linear structure is involved.
-/

public section

open Bundle

namespace Bundle.TotalSpace

/-- A map into the total space over a given map to the base is a family in those fibres. -/
theorem exists_section_eq_of_proj_eq {X B F : Type*} {E : B → Type*}
    (f : X → B) (y : X → TotalSpace F E) (h : ∀ t, f t = (y t).proj) :
    ∃ q : ∀ t, E (f t), (fun t ↦ TotalSpace.mk' F (f t) (q t)) = y := by
  rw [funext h]
  exact ⟨fun t ↦ (y t).snd, rfl⟩

end Bundle.TotalSpace

namespace TauCeti

/-- A fibre-preserving map of total spaces is bijective exactly when each of its fibre maps is. -/
theorem bijective_totalSpace_map_iff {B F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    {ϕ : ∀ x, E₁ x → E₂ x} :
    Function.Bijective (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd)) ↔
      ∀ x, Function.Bijective (ϕ x) := by
  refine ⟨fun h x ↦ ⟨fun v w hvw ↦ TotalSpace.mk_inj.1 (h.1 (by simp [hvw])), fun w ↦ ?_⟩,
    fun h ↦ ⟨fun ⟨x, v⟩ ⟨y, w⟩ hvw ↦ ?_, fun ⟨x, w⟩ ↦ ⟨⟨x, (h x).2 w |>.choose⟩, ?_⟩⟩⟩
  · obtain ⟨⟨y, v⟩, hp⟩ := h.2 ⟨x, w⟩
    obtain rfl : y = x := congrArg TotalSpace.proj hp
    exact ⟨v, TotalSpace.mk_inj.1 hp⟩
  · obtain rfl : x = y := congrArg TotalSpace.proj hvw
    simp only [TotalSpace.mk_inj] at hvw
    rw [(h x).1 hvw]
  · simp [((h x).2 w).choose_spec]

section Reflection

variable {M F : Type*} {V : M → Type*}

variable (F) in
/-- The total-space map of a fibrewise lift over a base involution, with the fibre maps indexed
by their target points. -/
def bundleReflectionMap (τ : M → M) (hτ : Function.Involutive τ) (L : ∀ x, V (τ x) → V x)
    (z : TotalSpace F V) : TotalSpace F V :=
  ⟨τ z.proj, L (τ z.proj) (cast (congrArg V (hτ z.proj)).symm z.snd)⟩

/-- The total-space lift applies the fibre map at the reflected base point. -/
theorem bundleReflectionMap_apply (τ : M → M) (hτ : Function.Involutive τ)
    (L : ∀ x, V (τ x) → V x) (z : TotalSpace F V) :
    bundleReflectionMap F τ hτ L z =
      ⟨τ z.proj, L (τ z.proj) (cast (congrArg V (hτ z.proj)).symm z.snd)⟩ :=
  (rfl)

@[simp]
theorem bundleReflectionMap_proj (τ : M → M) (hτ : Function.Involutive τ)
    (L : ∀ x, V (τ x) → V x) (z : TotalSpace F V) :
    (bundleReflectionMap F τ hτ L z).proj = τ z.proj :=
  (rfl)

@[simp]
theorem bundleReflectionMap_mk (τ : M → M) (hτ : Function.Involutive τ)
    (L : ∀ x, V (τ x) → V x) (x : M) (v : V (τ x)) :
    bundleReflectionMap F τ hτ L ⟨τ x, v⟩ = ⟨x, L x v⟩ := by
  have h (y : M) (hy : y = x) :
      (⟨y, L y (cast (congrArg (V ∘ τ) hy).symm v)⟩ : TotalSpace F V) = ⟨x, L x v⟩ := by
    cases hy
    rfl
  exact h _ (hτ x)

/-- The lift of the graph of a section precomposed with the involution is the graph of the
reflected section `x ↦ L x (σ (τ x))`. -/
theorem bundleReflectionMap_comp_section (τ : M → M) (hτ : Function.Involutive τ)
    (L : ∀ x, V (τ x) → V x) (σ : ∀ x, V x) :
    bundleReflectionMap F τ hτ L ∘ (fun x ↦ TotalSpace.mk' F x (σ x)) ∘ τ =
      fun x ↦ TotalSpace.mk' F x (L x (σ (τ x))) := by
  funext x
  exact bundleReflectionMap_mk τ hτ L x (σ (τ x))

end Reflection

end TauCeti
