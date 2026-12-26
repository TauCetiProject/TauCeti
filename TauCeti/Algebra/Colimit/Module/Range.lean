/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module

/-!
# Stage representatives and ranges in direct limits of modules

For a directed system of modules `(Gᵢ, fᵢⱼ)` over a directed preorder, every element of Mathlib's
`Module.DirectLimit G f` comes from a stage beyond any given index
(`Module.DirectLimit.exists_of_ge`), an element of a stage vanishes in the direct limit exactly
when it vanishes at some later stage (`Module.DirectLimit.of_eq_zero_iff`), and the canonical maps
are injective when the transition maps are (`Module.DirectLimit.of_injective`). The linear map
`Module.DirectLimit.lift` induced by a compatible family `gᵢ : Gᵢ → P` has as range the union of
the ranges of the `gᵢ` (`Module.DirectLimit.range_lift`). As a submodule, its range is the
supremum of the ranges of the `gᵢ` over any index preorder
(`Module.DirectLimit.range_lift_eq_iSup`).
-/

public section

namespace Module.DirectLimit

variable {R : Type*} [Semiring R] {ι : Type*} [Preorder ι] [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)] {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}

/-- Every element of a direct limit over a directed index comes from a stage beyond any given
index. -/
theorem exists_of_ge [IsDirectedOrder ι] (i : ι) (z : Module.DirectLimit G f) :
    ∃ j, i ≤ j ∧ ∃ x, of R ι G f j x = z := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, x, rfl⟩ := exists_of z
  obtain ⟨j, hkj, hij⟩ := directed_of (· ≤ ·) k i
  exact ⟨j, hij, f k j hkj x, of_f⟩

/-- An element of a stage of a directed system of modules vanishes in the direct limit exactly
when its image at some later stage vanishes. -/
theorem of_eq_zero_iff [IsDirectedOrder ι] [DirectedSystem G (f · · ·)] {i : ι} {x : G i} :
    of R ι G f i x = 0 ↔ ∃ j, ∃ h : i ≤ j, f i j h x = 0 :=
  ⟨of.zero_exact, fun ⟨_, h, hx⟩ ↦ by rw [← of_f (hij := h), hx, map_zero]⟩

/-- If the transition maps of a directed system of modules are injective, then so are the
canonical maps into its direct limit. -/
theorem of_injective [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    (hf : ∀ i j h, Function.Injective (f i j h)) (i : ι) :
    Function.Injective (of R ι G f i) := fun x y hxy ↦ by
  obtain ⟨j, hij, h⟩ := exists_eq_of_of_eq hxy
  exact hf i j hij h

variable {P : Type*} [AddCommMonoid P] [Module R P] (g : ∀ i, G i →ₗ[R] P)
  (Hg : ∀ i j hij x, g j (f i j hij x) = g i x)

/-- The range of the linear map induced by a compatible family is the union of the ranges of the
members of the family. -/
theorem range_lift [Nonempty ι] [IsDirectedOrder ι] :
    Set.range (lift R ι G f g Hg) = ⋃ i, Set.range (g i) := by
  ext y
  simp only [Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨i, x, rfl⟩ := exists_of z
    exact ⟨i, x, (lift_of g Hg x).symm⟩
  · rintro ⟨i, x, rfl⟩
    exact ⟨of R ι G f i x, lift_of g Hg x⟩

/-- The range of the linear map induced by a compatible family is the supremum of the ranges of
the members of the family. The index need not be directed: the family factors through the
supremum, and so does the induced map. -/
theorem range_lift_eq_iSup :
    LinearMap.range (lift R ι G f g Hg) = ⨆ i, LinearMap.range (g i) := by
  set M := ⨆ i, LinearMap.range (g i)
  have hM (i : ι) (x : G i) : g i x ∈ M := Submodule.mem_iSup_of_mem i ⟨x, rfl⟩
  have hlift : lift R ι G f g Hg = M.subtype ∘ₗ lift R ι G f
      (fun i ↦ (g i).codRestrict M (hM i)) (fun i j hij x ↦ Subtype.ext (Hg i j hij x)) :=
    hom_ext fun i ↦ LinearMap.ext fun x ↦ by simp
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rintro _ ⟨z, rfl⟩
    rw [hlift]
    exact Subtype.prop _
  · rintro _ ⟨x, rfl⟩
    exact ⟨of R ι G f i x, lift_of g Hg x⟩

end Module.DirectLimit
