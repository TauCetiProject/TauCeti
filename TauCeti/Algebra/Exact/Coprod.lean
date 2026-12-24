/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Quotienting a linear map by the first column of a map of short exact sequences

Consider a commutative diagram of modules with short exact rows

```text
0 → M₁ --f₁--> M₂ --f₂--> M₃ → 0
    |i₁        |i₂        |i₃
0 → N₁ --g₁--> N₂ --g₂--> N₃ → 0
```

Adding the summand `N₁` to the source of `i₂` gives the map `i₂.coprod g₁ : M₂ × N₁ → N₂`,
`(m, n) ↦ i₂ m + g₁ n`. Its cokernel is the cokernel of `i₃`
(`Function.Exact.cokerCoprodEquiv`), so it is onto exactly when `i₃` is
(`Function.Exact.surjective_coprod_iff`), and its kernel is an extension of the kernel of `i₃` by
`M₁`: the sequence

`0 → M₁ → ker (i₂.coprod g₁) → ker i₃ → 0`,

with maps `a ↦ (f₁ a, -i₁ a)` and `(m, n) ↦ f₂ m`, is exact
(`LinearMap.toKerCoprod_injective`, `Function.Exact.exact_toKerCoprod_kerCoprodToKer`,
`Function.Exact.kerCoprodToKer_surjective`). In other words the complex
`M₁ → M₂ × N₁ → N₂` resolves `i₃ : M₃ → N₃`, with no condition on `i₁`: this is the statement that
the mapping cone of an injective map of complexes computes the homology of the quotient.
-/

public section

open Function LinearMap Submodule

variable {R M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [Ring R]
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
  [Module R M₁] [Module R M₂] [Module R M₃] [Module R N₁] [Module R N₂] [Module R N₃]
  {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {g₁ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃}
  {i₁ : M₁ →ₗ[R] N₁} {i₂ : M₂ →ₗ[R] N₂} {i₃ : M₃ →ₗ[R] N₃}

namespace Function.Exact

/-! ### The cokernel -/

/-- The range of `(m, n) ↦ i₂ m + g₁ n` is the preimage under `g₂` of the range of `i₃`. -/
theorem range_coprod_eq_comap (hg : Exact g₁ g₂) (hf₂ : Surjective f₂)
    (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) : range (i₂.coprod g₁) = (range i₃).comap g₂ := by
  have h₂' (m : M₂) : g₂ (i₂ m) = i₃ (f₂ m) := LinearMap.congr_fun h₂ m
  ext y
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨f₂ m, by simp [h₂', hg.apply_apply_eq_zero]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨m, rfl⟩ := hf₂ z
    obtain ⟨n, hn⟩ := (hg (y - i₂ m)).1 (by rw [map_sub, h₂', hz, sub_self])
    exact ⟨(m, n), by rw [coprod_apply, hn, add_sub_cancel]⟩

/-- **The cokernel.** For a map of short exact sequences, `g₂` identifies the cokernel of
`(m, n) ↦ i₂ m + g₁ n` with the cokernel of `i₃`. -/
noncomputable def cokerCoprodEquiv (hg : Exact g₁ g₂) (hf₂ : Surjective f₂) (hg₂ : Surjective g₂)
    (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) : (N₂ ⧸ range (i₂.coprod g₁)) ≃ₗ[R] N₃ ⧸ range i₃ :=
  LinearEquiv.ofBijective
    ((range (i₂.coprod g₁)).mapQ (range i₃) g₂ (hg.range_coprod_eq_comap hf₂ h₂).le)
    ⟨by rw [← ker_eq_bot, ker_mapQ, hg.range_coprod_eq_comap hf₂ h₂, mkQ_map_self],
      mapQ_surjective _ _ g₂ _ hg₂⟩

@[simp]
theorem cokerCoprodEquiv_mk (hg : Exact g₁ g₂) (hf₂ : Surjective f₂) (hg₂ : Surjective g₂)
    (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) (y : N₂) :
    hg.cokerCoprodEquiv hf₂ hg₂ h₂ (Submodule.Quotient.mk y) = Submodule.Quotient.mk (g₂ y) :=
  (rfl)

/-- For a map of short exact sequences, `(m, n) ↦ i₂ m + g₁ n` is onto exactly when `i₃` is. -/
theorem surjective_coprod_iff (hg : Exact g₁ g₂) (hf₂ : Surjective f₂) (hg₂ : Surjective g₂)
    (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) : Surjective (i₂.coprod g₁) ↔ Surjective i₃ := by
  rw [← range_eq_top, ← range_eq_top, hg.range_coprod_eq_comap hf₂ h₂]
  exact ⟨fun h ↦ comap_injective_of_surjective hg₂ (by rw [h, comap_top]),
    fun h ↦ by rw [h, comap_top]⟩

/-! ### The kernel -/

/-- The map `(m, n) ↦ f₂ m` from the kernel of `(m, n) ↦ i₂ m + g₁ n` to the kernel of `i₃`. -/
def kerCoprodToKer (hg : Exact g₁ g₂) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    ker (i₂.coprod g₁) →ₗ[R] ker i₃ :=
  (f₂ ∘ₗ fst R M₂ N₁).restrict fun x hx ↦ by
    have h := congrArg g₂ (mem_ker.1 hx)
    rw [coprod_apply, map_add, hg.apply_apply_eq_zero, add_zero, map_zero] at h
    exact mem_ker.2 ((LinearMap.congr_fun h₂ x.1).symm.trans h)

@[simp]
theorem coe_kerCoprodToKer_apply (hg : Exact g₁ g₂) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂)
    (x : ker (i₂.coprod g₁)) : (hg.kerCoprodToKer h₂ x : M₃) = f₂ x.val.1 :=
  (rfl)

/-- For a map of short exact sequences, the kernel of `(m, n) ↦ i₂ m + g₁ n` maps onto the kernel
of `i₃`. -/
theorem kerCoprodToKer_surjective (hg : Exact g₁ g₂) (hf₂ : Surjective f₂)
    (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) : Surjective (hg.kerCoprodToKer h₂) := by
  rintro ⟨z, hz⟩
  obtain ⟨m, rfl⟩ := hf₂ z
  obtain ⟨n, hn⟩ := (hg (i₂ m)).1 ((LinearMap.congr_fun h₂ m).trans hz)
  exact ⟨⟨(m, -n), by simp [hn]⟩, Subtype.ext rfl⟩

end Function.Exact

namespace LinearMap

/-- For a commutative square `g₁ ∘ i₁ = i₂ ∘ f₁`, the map `a ↦ (f₁ a, -i₁ a)` into the kernel of
`(m, n) ↦ i₂ m + g₁ n`. -/
def toKerCoprod (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) : M₁ →ₗ[R] ker (i₂.coprod g₁) :=
  (f₁.prod (-i₁)).codRestrict _ fun a ↦ by
    simpa [sub_eq_zero, ← sub_eq_add_neg] using (LinearMap.congr_fun h₁ a).symm

@[simp]
theorem coe_toKerCoprod_apply (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (a : M₁) :
    (toKerCoprod h₁ a : M₂ × N₁) = (f₁ a, -i₁ a) :=
  (rfl)

/-- The map `a ↦ (f₁ a, -i₁ a)` is injective when `f₁` is. -/
theorem toKerCoprod_injective (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (hf₁ : Injective f₁) :
    Injective (toKerCoprod h₁) := fun _ _ h ↦
  hf₁ (congrArg (fun x : ker (i₂.coprod g₁) ↦ x.val.1) h)

end LinearMap

/-- **The kernel.** For a map of exact sequences with `g₁` injective, the kernel of
`ker (i₂.coprod g₁) → ker i₃`, `(m, n) ↦ f₂ m`, consists of the pairs `(f₁ a, -i₁ a)`. -/
theorem Function.Exact.exact_toKerCoprod_kerCoprodToKer (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hg₁ : Injective g₁) (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    Exact (toKerCoprod h₁) (hg.kerCoprodToKer h₂) := by
  rintro ⟨⟨m, n⟩, hmn⟩
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := (hf m).1 (congrArg Subtype.val h)
    refine ⟨a, Subtype.ext (Prod.ext rfl (hg₁ ?_))⟩
    have h₁' : g₁ (i₁ a) = i₂ (f₁ a) := LinearMap.congr_fun h₁ a
    rw [mem_ker, coprod_apply] at hmn
    simpa [h₁'] using (eq_neg_of_add_eq_zero_right hmn).symm
  · rintro ⟨a, h⟩
    rw [← h]
    exact Subtype.ext (hf.apply_apply_eq_zero a)
