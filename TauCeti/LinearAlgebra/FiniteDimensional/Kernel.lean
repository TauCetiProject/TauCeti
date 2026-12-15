/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension bounds for kernels of linear maps

## A common zero of fewer linear functionals than the dimension

Let `F` be a ring with the strong rank condition, for example a division ring or a nontrivial
commutative ring. Let `V` be an `F`-module, and let `φ i : V → F` be linear functionals indexed
by a finite type `ι`. If `ι` has fewer elements than `Module.finrank F V`, then some nonzero
`v ∈ V` satisfies `φ i v = 0` for every `i`
(`TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank`). If the map
`v ↦ (φ i v)_i` into `ι → F` were injective, then Mathlib's
`LinearMap.finrank_le_finrank_of_injective` would give `Module.finrank F V ≤ Nat.card ι`.

Auxiliary polynomial constructions use it: the coefficients of the polynomial are the unknowns,
and each prescribed vanishing condition is one functional.

For a single functional, the sum of the coordinates: a submodule `W` of `ι → F` of dimension at
least `2` contains a nonzero vector whose coordinates sum to `0`
(`Submodule.exists_mem_ne_zero_sum_eq_zero`).

## Bounding a kernel by cutting

Let `A`, `A₁` and `A₂` be linear maps over a division ring, `A₁` and `A₂` with linear right
inverses `Q₁` and `Q₂` and finite-dimensional kernels, and let `c₁` and `c₂` cut the domain of `A`
into the domains of `A₁` and `A₂`. If projecting the cut pieces to the kernels of `A₁` and `A₂`
along the ranges of `Q₁` and `Q₂` is injective on the kernel of `A`, then
`dim ker A ≤ dim ker A₁ + dim ker A₂`
(`LinearMap.finiteDimensional_and_finrank_ker_le_of_cut`). Gluing arguments for Fredholm operators
use it, with `A` the glued operator and `A₁`, `A₂` the operators on the pieces.
-/

public section

namespace TauCeti

/-- **Fewer linear functionals than the dimension have a common nonzero zero.** If the finite
family `φ` has fewer members than `Module.finrank F V`, then some `v ≠ 0` satisfies `φ i v = 0`
for every `i`. The ring `F` has the strong rank condition, so the map `v ↦ (φ i v)_i` into
`ι → F` cannot be injective. -/
theorem exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank {F V ι : Type*} [Ring F]
    [StrongRankCondition F] [AddCommGroup V] [Module F V] [Finite ι] (φ : ι → V →ₗ[F] F)
    (h : Nat.card ι < Module.finrank F V) : ∃ v : V, v ≠ 0 ∧ ∀ i, φ i v = 0 := by
  have := Fintype.ofFinite ι
  by_contra! hne
  -- With no common nonzero zero, the map `v ↦ (φ i v)_i` is injective.
  have hinj : Function.Injective (LinearMap.pi φ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    obtain ⟨i, hi⟩ := hne v hv0
    exact hi (congrFun (LinearMap.mem_ker.mp hv) i)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] at this h
  omega

end TauCeti

/-- A submodule `W` of `ι → F` of dimension at least `2` contains a nonzero vector whose
coordinates sum to `0`: the sum of the coordinates is a single linear functional on `W`, and
`1 < Module.finrank F W`. -/
theorem Submodule.exists_mem_ne_zero_sum_eq_zero {F ι : Type*} [Ring F] [StrongRankCondition F]
    [Fintype ι] (W : Submodule F (ι → F)) (h : 2 ≤ Module.finrank F W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∑ i, v i = 0 := by
  obtain ⟨w, hw0, hw⟩ := TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
    (fun _ : Unit ↦ (∑ i, LinearMap.proj i : (ι → F) →ₗ[F] F) ∘ₗ W.subtype)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_unit]; omega)
  refine ⟨w, w.property, fun h0 ↦ hw0 (Subtype.ext h0), ?_⟩
  simpa using hw ()

/-- **A dimension bound from cutting.** Let `A`, `A₁` and `A₂` be linear maps, `A₁` and `A₂` with
linear right inverses `Q₁` and `Q₂` and finite-dimensional kernels, and let `c₁` and `c₂` be linear
maps cutting the domain of `A` into the domains of `A₁` and `A₂`. If the only element of the kernel
of `A` whose two cut pieces are killed by the projections `ξ ↦ ξ - Qᵢ (Aᵢ ξ)` onto the kernels of
`A₁` and `A₂` is `0`, then the kernel of `A` is finite-dimensional, of dimension at most
`dim ker A₁ + dim ker A₂`: projecting the cut pieces to the kernels of `A₁` and `A₂` along the
ranges of `Q₁` and `Q₂` is injective on it. -/
theorem LinearMap.finiteDimensional_and_finrank_ker_le_of_cut {K X X₁ X₂ Y Y₁ Y₂ : Type*}
    [DivisionRing K] [AddCommGroup X] [Module K X] [AddCommGroup X₁] [Module K X₁]
    [AddCommGroup X₂] [Module K X₂] [AddCommGroup Y] [Module K Y] [AddCommGroup Y₁] [Module K Y₁]
    [AddCommGroup Y₂] [Module K Y₂] (A : X →ₗ[K] Y) (A₁ : X₁ →ₗ[K] Y₁) (A₂ : X₂ →ₗ[K] Y₂)
    (c₁ : X →ₗ[K] X₁) (c₂ : X →ₗ[K] X₂) {Q₁ : Y₁ →ₗ[K] X₁} {Q₂ : Y₂ →ₗ[K] X₂}
    (hQ₁ : Function.RightInverse Q₁ A₁) (hQ₂ : Function.RightInverse Q₂ A₂)
    [FiniteDimensional K (LinearMap.ker A₁)] [FiniteDimensional K (LinearMap.ker A₂)]
    (h : ∀ v, A v = 0 → c₁ v = Q₁ (A₁ (c₁ v)) → c₂ v = Q₂ (A₂ (c₂ v)) → v = 0) :
    FiniteDimensional K (LinearMap.ker A) ∧
      Module.finrank K (LinearMap.ker A) ≤
        Module.finrank K (LinearMap.ker A₁) + Module.finrank K (LinearMap.ker A₂) := by
  -- The projections `ξ ↦ ξ - Qᵢ (Aᵢ ξ)` onto the kernels of `A₁` and `A₂`.
  let π₁ : X₁ →ₗ[K] LinearMap.ker A₁ := (LinearMap.id - Q₁ ∘ₗ A₁).codRestrict _ fun ξ ↦ by
    simp [hQ₁ (A₁ ξ)]
  let π₂ : X₂ →ₗ[K] LinearMap.ker A₂ := (LinearMap.id - Q₂ ∘ₗ A₂).codRestrict _ fun ξ ↦ by
    simp [hQ₂ (A₂ ξ)]
  let Φ : LinearMap.ker A →ₗ[K] LinearMap.ker A₁ × LinearMap.ker A₂ :=
    (π₁ ∘ₗ c₁ ∘ₗ (LinearMap.ker A).subtype).prod (π₂ ∘ₗ c₂ ∘ₗ (LinearMap.ker A).subtype)
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun ⟨v, hv⟩ h0 ↦ Subtype.ext ?_
    have h₁ : c₁ v - Q₁ (A₁ (c₁ v)) = 0 := congrArg (fun y ↦ ((y.1 : LinearMap.ker A₁) : X₁)) h0
    have h₂ : c₂ v - Q₂ (A₂ (c₂ v)) = 0 := congrArg (fun y ↦ ((y.2 : LinearMap.ker A₂) : X₂)) h0
    exact h v hv (sub_eq_zero.1 h₁) (sub_eq_zero.1 h₂)
  exact ⟨Module.Finite.of_injective Φ hinj,
    (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq Module.finrank_prod⟩
