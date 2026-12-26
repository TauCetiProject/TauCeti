/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.Basis.Filtration
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# Linear maps compatible with two flags

Let `A` be an increasing flag `0 = A 0 ≤ A 1 ≤ ⋯ ≤ A n = M` and `B` an increasing family of
subspaces of `N`. The linear maps `f : M → N` with `f (A l) ⊆ B l` for every `l` form the subspace
`⨅ l, (A l).compatibleMaps (B l)` of `M →ₗ N`, an intersection of Mathlib's
`Submodule.compatibleMaps`. For two flags of one space it is the Lie algebra of the stabilizer of
the flag `A` (a parabolic subalgebra) when `A = B`. For representations of a quiver, with
`M = V a` and `N = V b` for an arrow `a ⟶ b`, it is that arrow's factor of the fibre, over a flag,
of the variety of representations stabilizing that flag: the fibre is the product of these spaces
over the arrows.

If each `A l` is spanned by the vectors `v i` of level `p i ≤ l`, a map is compatible exactly
when it sends each `v i` into `B (p i)`; the levels may lie in any preordered type. When `v` is a
basis of `M`, the space of compatible maps is therefore `Π i, B (p i)`. For `ℕ`-indexed flags
over a field this computes its dimension:
`Σ_(l < n) (dim A (l + 1) - dim A l) · dim B (l + 1)`.

## Main results

* `Submodule.mem_iInf_compatibleMaps_iff_of_span`: compatibility with the flags is checked on a
  spanning family adapted to `A`.
* `Submodule.iInfCompatibleMapsEquivOfBasis`: the compatible maps are `Π i, B (p i)`, through
  evaluation at the adapted basis.
* `Submodule.finrank_iInf_compatibleMaps`: the dimension of the space of compatible maps.
-/

public section

open Module Finset

namespace Submodule

section Basis

variable {R M N ι P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Preorder P] {A : P → Submodule R M} {B : P → Submodule R N}

/-- If each `A l` is spanned by the vectors `v i` with level `p i ≤ l` and `B` is increasing, a
linear map sends every `A l` into `B l` exactly when it sends every `v i` into `B (p i)`. -/
theorem mem_iInf_compatibleMaps_iff_of_span {v : ι → M} {p : ι → P} (hB : Monotone B)
    (hA : ∀ l, A l = span R (v '' {i | p i ≤ l})) {f : M →ₗ[R] N} :
    f ∈ ⨅ l, (A l).compatibleMaps (B l) ↔ ∀ i, f (v i) ∈ B (p i) := by
  simp only [mem_iInf, mem_compatibleMaps, hA, span_le, Set.image_subset_iff]
  exact ⟨fun h i ↦ h (p i) (show p i ≤ p i from le_rfl), fun h l i hi ↦ hB hi (h i)⟩

variable (b : Basis ι R M) (p : ι → P)

/-- If each `A l` is spanned by the vectors `b i` of a basis with level `p i ≤ l` and `B` is
increasing, the linear maps sending every `A l` into `B l` are identified with `Π i, B (p i)` by
evaluation at the basis vectors. -/
noncomputable def iInfCompatibleMapsEquivOfBasis (hB : Monotone B)
    (hA : ∀ l, A l = span R (b '' {i | p i ≤ l})) :
    ↥(⨅ l, (A l).compatibleMaps (B l)) ≃ₗ[R] ∀ i, B (p i) where
  toFun f i := ⟨f.val (b i), (mem_iInf_compatibleMaps_iff_of_span hB hA).1 f.property i⟩
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp
  invFun g := ⟨b.constr R fun i ↦ (g i : N),
    (mem_iInf_compatibleMaps_iff_of_span hB hA).2 fun i ↦ by simp [Basis.constr_basis]⟩
  left_inv f := Subtype.ext <| b.ext fun i ↦ by simp [Basis.constr_basis]
  right_inv g := by ext i; simp [Basis.constr_basis]

@[simp]
theorem iInfCompatibleMapsEquivOfBasis_apply (hB : Monotone B)
    (hA : ∀ l, A l = span R (b '' {i | p i ≤ l})) (f : ↥(⨅ l, (A l).compatibleMaps (B l)))
    (i : ι) : (iInfCompatibleMapsEquivOfBasis b p hB hA f i : N) = f.val (b i) :=
  (rfl)

@[simp]
theorem coe_iInfCompatibleMapsEquivOfBasis_symm_apply (hB : Monotone B)
    (hA : ∀ l, A l = span R (b '' {i | p i ≤ l})) (g : ∀ i, B (p i)) :
    ((iInfCompatibleMapsEquivOfBasis b p hB hA).symm g : M →ₗ[R] N) =
      b.constr R fun i ↦ (g i : N) :=
  (rfl)

end Basis

section Field

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [FiniteDimensional K M] [FiniteDimensional K N]

/-- **The dimension of the space of maps compatible with two flags.** For an increasing flag
`0 = A 0 ≤ ⋯ ≤ A n = M` and an increasing family `B` of subspaces of `N`, the linear maps
`f : M → N` with `f (A l) ⊆ B l` for all `l` form a space of dimension
`Σ_(l < n) (dim A (l + 1) - dim A l) · dim B (l + 1)`. -/
theorem finrank_iInf_compatibleMaps {A : ℕ → Submodule K M} {B : ℕ → Submodule K N}
    (hA : Monotone A) (hB : Monotone B) (hA0 : A 0 = ⊥) {n : ℕ} (hAn : A n = ⊤) :
    finrank K ↥(⨅ l, (A l).compatibleMaps (B l)) =
      ∑ l ∈ range n, (finrank K (A (l + 1)) - finrank K (A l)) * finrank K (B (l + 1)) := by
  classical
  obtain ⟨b, p, hp, hspan⟩ := TauCeti.exists_basis_level_of_monotone A hA hA0 n hAn
  -- `A l` is spanned by the basis vectors of level at most `l`, so its dimension counts them.
  have hcard (l : ℕ) : finrank K (A l) = #{i | p i ≤ l} := by
    rw [hspan, b.linearIndependent.finrank_span_image, Set.ncard_eq_toFinset_card']
    simp
  -- The basis vectors of level exactly `l + 1` account for the jump from `A l` to `A (l + 1)`.
  have hjump (l : ℕ) : finrank K (A (l + 1)) - finrank K (A l) = #{i | p i - 1 = l} := by
    rw [hcard, hcard, ← card_filter_add_card_filter_not (fun i ↦ p i ≤ l), filter_filter,
      filter_filter, filter_congr (q := fun i ↦ p i ≤ l) fun i _ ↦ by omega,
      Nat.add_sub_cancel_left]
    exact congrArg card <| filter_congr fun i _ ↦ by have := hp i; omega
  rw [(iInfCompatibleMapsEquivOfBasis b p hB hspan).finrank_eq, Module.finrank_pi_fintype,
    ← sum_fiberwise_of_maps_to (g := fun i ↦ p i - 1) (t := range n)
      (fun i _ ↦ by have := hp i; simp only [mem_range]; omega)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [hjump, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi ↦ by
    rw [mem_filter] at hi
    rw [show p i = l + 1 by have := hp i; omega]

end Field

end Submodule
