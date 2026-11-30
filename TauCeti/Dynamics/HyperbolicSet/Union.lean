/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Uniqueness

/-!
# Finite unions of hyperbolic sets

Let `S₁` and `S₂` be hyperbolic splittings of a `C¹` diffeomorphism `f` over sets `Λ₁` and `Λ₂`
which `f` and `f⁻¹` map into themselves. By the characterisation of the stable and unstable
subspaces through the growth of derivative orbits (`TauCeti.HyperbolicSplitting.stable_eq_at`,
`TauCeti.HyperbolicSplitting.unstable_eq_at`), the two splittings agree on `Λ₁ ∩ Λ₂`, so they glue
to a hyperbolic splitting over `Λ₁ ∪ Λ₂` with constant `max C₁ C₂` and rate `max λ₁ λ₂`
(`TauCeti.HyperbolicSplitting.union`). Hence a finite union of hyperbolic sets is hyperbolic
(`TauCeti.IsHyperbolicSet.union`, `TauCeti.IsHyperbolicSet.biUnion_finset`).

## Main definitions

* `TauCeti.HyperbolicSplitting.union`: the splitting over `Λ₁ ∪ Λ₂` glued from splittings over
  `Λ₁` and `Λ₂`.

## Main results

* `TauCeti.HyperbolicSplitting.stable_union_of_mem_left`, `stable_union_of_mem_right`, and their
  unstable versions: the glued subspaces are those of either splitting.
* `TauCeti.IsHyperbolicSet.union`: the union of two hyperbolic sets is hyperbolic.
* `TauCeti.IsHyperbolicSet.biUnion_finset`: a finite union of hyperbolic sets is hyperbolic.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ₁ Λ₂ : Set M}

namespace HyperbolicSplitting

variable (S₁ : HyperbolicSplitting I f Λ₁) (S₂ : HyperbolicSplitting I f Λ₂)
  (h₁ : MapsTo f.symm Λ₁ Λ₁) (h₂ : MapsTo f.symm Λ₂ Λ₂)

/-- The bound `C λⁿ K` of a splitting is monotone in its constant and rate. -/
private theorem C_mul_rate_pow_mul_le_of_le {Λ : Set M} (S : HyperbolicSplitting I f Λ)
    {C r : ℝ} (hC : S.C ≤ C) (hr : S.rate ≤ r) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    S.C * S.rate ^ n * K ≤ C * r ^ n * K :=
  mul_le_mul_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ S.rate_pos.le hr n)
    (pow_nonneg S.rate_pos.le n) (S.C_pos.le.trans hC)) hK

open Classical in
/-- The splitting over `Λ₁ ∪ Λ₂` glued from hyperbolic splittings over `Λ₁` and `Λ₂`, both mapped
into themselves by `f⁻¹`: the subspaces at `x` are those of `S₁` when `x ∈ Λ₁` and those of `S₂`
otherwise, the constant is `max C₁ C₂` and the rate `max λ₁ λ₂`. The two splittings agree on
`Λ₁ ∩ Λ₂` (`stable_union_of_mem_right`, `unstable_union_of_mem_right`). -/
def union (h₁ : MapsTo f.symm Λ₁ Λ₁) (h₂ : MapsTo f.symm Λ₂ Λ₂) :
    HyperbolicSplitting I f (Λ₁ ∪ Λ₂) where
  C := max S₁.C S₂.C
  rate := max S₁.rate S₂.rate
  stable x := if hx : (x : M) ∈ Λ₁ then S₁.stable ⟨x, hx⟩
    else S₂.stable ⟨x, x.property.resolve_left hx⟩
  unstable x := if hx : (x : M) ∈ Λ₁ then S₁.unstable ⟨x, hx⟩
    else S₂.unstable ⟨x, x.property.resolve_left hx⟩
  mapsTo := S₁.mapsTo.union_union S₂.mapsTo
  C_pos := lt_max_of_lt_left S₁.C_pos
  rate_pos := lt_max_of_lt_left S₁.rate_pos
  rate_lt_one := max_lt S₁.rate_lt_one S₂.rate_lt_one
  isCompl x := by
    split_ifs with hx
    · exact S₁.isCompl _
    · exact S₂.isCompl _
  map_stable x := by
    by_cases hx : (x : M) ∈ Λ₁
    · simp only [hx, S₁.mapsTo hx, ↓reduceDIte]
      exact S₁.map_stable _
    · have hx₂ : (x : M) ∈ Λ₂ := x.property.resolve_left hx
      simp only [hx, ↓reduceDIte]
      rw [S₂.map_stable ⟨x, hx₂⟩]
      split_ifs with hfx
      · exact (S₁.stable_eq_at S₂ hfx (S₂.mapsTo hx₂)).symm
      · rfl
  map_unstable x := by
    by_cases hx : (x : M) ∈ Λ₁
    · simp only [hx, S₁.mapsTo hx, ↓reduceDIte]
      exact S₁.map_unstable _
    · have hx₂ : (x : M) ∈ Λ₂ := x.property.resolve_left hx
      simp only [hx, ↓reduceDIte]
      rw [S₂.map_unstable ⟨x, hx₂⟩]
      split_ifs with hfx
      · exact (S₁.unstable_eq_at S₂ h₁ h₂ hfx (S₂.mapsTo hx₂)).symm
      · rfl
  norm_stable_le x n v hv := by
    split_ifs at hv
    · exact (S₁.norm_stable_le _ n v hv).trans
        (S₁.C_mul_rate_pow_mul_le_of_le (le_max_left ..) (le_max_left ..) n (norm_nonneg v))
    · exact (S₂.norm_stable_le _ n v hv).trans
        (S₂.C_mul_rate_pow_mul_le_of_le (le_max_right ..) (le_max_right ..) n (norm_nonneg v))
  norm_unstable_le x n v hv := by
    split_ifs at hv
    · exact (S₁.norm_unstable_le _ n v hv).trans
        (S₁.C_mul_rate_pow_mul_le_of_le (le_max_left ..) (le_max_left ..) n (norm_nonneg v))
    · exact (S₂.norm_unstable_le _ n v hv).trans
        (S₂.C_mul_rate_pow_mul_le_of_le (le_max_right ..) (le_max_right ..) n (norm_nonneg v))

@[simp]
theorem C_union : (S₁.union S₂ h₁ h₂).C = max S₁.C S₂.C := by
  unfold union; rfl

@[simp]
theorem rate_union : (S₁.union S₂ h₁ h₂).rate = max S₁.rate S₂.rate := by
  unfold union; rfl

/-- At a point of `Λ₁`, the glued stable subspace is that of `S₁`. -/
theorem stable_union_of_mem_left {x : M} (hx : x ∈ Λ₁) :
    (S₁.union S₂ h₁ h₂).stable ⟨x, Or.inl hx⟩ = S₁.stable ⟨x, hx⟩ :=
  dite_eq_left_of_eq_true (eq_true hx)

/-- At a point of `Λ₂`, the glued stable subspace is that of `S₂`. -/
theorem stable_union_of_mem_right {x : M} (hx : x ∈ Λ₂) :
    (S₁.union S₂ h₁ h₂).stable ⟨x, Or.inr hx⟩ = S₂.stable ⟨x, hx⟩ := by
  by_cases hx₁ : x ∈ Λ₁
  · exact (dite_eq_left_of_eq_true (eq_true hx₁)).trans (S₁.stable_eq_at S₂ hx₁ hx)
  · exact dite_eq_right_of_eq_false (eq_false hx₁)

/-- At a point of `Λ₁`, the glued unstable subspace is that of `S₁`. -/
theorem unstable_union_of_mem_left {x : M} (hx : x ∈ Λ₁) :
    (S₁.union S₂ h₁ h₂).unstable ⟨x, Or.inl hx⟩ = S₁.unstable ⟨x, hx⟩ :=
  dite_eq_left_of_eq_true (eq_true hx)

/-- At a point of `Λ₂`, the glued unstable subspace is that of `S₂`. -/
theorem unstable_union_of_mem_right {x : M} (hx : x ∈ Λ₂) :
    (S₁.union S₂ h₁ h₂).unstable ⟨x, Or.inr hx⟩ = S₂.unstable ⟨x, hx⟩ := by
  by_cases hx₁ : x ∈ Λ₁
  · exact (dite_eq_left_of_eq_true (eq_true hx₁)).trans (S₁.unstable_eq_at S₂ h₁ h₂ hx₁ hx)
  · exact dite_eq_right_of_eq_false (eq_false hx₁)

end HyperbolicSplitting

variable [IsManifold I 1 M]

/-- **The union of two hyperbolic sets is hyperbolic.** For explicit constants, see
`TauCeti.HyperbolicSplitting.union` (`C_union`, `rate_union`). -/
theorem IsHyperbolicSet.union (h₁ : IsHyperbolicSet I f Λ₁) (h₂ : IsHyperbolicSet I f Λ₂) :
    IsHyperbolicSet I f (Λ₁ ∪ Λ₂) :=
  have := h₁.isContinuousRiemannianBundle
  .mk (h₁.isCompact.union h₂.isCompact) (by rw [image_union, h₁.image_eq, h₂.image_eq])
    (h₁.nonempty_hyperbolicSplitting.some.union h₂.nonempty_hyperbolicSplitting.some
      h₁.mapsTo_symm h₂.mapsTo_symm)

/-- **A finite union of hyperbolic sets is hyperbolic**, for a continuous Riemannian metric. -/
theorem IsHyperbolicSet.biUnion_finset
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {ι : Type*} (s : Finset ι) {Λ : ι → Set M} (h : ∀ i ∈ s, IsHyperbolicSet I f (Λ i)) :
    IsHyperbolicSet I f (⋃ i ∈ s, Λ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end TauCeti
