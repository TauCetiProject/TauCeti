/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The trace form of a family of weights and the cone of the simple coroots

Let `P` be a root pairing over `ℤ` with weight lattice `X`, and let `ω` be a finite family of
weights which the reflections of `P` permute, such as the weights of a representation, with
multiplicity. The **trace form** of `ω` is the symmetric bilinear form
`B(μ, y) = ∑ j, μ (ω j) * y (ω j)` on the additive maps `X →+ K`, where `K` is an ordered field. For
`K = ℚ` these are the rational cocharacters.

If `ω` generates `X`, then `B` is positive definite. Since `B` is invariant under the reflections,
`2 B(μ, α^∨) = μ(α) B(α^∨, α^∨)` for a root `α`
(`RootPairing.two_mul_sum_mul_coroot'_apply`), so `B` identifies the functionals that are
nonnegative on the simple coroots with the dominant `μ`. By the duality of polyhedral cones, `δ` is
then a nonnegative combination of the simple coroots exactly when `B(μ, δ) ≥ 0` for every dominant
regular `μ` (`RootPairing.exists_nonneg_eq_sum_coroot'_iff`).

## Main results

* `RootPairing.two_mul_sum_mul_coroot'_apply`: the trace form of a cocharacter and a coroot.
* `AddMonoidHom.exists_forall_sum_mul_apply_eq`: the trace form of a generating family is
  nondegenerate.
* `RootPairing.exists_nonneg_eq_sum_coroot'_iff`: the trace form detects the cone of the coroots of
  a finite set of roots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VI, §1.1, for the invariant form
  `∑ j, ⟨ω j, x⟩ ⟨ω j, y⟩`.
-/

public section

namespace RootPairing

variable {ι K X Y J : Type*} [Field K] [AddCommGroup X] [AddCommGroup Y] [Fintype J]
  (P : RootPairing ι ℤ X Y) {ω : J → X}

/-- **The trace form pairs a cocharacter with a coroot through the root.** Let `ω` be a finite
family of weights that the reflection in the root `α = P.root i` permutes, and write
`B(μ, y) = ∑ j, μ (ω j) * y (ω j)`. Then `2 B(μ, α^∨) = μ(α) B(α^∨, α^∨)`. -/
theorem two_mul_sum_mul_coroot'_apply {i : ι}
    (hω : ∃ e : Equiv.Perm J, ∀ j, ω (e j) = P.reflection i (ω j)) (μ : X →+ K) :
    2 * ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) =
      μ (P.root i) * ∑ j, (P.coroot' i (ω j) : K) ^ 2 := by
  obtain ⟨e, he⟩ := hω
  have h : ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) =
      ∑ j, (μ (ω j) - (P.coroot' i (ω j) : K) * μ (P.root i)) * -(P.coroot' i (ω j) : K) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he, coroot'_reflection_self, reflection_apply, map_sub, map_zsmul, zsmul_eq_mul,
      Int.cast_neg]
  rw [two_mul]
  nth_rw 2 [h]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The trace form of a finite family of weights that generates the weight lattice is positive on
every coroot. -/
theorem sum_coroot'_apply_sq_pos (hω : AddSubgroup.closure (Set.range ω) = ⊤) (i : ι) :
    0 < ∑ j, (P.coroot' i (ω j) : K) ^ 2 := by
  refine (Finset.sum_nonneg fun j _ ↦ sq_nonneg _).lt_of_ne' fun h ↦ P.coroot'_ne_zero i ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h
  refine LinearMap.toAddMonoidHom_injective (AddMonoidHom.eq_of_eqOn_dense hω ?_)
  rintro _ ⟨j, rfl⟩
  simpa using h0 j (Finset.mem_univ j)

omit P in
/-- **The trace form is nondegenerate.** Let `ω` be a finite family that generates `X`. Every linear
form `f` on the space of additive maps `X →+ K` is the pairing `y ↦ ∑ j, μ (ω j) * y (ω j)` with
some `μ : X →+ K`. -/
theorem _root_.AddMonoidHom.exists_forall_sum_mul_apply_eq
    (hω : AddSubgroup.closure (Set.range ω) = ⊤) (f : Module.Dual K (X →+ K)) :
    ∃ μ : X →+ K, ∀ y : X →+ K, ∑ j, μ (ω j) * y (ω j) = f y := by
  -- Evaluation at the weights embeds `X →+ K` in a coordinate space, whose dot product induces the
  -- trace form.
  let ev : (X →+ K) →ₗ[K] J → K :=
    { toFun := fun μ j ↦ μ (ω j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := fun μ μ' hμ ↦ AddMonoidHom.eq_of_eqOn_dense hω <| by
    rintro _ ⟨j, rfl⟩
    exact congrFun hμ j
  have : FiniteDimensional K (X →+ K) := FiniteDimensional.of_injective ev hev
  let B : (X →+ K) →ₗ[K] Module.Dual K (X →+ K) := (dotProductBilin K K).compl₁₂ ev ev
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).mpr fun μ hμ ↦
    (map_eq_zero_iff ev hev).mp (dotProduct_self_eq_zero.mp (LinearMap.congr_fun hμ μ))
  obtain ⟨μ, hμ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := X →+ K)).symm).mp hB f
  exact ⟨μ, fun y ↦ LinearMap.congr_fun hμ y⟩

/-- **The cone of the coroots is detected by the trace form.** Let `ω` be a finite family of weights
that generates the weight lattice, and `s` a finite set of roots, such as the simple roots of a
base, whose reflections permute `ω`. Suppose that some `μ : X →+ K` is positive on `s`. Then
`δ : X →+ K` is a nonnegative combination of the coroots of `s` exactly when
`∑ j, μ (ω j) * δ (ω j) ≥ 0` for every `μ` that is positive on `s`. -/
theorem exists_nonneg_eq_sum_coroot'_iff (hω : AddSubgroup.closure (Set.range ω) = ⊤)
    {s : Finset ι} (hrefl : ∀ i ∈ s, ∃ e : Equiv.Perm J, ∀ j, ω (e j) = P.reflection i (ω j))
    (hs : ∃ μ : X →+ K, ∀ i ∈ s, 0 < μ (P.root i)) {δ : X →+ K} :
    (∃ c : ι → K, (∀ i ∈ s, 0 ≤ c i) ∧ ∀ x, δ x = ∑ i ∈ s, P.coroot' i x • c i) ↔
      ∀ μ : X →+ K, (∀ i ∈ s, 0 < μ (P.root i)) → 0 ≤ ∑ j, μ (ω j) * δ (ω j) := by
  have hpos (i : ι) := P.sum_coroot'_apply_sq_pos (K := K) hω i
  constructor
  · rintro ⟨c, hc, h⟩ μ hμ
    have h1 : ∑ j, μ (ω j) * δ (ω j) =
        ∑ i ∈ s, c i * ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) := by
      simp only [h, Finset.mul_sum, zsmul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) ?_
    have h2 := P.two_mul_sum_mul_coroot'_apply (hrefl i hi) μ
    have h3 := mul_pos (hμ i hi) (hpos i)
    linarith
  · intro h
    let a (i : ι) : X →+ K := (Int.castAddHom K).comp (P.coroot' i).toAddMonoidHom
    suffices hδ : δ ∈ PointedCone.hull K (a '' s) by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).mp hδ
      refine ⟨fun i ↦ c i, fun i _ ↦ (c i).val_nonneg, fun x ↦ ?_⟩
      rw [← hc, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zsmul_eq_mul, mul_comm]
      -- Both sides are `(c i : K) * P.coroot' i x`: the left one by the definitions of `a` and of
      -- the action of nonnegative scalars.
      exact (rfl)
    by_contra hδ
    obtain ⟨f, hf, hlt⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero
      (Submodule.fg_span (s.finite_toSet.image a)) hδ
    obtain ⟨μ, hμ⟩ := AddMonoidHom.exists_forall_sum_mul_apply_eq hω f
    -- `μ` is nonnegative on the roots `α i` with `i ∈ s`.
    have hμ' (i : ι) (hi : i ∈ s) : 0 ≤ μ (P.root i) := by
      have h1 := P.two_mul_sum_mul_coroot'_apply (hrefl i hi) μ
      have h2 : 0 ≤ ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) :=
        (hf _ (PointedCone.subset_hull ⟨i, hi, rfl⟩)).trans_eq (hμ (a i)).symm
      exact nonneg_of_mul_nonneg_left (h1 ▸ mul_nonneg zero_le_two h2) (hpos i)
    obtain ⟨μ₀, hμ₀⟩ := hs
    -- Move `μ` slightly in the direction of `μ₀`.
    have hlt' : ∑ j, μ (ω j) * δ (ω j) < 0 := (hμ δ).trans_lt hlt
    obtain ⟨ε, hε, hεlt⟩ : ∃ ε : K, 0 < ε ∧
        ∑ j, μ (ω j) * δ (ω j) + ε * ∑ j, μ₀ (ω j) * δ (ω j) < 0 := by
      obtain ⟨ε, hε, h1⟩ := exists_pos_mul_lt (neg_pos.mpr hlt') (∑ j, μ₀ (ω j) * δ (ω j))
      exact ⟨ε, hε, by linarith⟩
    refine (h (μ + ε • μ₀) fun i hi ↦ ?_).not_gt ?_
    · exact add_pos_of_nonneg_of_pos (hμ' i hi) (mul_pos hε (hμ₀ i hi))
    · refine lt_of_eq_of_lt ?_ hεlt
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      ring

end RootPairing
