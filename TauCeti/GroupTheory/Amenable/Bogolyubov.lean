/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.GNS
public import TauCeti.RepresentationTheory.Compact.BohrSet

/-!
# The Følner–Bogolyubov theorem in discrete amenable groups

Let `m` be a left-invariant mean on a discrete group `G`, and let `A ⊆ G` be a set to which `m`
gives positive mass. Then the product set `A * A⁻¹ * A * A⁻¹` contains a *unitary Bohr set*: the
set of all `x ∈ G` at which finitely many finite-dimensional irreducible unitary representations
are within `r > 0` of the identity in operator norm
(`TauCeti.Mean.IsLeftInvariant.exists_unitaryBohrSet_subset`). Bogolyubov proved this for the
integers and Følner for abelian groups.

The theorem is a statement about a single coefficient of a unitary representation `π`. Let `M` be a
left-invariant mean on a topological group and let `φ x = ⟪π x ξ, ξ⟫` have nonzero mean. Then
`S * S⁻¹` contains a unitary Bohr set, where `S = {x | φ x ≠ 0}`
(`ContRepresentation.IsUnitary.exists_unitaryBohrSet_subset_setOf_inner_ne_zero_mul_inv`). For the
proof let `T` be the second moment operator of the orbit of `ξ`, so that

```text
⟪T ξ, π x ξ⟫ = M (y ↦ φ (x⁻¹ * y) * conj (φ y)).
```

If the left side is nonzero, then `φ y` and `φ (x⁻¹ * y)` are both nonzero for some `y`, and
`x = y * (x⁻¹ * y)⁻¹` lies in `S * S⁻¹`. At `x = 1` the left side is at least `|M φ|² > 0`. Since
`T` is a compact self-adjoint intertwiner, `T ξ` is almost invariant under a unitary Bohr set
(`ContRepresentation.IsUnitary.exists_unitaryBohrSet_forall_norm_map_sub_lt`), so the left side
varies little over that set.

The theorem for sets is the case of the left regular representation on the GNS space of `m` and the
class `ξ` of the indicator function of `A`. There `φ x = m(x A ∩ A)`, which vanishes unless
`x ∈ A * A⁻¹`.

## Main results

* `ContRepresentation.IsUnitary.exists_unitaryBohrSet_subset_setOf_inner_ne_zero_mul_inv`: the
  theorem for a coefficient of a unitary representation.
* `TauCeti.Mean.IsLeftInvariant.exists_unitaryBohrSet_subset`: the **Følner–Bogolyubov theorem**.

## References

* E. Følner, *Generalization of a theorem of Bogoliouboff to topological abelian groups*,
  Math. Scand. 2 (1954), 5–18.
* M. Beiglböck, V. Bergelson, A. Fish, *Sumset phenomenon in countable amenable groups*,
  Adv. Math. 223 (2010), 416–432, for product sets and Bohr sets in amenable groups.
-/

public section

open TauCeti
open scoped BoundedContinuousFunction ComplexOrder InnerProductSpace Pointwise

namespace ContRepresentation

variable {G V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]

/-- **Bogolyubov's theorem for coefficients.** Let `M` be a left-invariant mean and let
`φ x = ⟪π x ξ, ξ⟫` be a diagonal coefficient of a strongly continuous unitary representation with
`M φ ≠ 0`. Then `S * S⁻¹` contains a unitary Bohr set of positive radius, where
`S = {x | φ x ≠ 0}`. -/
theorem IsUnitary.exists_unitaryBohrSet_subset_setOf_inner_ne_zero_mul_inv [IsTopologicalGroup G]
    [InnerProductSpace ℂ V] [CompleteSpace V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary)
    (hc : ∀ v, Continuous fun g ↦ π g v) {M : ComplexMean G} (hM : M.IsLeftInvariant) {ξ : V}
    (hξ : M (hπ.matrixCoeffComplexUCB hc ξ ξ) ≠ 0) :
    ∃ (n : ℕ) (σ : Fin (n + 1) → IrrepModel ℂ G) (r : ℝ), 0 < r ∧
      unitaryBohrSet σ (fun _ ↦ r) ⊆ {x | ⟪π x ξ, ξ⟫_ℂ ≠ 0} * {x | ⟪π x ξ, ξ⟫_ℂ ≠ 0}⁻¹ := by
  set T := hπ.orbitSecondMoment hc M ξ
  have hpos : 0 < ‖⟪T ξ, ξ⟫_ℂ‖ := by
    rw [norm_pos_iff, hπ.inner_orbitSecondMoment_left]
    refine ((Complex.zero_lt_real.2 ?_).trans_le (M.norm_apply_sq_le _)).ne'
    positivity
  obtain ⟨n, σ, r, hr, h⟩ := hπ.exists_unitaryBohrSet_forall_norm_map_sub_lt hc
    (hπ.isCompactOperator_orbitSecondMoment hc M ξ)
    (hπ.isPositive_orbitSecondMoment hc M ξ).isSymmetric
    (hπ.commute_orbitSecondMoment hc hM ξ) ξ (ε := ‖⟪T ξ, ξ⟫_ℂ‖ / (‖ξ‖ + 1)) (by positivity)
  refine ⟨n, σ, r, hr, fun x hx ↦ ?_⟩
  -- On the Bohr set the coefficient `x ↦ ⟪T ξ, π x ξ⟫` stays close to its value at `1`.
  have hx' : ⟪T ξ, π x ξ⟫_ℂ ≠ 0 := by
    intro h0
    have h1 := h x⁻¹ (inv_mem_unitaryBohrSet_iff.2 hx)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : ⟪π x⁻¹ (T ξ) - T ξ, ξ⟫_ℂ = -⟪T ξ, ξ⟫_ℂ := by
      rw [inner_sub_left, ← hπ.inner_map_right, h0, zero_sub]
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (π x⁻¹ (T ξ) - T ξ) ξ
    rw [h2, norm_neg] at h3
    nlinarith [norm_nonneg (π x⁻¹ (T ξ) - T ξ)]
  -- It is a mean of products of two values of `x ↦ ⟪π x ξ, ξ⟫`, at `x⁻¹ * y` and at `y`.
  rw [hπ.inner_orbitSecondMoment_left] at hx'
  obtain ⟨y, hy⟩ : ∃ y, ((hπ.matrixCoeffComplexUCB hc ξ (π x ξ) *
      star (hπ.matrixCoeffComplexUCB hc ξ ξ) : ComplexUCB G) : G →ᵇ ℂ) y ≠ 0 := by
    by_contra! h0
    exact hx' (by rw [show _ = (0 : ComplexUCB G) from ComplexUCB.ext h0, map_zero])
  have hy' : ⟪π (x⁻¹ * y) ξ, ξ⟫_ℂ ≠ 0 ∧ ⟪π y ξ, ξ⟫_ℂ ≠ 0 := by
    -- The value at `y` is `⟪π y ξ, π x ξ⟫ * conj ⟪π y ξ, ξ⟫`, so both factors are nonzero.
    rw [Subalgebra.coe_mul, _root_.mul_apply, ComplexUCB.star_apply,
      hπ.matrixCoeffComplexUCB_apply, hπ.matrixCoeffComplexUCB_apply, mul_ne_zero_iff,
      star_ne_zero] at hy
    rwa [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hπ.inner_map_left,
      inv_inv]
  exact ⟨y, hy'.2, (x⁻¹ * y)⁻¹, by simpa using hy'.1, by simp⟩

end ContRepresentation

namespace TauCeti.Mean

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {m : Mean G} {A : Set G}

/-- **The Følner–Bogolyubov theorem.** Let `m` be a left-invariant mean on a discrete group and let
`A` be a set of positive mass for `m`. Then `A * A⁻¹ * A * A⁻¹` contains a unitary Bohr set of
positive radius. -/
theorem IsLeftInvariant.exists_unitaryBohrSet_subset
    (hm : m.IsLeftInvariant) (hA : m.toContent A ≠ 0) :
    ∃ (n : ℕ) (σ : Fin (n + 1) → IrrepModel ℂ G) (r : ℝ), 0 < r ∧
      unitaryBohrSet σ (fun _ ↦ r) ⊆ A * A⁻¹ * A * A⁻¹ := by
  have hM := isLeftInvariant_toComplexMean_iff.2 hm
  have hπ := ComplexMean.isUnitary_gnsRepresentation hM
  have hc (v) : Continuous fun g ↦ ComplexMean.gnsRepresentation hM g v :=
    continuous_of_discreteTopology
  have hξ : m.toComplexMean
      (hπ.matrixCoeffComplexUCB hc (m.gnsIndicator A) (m.gnsIndicator A)) ≠ 0 := by
    have hA' : 0 < (m.toContent A).toReal := ENNReal.toReal_pos hA (m.toContent_ne_top A)
    exact ((Complex.zero_lt_real.2 (pow_pos hA' 2)).trans_le
      (sq_toReal_toContent_le_apply_matrixCoeffComplexUCB hM A)).ne'
  obtain ⟨n, σ, r, hr, h⟩ := hπ.exists_unitaryBohrSet_subset_setOf_inner_ne_zero_mul_inv hc hM hξ
  have hsub : {x | ⟪ComplexMean.gnsRepresentation hM x (m.gnsIndicator A), m.gnsIndicator A⟫_ℂ ≠ 0}
      ⊆ A * A⁻¹ := by
    intro x hx
    rw [Set.mem_ofPred_eq, gnsRepresentation_gnsIndicator, inner_gnsIndicator] at hx
    obtain ⟨_, ⟨a, ha, rfl⟩, hyA⟩ : (x • A ∩ A).Nonempty := by
      by_contra h0
      simp [Set.not_nonempty_iff_eq_empty.1 h0] at hx
    exact ⟨x • a, hyA, a⁻¹, by simpa using ha, by simp⟩
  refine ⟨n, σ, r, hr, h.trans ((Set.mul_subset_mul hsub (Set.inv_subset_inv.2 hsub)).trans_eq ?_)⟩
  simp [mul_assoc]

end TauCeti.Mean
