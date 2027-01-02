/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Power.Basic
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.Analysis.Normed.Order.Lattice.Basic

/-!
# The norm of a lattice `ℓᵖ` sum

`TauCeti.latticePowerENorm p x` is the norm of the lattice `ℓᵖ` sum of a finite family in a normed
lattice, as an extended nonnegative number. The lattice sum is given by the predicate
`TauCeti.LatticePower`. It is `(∑ i, |xᵢ| ^ p) ^ (1 / p)` for `1 ≤ p < ∞` and `⨆ i, |xᵢ|` at
`p = ∞`. For `p < 1` it is, by convention, the `ℓ¹` sum `∑ i, |xᵢ|` and not the quasi-norm
expression. For `p = 2` the value is the norm of the lattice square function. If a family has no
lattice sum, which cannot happen in a Banach lattice, the value is zero.

In a Banach lattice it is a norm on the space of families, for every `p` with this convention below
one: it is finite, vanishes only at zero, is homogeneous and satisfies the triangle inequality. It
depends only on the absolute values of the vectors and is monotone in them. It does not change if
the index type is relabelled, and for a single vector it is the norm of this vector. Homogeneity
holds in every seminormed space with a partial order that is compatible with nonnegative real
factors. On the real line it is the `ℓᵖ` norm, for `1 ≤ p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 166–168, and Appendix F.1.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] {p : ℝ≥0∞}

/-- The norm of the lattice `ℓᵖ` sum of a finite family, as an extended nonnegative number. In a
Banach lattice this is `‖y‖ₑ` for the unique `y` with `LatticePower p x y`
(`TauCeti.LatticePower.latticePowerENorm_eq`). Here `y` is `(∑ i, |xᵢ| ^ p) ^ (1 / p)` for
`1 ≤ p < ∞`, it is `⨆ i, |xᵢ|` at `p = ∞`, and for `p < 1` it is, by convention, the `ℓ¹` sum
`∑ i, |xᵢ|`. The value is zero if the family has no lattice sum. -/
def latticePowerENorm [AddCommMonoid E] [Module ℝ E] [PartialOrder E] [ENorm E] (p : ℝ≥0∞)
    (x : ι → E) : ℝ≥0∞ :=
  ⨆ (y : E) (_ : LatticePower p x y), ‖y‖ₑ

/-- The supremum formula for the norm of the lattice `ℓᵖ` sum. -/
theorem latticePowerENorm_def [AddCommMonoid E] [Module ℝ E] [PartialOrder E] [ENorm E]
    (x : ι → E) : latticePowerENorm p x = ⨆ (y : E) (_ : LatticePower p x y), ‖y‖ₑ := (rfl)

/-- The norm of the lattice `ℓᵖ` sum, evaluated at the lattice sum. -/
theorem LatticePower.latticePowerENorm_eq [AddCommMonoid E] [Module ℝ E] [PartialOrder E]
    [ENorm E] {x : ι → E} {y : E} (h : LatticePower p x y) : latticePowerENorm p x = ‖y‖ₑ := by
  rw [latticePowerENorm_def]
  exact le_antisymm (iSup₂_le fun z hz ↦ (hz.unique h ▸ le_rfl)) (le_iSup₂_of_le y h le_rfl)

/-- The norm of a lattice `ℓᵖ` sum is finite. -/
@[simp]
theorem latticePowerENorm_ne_top [SeminormedAddCommGroup E] [Module ℝ E] [PartialOrder E]
    (x : ι → E) : latticePowerENorm p x ≠ ∞ := by
  by_cases h : ∃ y, LatticePower p x y
  · obtain ⟨y, hy⟩ := h
    simp [hy.latticePowerENorm_eq]
  · simp [latticePowerENorm_def, not_exists.1 h]

/-- The zero family has norm zero. -/
@[simp]
theorem latticePowerENorm_zero [SeminormedAddCommGroup E] [Module ℝ E] [PartialOrder E] :
    latticePowerENorm p (0 : ι → E) = 0 := by
  rw [latticePowerENorm_def]
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) bot_le
  obtain rfl : y = 0 := (hy.le_of_forall_sum_smul_le fun _ _ ↦ by simp).antisymm hy.nonneg
  simp

/-- Relabelling a family does not change the norm of its lattice `ℓᵖ` sum. -/
@[simp]
theorem latticePowerENorm_comp_equiv [AddCommMonoid E] [Module ℝ E] [PartialOrder E] [ENorm E]
    {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x : ι → E) :
    latticePowerENorm p (x ∘ e) = latticePowerENorm p x := by
  simp only [latticePowerENorm_def, latticePower_comp_equiv_iff]

/-- Negating a family does not change the norm of its lattice `ℓᵖ` sum. -/
@[simp]
theorem latticePowerENorm_neg [AddCommGroup E] [Module ℝ E] [PartialOrder E] [ENorm E]
    (x : ι → E) : latticePowerENorm p (-x) = latticePowerENorm p x := by
  simp only [latticePowerENorm_def, latticePower_neg_iff]

/-- Taking absolute values does not change the norm of the lattice `ℓᵖ` sum. -/
@[simp]
theorem latticePowerENorm_abs [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [PosSMulMono ℝ E] [ENorm E] (x : ι → E) :
    latticePowerENorm p (fun i ↦ |x i|) = latticePowerENorm p x := by
  simp only [latticePowerENorm_def, latticePower_abs_iff]

/-- The norm of the lattice `ℓᵖ` sum of a family with one member is the norm of this member. -/
theorem latticePowerENorm_of_subsingleton [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [Module ℝ E] [PosSMulMono ℝ E] [Subsingleton ι] (i : ι) (x : ι → E) :
    latticePowerENorm p x = ‖x i‖ₑ := by
  rw [(latticePower_of_subsingleton i x).latticePowerENorm_eq, ← ofReal_norm, norm_abs_eq_norm,
    ofReal_norm]

/-- The norm of the lattice `ℓᵖ` sum is homogeneous. The order need not be a lattice order, and the
family need not have a lattice sum. -/
@[simp]
theorem latticePowerENorm_const_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    [PosSMulMono ℝ E] (c : ℝ) (x : ι → E) :
    latticePowerENorm p (c • x) = ‖c‖ₑ * latticePowerENorm p x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : ∃ y, LatticePower p x y
  · obtain ⟨y, hy⟩ := h
    rw [(hy.const_smul c).latticePowerENorm_eq, hy.latticePowerENorm_eq, eNorm_smul]
    simp
  · -- A lattice sum of `c • x` would give one of `x`, by the factor `c⁻¹`.
    have h' : ¬∃ y, LatticePower p (c • x) y := fun ⟨y, hy⟩ ↦
      h ⟨_, by simpa only [inv_smul_smul₀ hc] using hy.const_smul c⁻¹⟩
    simp [latticePowerENorm_def, not_exists.1 h, not_exists.1 h']

/-- For `1 ≤ p`, the norm of the lattice `ℓᵖ` sum of real numbers is their `ℓᵖ` norm. -/
theorem latticePowerENorm_eq_ofReal_norm_toLp (hp : 1 ≤ p) (x : ι → ℝ) :
    latticePowerENorm p x = ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [(latticePower_norm_toLp hp x).latticePowerENorm_eq, ← ofReal_norm, norm_norm]

section BanachLattice

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E]

/-- In a Banach lattice, the norm of the lattice `ℓᵖ` sum vanishes only at the zero family. -/
@[simp]
theorem latticePowerENorm_eq_zero_iff {x : ι → E} : latticePowerENorm p x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ latticePowerENorm_zero⟩
  obtain ⟨y, hy, -⟩ := existsUnique_latticePower p x
  rw [hy.latticePowerENorm_eq, eNorm_eq_zero] at h
  funext i
  have hi := hy.abs_le i
  rw [h, TauCeti.abs_le, neg_zero] at hi
  exact le_antisymm hi.2 hi.1

/-- In a Banach lattice, the norm of the lattice `ℓᵖ` sum is monotone in the absolute values of
the vectors. -/
theorem latticePowerENorm_mono {x x' : ι → E} (h : ∀ i, |x i| ≤ |x' i|) :
    latticePowerENorm p x ≤ latticePowerENorm p x' := by
  obtain ⟨y, hy, -⟩ := existsUnique_latticePower p x
  obtain ⟨y', hy', -⟩ := existsUnique_latticePower p x'
  rw [hy.latticePowerENorm_eq, hy'.latticePowerENorm_eq]
  exact eNorm_le_iff_norm_le.2
    (norm_le_norm_of_le_of_nonneg (hy.le_of_forall_abs_le hy' h) hy.nonneg)

/-- **Minkowski's inequality.** In a Banach lattice, the norm of the lattice `ℓᵖ` sum satisfies
the triangle inequality, for every exponent `p`. For `p < 1` this is the triangle inequality for the
norm of `∑ i, |xᵢ|`, by the convention for lattice `ℓᵖ` sums below one. -/
theorem latticePowerENorm_add_le (x x' : ι → E) :
    latticePowerENorm p (x + x') ≤ latticePowerENorm p x + latticePowerENorm p x' := by
  obtain ⟨y, hy, -⟩ := existsUnique_latticePower p x
  obtain ⟨y', hy', -⟩ := existsUnique_latticePower p x'
  obtain ⟨s, hs, -⟩ := existsUnique_latticePower p (x + x')
  rw [hy.latticePowerENorm_eq, hy'.latticePowerENorm_eq, hs.latticePowerENorm_eq]
  exact (eNorm_le_iff_norm_le.2
    (norm_le_norm_of_le_of_nonneg (hs.le_add hy hy') hs.nonneg)).trans (eNorm_add_le _ _)

end BanachLattice

end TauCeti
