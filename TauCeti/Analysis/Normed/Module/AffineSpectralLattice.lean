/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import TauCeti.Analysis.Normed.Module.LinearIndependent

/-!
# Affine lattices spanned by a finite family

For a base point `a` and a finite family `b : ι → E` in an additive group, the affine lattice
`TauCeti.affineSpectralLattice a b` is the set of points `a + ∑ i, m i • b i` with integer
coordinates `m : ι → ℤ`. Such lattices are the shifted spectral lattices of Beuzart-Plessis, Liu,
Zhang and Zhu: entire functions vanishing on one of them outside a finite set are the building
blocks of symbols which vanish on all but finitely many translates of a real-form lattice.

The lattice is the translate of the `ℤ`-span of the family
(`TauCeti.affineSpectralLattice_eq_vadd_span`). When the family is `ℤ`-linearly independent the
integer coordinates of a lattice point are unique
(`LinearIndependent.injective_add_sum_zsmul`). In a real normed space, `ℝ`-linear independence
makes the lattice uniformly discrete: distinct lattice points are at distance at least a fixed
`ε > 0` (`LinearIndependent.exists_pos_pairwise_le_dist_affineSpectralLattice`), so the lattice
is closed and discrete.

## Main definitions

* `TauCeti.affineSpectralLattice a b`: the affine lattice `a + ∑ i, ℤ • b i`.

## Main results

* `TauCeti.affineSpectralLattice_eq_vadd_span`: the lattice is `a +ᵥ span ℤ (range b)`.
* `LinearIndependent.injective_add_sum_zsmul`: independence makes integer coordinates unique.
* `LinearIndependent.exists_pos_pairwise_le_dist_affineSpectralLattice`: for an `ℝ`-linearly
  independent family the lattice is uniformly discrete.
* `LinearIndependent.isClosed_affineSpectralLattice`,
  `LinearIndependent.discreteTopology_affineSpectralLattice`: it is closed and discrete.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Corollary 2.6.
-/

public section

open Set Submodule

open scoped Pointwise

namespace TauCeti

variable {ι E : Type*} [Fintype ι]

section AddCommGroup

variable [AddCommGroup E]

/-- The *affine lattice* `a + ∑ i, ℤ • b i` spanned by a finite family `b` and translated by the
base point `a`: the points `a + ∑ i, m i • b i` with integer coordinates `m : ι → ℤ`. -/
def affineSpectralLattice (a : E) (b : ι → E) : Set E :=
  range fun m : ι → ℤ ↦ a + ∑ i, m i • b i

variable {a x : E} {b : ι → E}

theorem mem_affineSpectralLattice :
    x ∈ affineSpectralLattice a b ↔ ∃ m : ι → ℤ, a + ∑ i, m i • b i = x :=
  Iff.rfl

@[simp]
theorem add_sum_zsmul_mem_affineSpectralLattice (a : E) (b : ι → E) (m : ι → ℤ) :
    a + ∑ i, m i • b i ∈ affineSpectralLattice a b :=
  ⟨m, rfl⟩

@[simp]
theorem self_mem_affineSpectralLattice (a : E) (b : ι → E) : a ∈ affineSpectralLattice a b :=
  ⟨0, by simp⟩

/-- The affine lattice is the translate by its base point of the `ℤ`-span of the family. -/
theorem affineSpectralLattice_eq_vadd_span (a : E) (b : ι → E) :
    affineSpectralLattice a b = a +ᵥ (span ℤ (range b) : Set E) := by
  ext x
  simp only [mem_affineSpectralLattice, mem_vadd_set, SetLike.mem_coe,
    mem_span_range_iff_exists_fun, vadd_eq_add]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, rfl⟩

end AddCommGroup

end TauCeti

open TauCeti

section AddCommGroup

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] {b : ι → E}

/-- **Uniqueness of lattice coordinates.** For a `ℤ`-linearly independent family `b`, the integer
coordinates `m` of a point `a + ∑ i, m i • b i` of `TauCeti.affineSpectralLattice a b` are
unique. -/
theorem LinearIndependent.injective_add_sum_zsmul (hb : LinearIndependent ℤ b) (a : E) :
    Function.Injective fun m : ι → ℤ ↦ a + ∑ i, m i • b i := by
  intro m n h
  refine linearIndependent_iff_injective_fintypeLinearCombination.1 hb ?_
  simpa [Fintype.linearCombination_apply] using h

end AddCommGroup

section Normed

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ι → E}

/-- **Uniform discreteness of an affine lattice.** For an `ℝ`-linearly independent finite family
`b`, distinct points of `TauCeti.affineSpectralLattice a b` are at distance at least some fixed
`ε > 0`. -/
theorem LinearIndependent.exists_pos_pairwise_le_dist_affineSpectralLattice
    (hb : LinearIndependent ℝ b) (a : E) :
    ∃ ε > 0, (affineSpectralLattice a b).Pairwise fun x y ↦ ε ≤ dist x y := by
  obtain ⟨K, hK, hKb⟩ := (linearIndepOn_univ_iff.2 hb).exists_norm_le_mul_norm_sum_smul
  refine ⟨(K + 1)⁻¹, by positivity, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
  have hmn' : m ≠ n := by
    rintro rfl
    exact hmn rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hmn'
  -- The difference of the two points has the nonzero integer coordinates `m - n`.
  have hsub : (a + ∑ i, m i • b i) - (a + ∑ i, n i • b i) =
      ∑ i, ((m i - n i : ℤ) : ℝ) • b i := by
    simp [Int.cast_smul_eq_zsmul, sub_smul, Finset.sum_sub_distrib]
  have h1 : (1 : ℝ) ≤ ‖fun i ↦ ((m i - n i : ℤ) : ℝ)‖ := by
    refine le_trans ?_ (norm_le_pi_norm (fun i ↦ ((m i - n i : ℤ) : ℝ)) i)
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  have h2 := hKb (fun i ↦ ((m i - n i : ℤ) : ℝ)) fun k hk ↦ absurd (mem_univ k) hk
  rw [← hsub, ← dist_eq_norm] at h2
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [dist_nonneg (x := a + ∑ i, m i • b i) (y := a + ∑ i, n i • b i)]

/-- For an `ℝ`-linearly independent finite family, the affine lattice is closed. -/
theorem LinearIndependent.isClosed_affineSpectralLattice (hb : LinearIndependent ℝ b) (a : E) :
    IsClosed (affineSpectralLattice a b) :=
  let ⟨_, hε, h⟩ := hb.exists_pos_pairwise_le_dist_affineSpectralLattice a
  Metric.isClosed_of_pairwise_le_dist hε h

/-- For an `ℝ`-linearly independent finite family, the affine lattice is discrete. -/
theorem LinearIndependent.discreteTopology_affineSpectralLattice (hb : LinearIndependent ℝ b)
    (a : E) : DiscreteTopology (affineSpectralLattice a b) :=
  let ⟨_, hε, h⟩ := hb.exists_pos_pairwise_le_dist_affineSpectralLattice a
  .of_forall_le_dist hε fun x y hxy ↦ h x.property y.property (Subtype.coe_injective.ne hxy)

end Normed

/-! ### Examples -/

/-- The affine lattice `1 / 2 + ℤ` in `ℝ` contains `-1 / 2`, `1 / 2` and `3 / 2`, with integer
coordinates `-1`, `0` and `1`. -/
example : ({-1 / 2, 1 / 2, 3 / 2} : Set ℝ) ⊆
    affineSpectralLattice (1 / 2 : ℝ) fun _ : Fin 1 ↦ (1 : ℝ) := by
  rintro z (rfl | rfl | rfl)
  · exact ⟨fun _ ↦ -1, by norm_num⟩
  · exact ⟨0, by simp⟩
  · exact ⟨fun _ ↦ 1, by norm_num⟩

/-- The affine lattice `1 / 2 + ℤ` in `ℝ` does not contain `0`: it is a translate of the integers,
not the integers themselves. -/
example : (0 : ℝ) ∉ affineSpectralLattice (1 / 2 : ℝ) fun _ : Fin 1 ↦ (1 : ℝ) := by
  rintro ⟨m, hm⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zsmul_eq_mul,
    mul_one] at hm
  have h2 : (2 * m 0 : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * m 0 = -1)
  omega
