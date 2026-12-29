/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom

/-!
# Coweights representing `2ρ`

Let `D` be a Cartan datum with symmetrizer `d`. In finite type the coweight `2ρ` is
`y = Σ_(β>0) d_β β^∨`. It lies in the span of the toral directions `dᵢhᵢ`
(`TauCeti.CartanDatum.simpleTorus`) and satisfies `⟨αᵢ, y⟩ = 2dᵢ` for every simple root `αᵢ`. These
two properties make sense for every datum, and are the condition `TauCeti.CartanDatum.IsTwoRho`.
They determine `y` when the Cartan matrix is nonsingular.

The pairings with the roots alone make conjugation by the toral element `K_y` of the quantized
enveloping algebra the inverse of the square of the antipode. They fix `y` only up to coweights
orthogonal to every root, and `K_y` depends on this choice. For `GL₂`, with `h = (1, -1)`, both `h`
and `h + (1, 1) = (2, 0)` pair to `2` with the root, but `K_(-y)` acts on the determinant by `1` for
the first and by `v⁻²` for the second. Only the first is in the span of `h`.

The coweight `y = Σ cⱼdⱼhⱼ` represents `2ρ` if and only if `x = Σ cⱼαⱼ` satisfies `⟨x, hᵢ⟩ = 2` for
all `i`, because `dᵢaᵢⱼ` is symmetric.

## Main definitions

* `TauCeti.CartanDatum.IsTwoRho`: `y` is in the span of the `dⱼhⱼ`, and `⟨αᵢ, y⟩ = 2dᵢ` for all `i`.

## Main results

* `TauCeti.CartanDatum.isTwoRho_linearCombination_simpleTorus_iff`: `y = Σ cⱼdⱼhⱼ` represents `2ρ`
  if and only if `x = Σ cⱼαⱼ` satisfies `⟨x, hᵢ⟩ = 2` for all `i`.
* `TauCeti.CartanDatum.exists_isTwoRho_iff`: some coweight represents `2ρ` if and only if some
  vector of the root lattice pairs to `2` with every simple coroot.
* `TauCeti.CartanDatum.IsTwoRho.eq_of_det_ne_zero`: uniqueness, when the Cartan matrix is
  nonsingular.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A coweight `y` represents `2ρ` if it is in the span of the toral directions `dⱼhⱼ` and
`⟨αᵢ, y⟩ = 2dᵢ` for every simple root `αᵢ`. The first condition excludes `y + z` for `z ≠ 0`
orthogonal to every root when the Cartan matrix is nonsingular (`IsTwoRho.eq_of_det_ne_zero`). -/
def IsTwoRho (y : Y) : Prop :=
  y ∈ Submodule.span ℤ (Set.range D.simpleTorus) ∧
    ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i

variable {D}

theorem isTwoRho_iff {y : Y} :
    D.IsTwoRho y ↔ y ∈ Submodule.span ℤ (Set.range D.simpleTorus) ∧
      ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i :=
  Iff.rfl

theorem IsTwoRho.mem_span_simpleTorus {y : Y} (hy : D.IsTwoRho y) :
    y ∈ Submodule.span ℤ (Set.range D.simpleTorus) :=
  hy.1

@[simp]
theorem IsTwoRho.pairing_root {y : Y} (hy : D.IsTwoRho y) (i : ι) :
    D.pairing (D.root i) y = 2 * D.symmetrizer i :=
  hy.2 i

/-- A morphism of Cartan data carries representatives of `2ρ` to representatives of `2ρ`. -/
theorem IsTwoRho.map {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : CartanDatum ι X' Y'} (f : D.Hom D') {y : Y} (hy : D.IsTwoRho y) :
    D'.IsTwoRho (f.toLinearMap y) := by
  rw [isTwoRho_iff]
  refine ⟨?_, fun i => by rw [f.pairing_root_map, hy.pairing_root, f.symmetrizer_eq]⟩
  refine (Submodule.image_span_subset f.toLinearMap (Set.range D.simpleTorus) _).mpr ?_
    ⟨_, hy.mem_span_simpleTorus, rfl⟩
  rintro _ ⟨i, rfl⟩
  rw [f.map_simpleTorus]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- `Σ cⱼdⱼhⱼ` represents `2ρ` if and only if the root lattice vector `Σ cⱼαⱼ` pairs to `2` with
every simple coroot. -/
theorem isTwoRho_linearCombination_simpleTorus_iff {c : ι →₀ ℤ} :
    D.IsTwoRho (Finsupp.linearCombination ℤ D.simpleTorus c) ↔
      ∀ i, D.pairing (Finsupp.linearCombination ℤ D.root c) (D.coroot i) = 2 := by
  rw [isTwoRho_iff, ← Finsupp.range_linearCombination, and_iff_right (LinearMap.mem_range_self _ c)]
  refine forall_congr' fun i => ?_
  have hd : (D.symmetrizer i : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos i).ne'
  rw [pairing_root_linearCombination_eq_symmetrizer_mul, mul_comm, mul_left_inj' hd]

variable (D) in
/-- Some coweight represents `2ρ` if and only if some vector of the root lattice pairs to `2` with
every simple coroot. -/
theorem exists_isTwoRho_iff : (∃ y, D.IsTwoRho y) ↔
    ∃ x ∈ Submodule.span ℤ (Set.range D.root), ∀ i, D.pairing x (D.coroot i) = 2 := by
  rw [← Finsupp.range_linearCombination]
  constructor
  · rintro ⟨y, hy⟩
    have hmem := hy.mem_span_simpleTorus
    rw [← Finsupp.range_linearCombination] at hmem
    obtain ⟨c, rfl⟩ := hmem
    exact ⟨_, LinearMap.mem_range_self _ c, isTwoRho_linearCombination_simpleTorus_iff.mp hy⟩
  · rintro ⟨_, ⟨c, rfl⟩, h⟩
    exact ⟨_, isTwoRho_linearCombination_simpleTorus_iff.mpr h⟩

/-- At most one coweight represents `2ρ` when the Cartan matrix is nonsingular, in particular in
finite type. -/
theorem IsTwoRho.eq_of_det_ne_zero [Fintype ι] [DecidableEq ι] (hdet : D.cartan.det ≠ 0) {y y' : Y}
    (hy : D.IsTwoRho y) (hy' : D.IsTwoRho y') : y = y' := by
  have hmem := sub_mem hy.mem_span_simpleTorus hy'.mem_span_simpleTorus
  rw [← Finsupp.range_linearCombination] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 : D.cartan.mulVec c = 0 := funext fun i => by
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (D.symmetrizer_pos i).ne') ?_
    rw [← pairing_linearCombination_root_coroot_eq_mulVec,
      ← pairing_root_linearCombination_eq_symmetrizer_mul, hc]
    simp [hy, hy']
  have hc0 : c = 0 := DFunLike.coe_injective (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  rw [← sub_eq_zero, ← hc, hc0, map_zero]

end TauCeti.CartanDatum
