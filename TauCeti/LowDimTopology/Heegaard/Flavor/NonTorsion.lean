/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.EpsilonTower
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# The bottom of the tower and the non-torsion degrees of `HF⁻`

Let `H` be a Heegaard diagram, given by its region incidence data `TauCeti.HeegaardRegionSystem`,
whose combinatorial minus differential squares to zero, let `gr` be a Maslov grading of its
generators, and let `c` be an `ε`-class of generators (on an actual diagram, a spin^c structure
`s`). The correction term `d(Y, s)` is defined through `HF⁺(c)`, as the bottom of the image of
`HF^∞(c)`; this file reads it off `HF⁻(c)` instead, as the top degree of a class of `HF⁻(c)` that
no power of `U` kills, when `HF⁻(c)` has rank one over `(ZMod 2)[U]`, as for a rational homology
sphere.

* **The non-torsion degrees.** `IsMaslovGrading.epsilonNonTorsionDegrees` is the set of degrees
  of the homogeneous classes of `HF⁻(c)` killed by no power of `U`; these are the classes with
  nonzero image in `HF^∞`
  (`IsMaslovGrading.mem_epsilonNonTorsionDegrees_iff_minusToInfinity_ne_zero`).
* **The tower of a class of rank one.** When `HF⁻(c)` has rank one, the degrees of the tower of
  `c` are exactly `epsilonTowerBottom + 2 k`, `k : ℕ`
  (`IsMaslovGrading.epsilonTowerDegrees_eq_range_of_finrank_eq_one`, in
  `TauCeti.LowDimTopology.Heegaard.Flavor.EpsilonTower`), and a nonzero class of the tower killed
  by `U ^ N` has degree `epsilonTowerBottom + 2 k` with `k < N`
  (`IsMaslovGrading.exists_lt_eq_epsilonTowerBottom_add_two_mul`).
* **Degrees of `HF⁻(c)`.** If `U` kills the bottom class `y = π(b)`, then `U b` comes from `HF⁻(c)`
  and gives a class of degree `epsilonTowerBottom - 2` that no power of `U` kills. Conversely, a
  homogeneous class `a` of `HF⁻(c)` no power of `U` kills is `U ^ N b` for a class `b` of `HF^∞(c)`
  whose degree is too large to come from `HF⁻`, as the degrees of `HF⁻` are bounded above; the
  image of `b` is then a nonzero class of the tower killed by `U ^ N`. The first argument only needs
  `HF⁻(c)` to have positive rank
  (`IsMaslovGrading.epsilonTowerBottom_sub_two_mem_epsilonNonTorsionDegrees`). So in rank one the
  non-torsion degrees are exactly `epsilonTowerBottom - 2 - 2 k`
  (`IsMaslovGrading.epsilonNonTorsionDegrees_eq_range_of_finrank_eq_one`), and
  `epsilonTowerBottom - 2` is the greatest of them
  (`IsMaslovGrading.isGreatest_epsilonNonTorsionDegrees`).

In the conventions of Ozsváth and Szabó the least degree of the tower is `epsilonTowerBottom - 2`
(see `TauCeti.LowDimTopology.Heegaard.Flavor.Tower`), so `d(Y, s)` is the greatest degree of a
class of `HF⁻(c)` that is not `U`-torsion, for the `HF⁻` of this library, whose `CF⁻` is spanned by
the chains `U ^ k x` with `k ≥ 0`. Ozsváth and Szabó's `CF⁻` is spanned by those with `k > 0`
instead, and multiplication by `U` identifies the two, lowering degrees by two; so in their
conventions `d(Y, s)` is two more than the greatest degree of a class of `HF⁻(Y, s)` that is not
`U`-torsion. For `S³`, `d(S³) = 0`, while their `HF⁻(S³)` has its top class in degree `-2`. In this
form the correction term is computed from `HF⁻`, which is the side that the duality between
`HF⁺(-Y)` and `HF⁻(Y)` pairs with `HF⁺(-Y)`.

The hypothesis of rank one is needed. For a graded module `(ZMod 2)[U] ⊕ (ZMod 2)[U]` with the
units in degrees `0` and `-2`, the two towers of the cokernel of its localization start in degrees
`2` and `0`, so their bottom is `0`, while the greatest non-torsion degree is `0`, not `-2`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonNonTorsionDegrees`: the degrees of the
  homogeneous classes of `HF⁻(c)` that no power of `U` kills.

## Main results

* `IsMaslovGrading.epsilonTowerBottom_sub_two_mem_epsilonNonTorsionDegrees`: in positive rank,
  `epsilonTowerBottom - 2` is a non-torsion degree of `HF⁻(c)`.
* `IsMaslovGrading.epsilonNonTorsionDegrees_eq_range_of_finrank_eq_one`: in rank one, the
  non-torsion degrees of `HF⁻(c)` are `epsilonTowerBottom - 2 - 2 k`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isGreatest_epsilonNonTorsionDegrees` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_eq_of_isGreatest`: in rank one,
  the bottom of the tower is two more than the greatest non-torsion degree of `HF⁻(c)`.

## References

* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term as the least degree of the image of `HF^∞(Y, s)` in `HF⁺(Y, s)`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes `CF^∞`, `CF⁻`,
  `CF⁺` and their long exact sequence).
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} [DecidableEq H.EpsilonClass]
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}
  {gr : H.Generator → ℚ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

namespace IsMaslovGrading

section NonTorsion

variable (hd) in
/-- The **non-torsion degrees of the `ε`-class `c`**: the degrees `q` of the homogeneous classes of
the summand `HF⁻(c)` that no power of `U` kills. On a graded module over `(ZMod 2)[U]` on which `U`
lowers the degree, these are the homogeneous classes that are not torsion. -/
def epsilonNonTorsionDegrees (h : H.IsMaslovGrading χ gr) (c : H.EpsilonClass) : Set ℚ :=
  {q | ∃ a ∈ (h.minusHomologyGrading hd).piece q, a ∈ H.minusHomologySummand hd c ∧
    ∀ k : ℕ, (X : (ZMod 2)[X]) ^ k • a ≠ 0}

/-- A degree `q` is a non-torsion degree of `c` exactly when some class of `HF⁻(c)` of degree `q`
is killed by no power of `U`. -/
theorem mem_epsilonNonTorsionDegrees_iff (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    {q : ℚ} :
    q ∈ h.epsilonNonTorsionDegrees hd c ↔ ∃ a ∈ (h.minusHomologyGrading hd).piece q,
      a ∈ H.minusHomologySummand hd c ∧ ∀ k : ℕ, (X : (ZMod 2)[X]) ^ k • a ≠ 0 :=
  Iff.rfl

/-- A degree `q` is a non-torsion degree of `c` exactly when some class of `HF⁻(c)` of degree `q`
has nonzero image in `HF^∞`, as the kernel of `HF⁻ → HF^∞` is the `U`-power torsion. -/
theorem mem_epsilonNonTorsionDegrees_iff_minusToInfinity_ne_zero (h : H.IsMaslovGrading χ gr)
    {c : H.EpsilonClass} {q : ℚ} :
    q ∈ h.epsilonNonTorsionDegrees hd c ↔ ∃ a ∈ (h.minusHomologyGrading hd).piece q,
      a ∈ H.minusHomologySummand hd c ∧ H.minusToInfinity hd a ≠ 0 := by
  simp only [mem_epsilonNonTorsionDegrees_iff, Ne, minusToInfinity_eq_zero_iff, not_exists]

end NonTorsion

section NonTorsionDegrees

variable {c : H.EpsilonClass}

/-- **In positive rank, `epsilonTowerBottom - 2` is a non-torsion degree of `c`.** If `HF⁻(c)` has
positive rank, the tower of `c` is nonempty, and `U` kills a class `y = π(b)` at its bottom, with
`b` in `HF^∞(c)` of the same degree; so `U b` comes from a class of `HF⁻(c)` of degree
`epsilonTowerBottom - 2`, which no power of `U` kills since `U` acts injectively on `HF^∞` and
`b ≠ 0`. -/
theorem epsilonTowerBottom_sub_two_mem_epsilonNonTorsionDegrees (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) ≠ 0) :
    h.epsilonTowerBottom hd c - 2 ∈ h.epsilonNonTorsionDegrees hd c := by
  obtain ⟨y, hy, hyr, hyc, hy0⟩ := h.mem_epsilonTowerDegrees_iff.mp
    (h.isLeast_epsilonTowerBottom ((h.epsilonTowerDegrees_nonempty_iff_finrank_ne_zero c).mpr hc)).1
  have hXy := h.X_smul_eq_zero_of_mem_plusHomologyGrading_piece_epsilonTowerBottom hy hyr hyc
  obtain ⟨b, hb, hbc, rfl⟩ :=
    h.exists_infinityToPlus_eq_of_mem_plusHomologyGrading_piece hy hyr hyc
  obtain ⟨a, ha, hac, haX⟩ := h.exists_minusToInfinity_eq_of_mem_infinityHomologyGrading_piece
    (h.X_smul_mem_infinityHomologyGrading_piece hb) (Submodule.smul_mem _ _ hbc)
    ((exact_minusToInfinity_infinityToPlus hd _).mp (by rw [map_smul, hXy]))
  refine ⟨a, ha, hac, fun k hk => hy0 ?_⟩
  have hb0 : b = 0 := (X_pow_smul_infinityHomology_bijective hd (k + 1)).1 <| by
    simp only [smul_zero, pow_succ, mul_smul, ← haX, ← map_smul, hk, map_zero]
  rw [hb0, map_zero]

/-- **The non-torsion degrees of a class of rank one.** If `HF⁻(c)` has rank one, the degrees of
the homogeneous classes of `HF⁻(c)` that no power of `U` kills are exactly
`epsilonTowerBottom - 2 - 2 k` for `k : ℕ`.

A class `a` of degree `p` no power of `U` kills has a nonzero image in `HF^∞(c)`, which is
`U ^ N b` for a class `b` of `HF^∞(c)` of degree `p + 2 N`. For `N` large this degree exceeds those
of `HF⁻`, so the image of `b` in `HF⁺` is a nonzero class of the tower killed by `U ^ N`, of degree
`epsilonTowerBottom + 2 k` with `k < N`. -/
theorem epsilonNonTorsionDegrees_eq_range_of_finrank_eq_one (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) :
    h.epsilonNonTorsionDegrees hd c =
      Set.range fun k : ℕ => h.epsilonTowerBottom hd c - 2 - 2 * k := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, hac, ha0⟩ := h.mem_epsilonNonTorsionDegrees_iff_minusToInfinity_ne_zero.mp hp
    -- The degrees of `HF⁻` are at most `B`, and `p + 2 N` is above `B`.
    obtain ⟨B, hB⟩ := (Set.finite_range gr).bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt ((B - p) / 2)
    obtain ⟨b, hb, hbc, hbX⟩ := h.exists_X_pow_smul_eq_of_mem_infinityHomologyGrading_piece
      (by simpa using h.isHomogeneous_minusToInfinity.map_mem ha)
      (mem_infinityHomologySummand_iff.mpr (by
        rw [← minusToInfinity_minusHomologyProjection, mem_minusHomologySummand_iff.mp hac])) N
    have hyb : H.infinityToPlus hd b ≠ 0 := fun h0 => by
      obtain ⟨a', ha', -, ha'b⟩ := h.exists_minusToInfinity_eq_of_mem_infinityHomologyGrading_piece
        hb hbc ((exact_minusToInfinity_infinityToPlus hd b).mp h0)
      obtain ⟨x, k, hxk⟩ := h.exists_eq_sub_two_mul_of_mem_minusHomologyGrading_piece ha'
        (by rintro rfl; exact ha0 (by rw [← hbX, ← ha'b, map_zero, smul_zero]))
      have := hB ⟨x, rfl⟩
      have : (0 : ℚ) ≤ k := k.cast_nonneg
      rw [div_lt_iff₀ two_pos] at hN
      linarith
    obtain ⟨k, hkN, hk⟩ := h.exists_lt_eq_epsilonTowerBottom_add_two_mul hc
      (by simpa using h.isHomogeneous_infinityToPlus.map_mem hb) ⟨b, rfl⟩
      (by rw [mem_plusHomologySummand_iff, ← infinityToPlus_infinityHomologyProjection,
        mem_infinityHomologySummand_iff.mp hbc])
      hyb (by rw [← map_smul, hbX, (exact_minusToInfinity_infinityToPlus hd).apply_apply_eq_zero])
    obtain ⟨j, rfl⟩ : ∃ j, N = k + 1 + j := ⟨N - k - 1, by omega⟩
    exact ⟨j, by push_cast at hk; linarith⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨a, ha, hac, hat⟩ :=
      h.epsilonTowerBottom_sub_two_mem_epsilonNonTorsionDegrees (by rw [hc]; exact one_ne_zero)
    exact ⟨_, h.X_pow_smul_mem_minusHomologyGrading_piece ha k, Submodule.smul_mem _ _ hac,
      fun m hm => hat (m + k) (by rwa [pow_add, mul_smul])⟩

/-- **The bottom of the tower is two more than the greatest non-torsion degree.** If `HF⁻(c)` has
rank one, `epsilonTowerBottom - 2` is the greatest degree of a homogeneous class of `HF⁻(c)` that
no power of `U` kills. -/
theorem isGreatest_epsilonNonTorsionDegrees (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) :
    IsGreatest (h.epsilonNonTorsionDegrees hd c) (h.epsilonTowerBottom hd c - 2) := by
  rw [h.epsilonNonTorsionDegrees_eq_range_of_finrank_eq_one hc]
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  have : (0 : ℚ) ≤ k := k.cast_nonneg
  linarith

/-- If `HF⁻(c)` has rank one and `m` is the greatest degree of a homogeneous class of `HF⁻(c)`
that no power of `U` kills, the bottom of the tower of `c` is `m + 2`. -/
theorem epsilonTowerBottom_eq_of_isGreatest (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) {m : ℚ}
    (hm : IsGreatest (h.epsilonNonTorsionDegrees hd c) m) : h.epsilonTowerBottom hd c = m + 2 := by
  have := (h.isGreatest_epsilonNonTorsionDegrees hc).unique hm
  linarith

end NonTorsionDegrees

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
