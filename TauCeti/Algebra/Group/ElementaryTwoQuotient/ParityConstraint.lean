/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ElementaryTwoQuotient.TorsionImage
public import TauCeti.LinearAlgebra.LinearMap.JointConstraint

/-!
# Parity constraints along the torsion-image filtration

Let `A` be a commutative group with square quotient `B = A / A²` and torsion-image filtration
`B_0 ⊆ B_1 ⊆ ⋯` (`TauCeti.torsionImageFiltration`). For `𝔽₂`-linear maps `a : V → U` and
`s : V → B`, the joint constraint map at level `t` is
`L_t = LinearMap.jointConstraintMap a s B_t : V → U × B / B_t`, `v ↦ (a v, s v mod B_t)`.

This file follows `L_t` along the filtration. Its kernels increase with `t`; at `t = 0` the
kernel is `ker a ⊓ ker s` (by `simp`, as `B_0 = 0`), and once `B_e = B` it is `ker a`. When `A`
is torsion and `s (v - v₀)` is the square class of `b ∈ A`, the vector `v` lies in the translate
`v₀ + ker L_t` exactly when `a v = a v₀` and the obstruction threshold of `b` is at most `t`.
So the vectors in `v₀ + ker L_{t+1}` but not in `v₀ + ker L_t` are those whose obstruction has
threshold exactly `t + 1`; when `V` is finite-dimensional their number is the difference of the
rank counts of `LinearMap.ncard_vadd_ker_jointConstraintMap_sdiff`.

In fixed-fibre counts for central extensions (Wood, *Nonabelian Cohen–Lenstra moments*, Duke
Math. J. 168 (2019), §4.1, Proposition 4.1 and equation (6)), `V = 𝔽₂^N` is the space of degree
parities, `a` is the class map to the abelianization and `s` the lift-square map; for odd `q > 1`
with `v₂(q - 1) = t + 1`, the parities whose fibres have fixed points form `v₀ + ker L_t`
(compare `TauCeti.exists_pow_sub_one_eq_pow_iff_obstructionThreshold_lt`).

## Main results

* `LinearMap.ker_jointConstraintMap_torsionImageFiltration_mono`: the kernels of `L_t` increase
  with `t`.
* `LinearMap.ker_jointConstraintMap_torsionImageFiltration_eq_ker`: the kernel at a level where
  the filtration is exhausted is `ker a`.
* `LinearMap.mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff`: membership in
  `v₀ + ker L_t` in terms of the obstruction threshold.
* `LinearMap.mem_vadd_ker_jointConstraintMap_torsionImageFiltration_sdiff_iff`: the vectors of
  `v₀ + ker L_{t+1}` outside `v₀ + ker L_t` are those of exact threshold `t + 1`.
-/

public section

open TauCeti
open scoped Pointwise

namespace LinearMap

variable {A V U : Type*} [CommGroup A] [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup U]
  [Module (ZMod 2) U] (a : V →ₗ[ZMod 2] U) (s : V →ₗ[ZMod 2] ElementaryTwoQuotient A)

/-- The kernels of the joint constraint maps `L_t` along the torsion-image filtration increase
with `t`. -/
theorem ker_jointConstraintMap_torsionImageFiltration_mono :
    Monotone fun t ↦ ker (a.jointConstraintMap s (torsionImageFiltration A t)) :=
  (ker_jointConstraintMap_mono a s).comp torsionImageFiltration_mono

/-- In a torsion group, if `2 ^ e` kills every element of `2`-power order, then `B_e = B` and
`ker L_e = ker a`. -/
theorem ker_jointConstraintMap_torsionImageFiltration_eq_ker (hA : IsMulTorsion A) {e : ℕ}
    (he : ∀ (x : A) (k : ℕ), x ^ 2 ^ k = 1 → x ^ 2 ^ e = 1) :
    ker (a.jointConstraintMap s (torsionImageFiltration A e)) = ker a := by
  rw [torsionImageFiltration_eq_top hA he, ker_jointConstraintMap_top]

/-- **Surviving parities and the threshold.** In a torsion group `A`, if `s (v - v₀)` is the
square class of `b`, then `v ∈ v₀ + ker L_t` exactly when `a v = a v₀` and the obstruction
threshold of `b` is at most `t`. -/
theorem mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff (hA : IsMulTorsion A)
    {v₀ v : V} {b : A} (hb : s (v - v₀) = elementaryTwoQuotientMk b) (t : ℕ) :
    v ∈ v₀ +ᵥ (ker (a.jointConstraintMap s (torsionImageFiltration A t)) : Set V) ↔
      a v = a v₀ ∧ obstructionThreshold b ≤ t := by
  rw [mem_vadd_ker_jointConstraintMap_iff, hb, obstructionThreshold_le_iff hA]

/-- **Exact thresholds.** In a torsion group `A`, if `s (v - v₀)` is the square class of `b`, then
`v` lies in `v₀ + ker L_{t+1}` but not in `v₀ + ker L_t` exactly when `a v = a v₀` and the
obstruction threshold of `b` is `t + 1`. -/
theorem mem_vadd_ker_jointConstraintMap_torsionImageFiltration_sdiff_iff (hA : IsMulTorsion A)
    {v₀ v : V} {b : A} (hb : s (v - v₀) = elementaryTwoQuotientMk b) (t : ℕ) :
    v ∈ (v₀ +ᵥ (ker (a.jointConstraintMap s (torsionImageFiltration A (t + 1))) : Set V)) \
        (v₀ +ᵥ (ker (a.jointConstraintMap s (torsionImageFiltration A t)) : Set V)) ↔
      a v = a v₀ ∧ obstructionThreshold b = t + 1 := by
  rw [Set.mem_sdiff, mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff a s hA hb,
    mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff a s hA hb]
  by_cases h : a v = a v₀
  · simp only [h, true_and]
    omega
  · simp [h]

end LinearMap
