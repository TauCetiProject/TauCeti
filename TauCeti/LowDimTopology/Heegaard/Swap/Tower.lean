/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.NonTorsion
public import TauCeti.LowDimTopology.Heegaard.Swap.Duality
public import TauCeti.LowDimTopology.Heegaard.Swap.Summand
import TauCeti.Algebra.Module.GradedModule.Polynomial
import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence

/-!
# The tower of `HF⁺(-Y)` and the non-torsion degrees of `HF⁻(Y)`

Exchanging the `α`- and `β`-curves of a pointed Heegaard diagram of `Y` gives a diagram of `-Y`
(`TauCeti.HeegaardRegionSystem.swap`), graded by the negated Maslov grading, whose complex `CF⁺` is
the graded dual of the complex `CF⁻` of `Y` for the pairing
`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing`, which pairs degree `q` with degree `2 - q`
(`TauCeti.LowDimTopology.Heegaard.Swap.Duality`). This file shows that the duality matches the
tower of `HF⁺(-Y)` with the non-torsion part of `HF⁻(Y)`, `ε`-class by `ε`-class: for an `ε`-class
`c` of `Y` and the corresponding class `c'` of `-Y`
(`TauCeti.HeegaardRegionSystem.swapEpsilonClassEquiv`),

`q` is a tower degree of `c'` exactly when `2 - q` is a non-torsion degree of `c`

(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_epsilonTowerDegrees_swap_iff`). In the rational
homology sphere case, when `HF⁻(c)` has rank one, the bottoms of the two towers therefore add up to
`4` (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_swap_of_finrank_eq_one`). In
the conventions of Ozsváth and Szabó the correction term is `d = epsilonTowerBottom - 2`
(`TauCeti.LowDimTopology.Heegaard.Flavor.EpsilonTower`), so this is the orientation law
`d(-Y, s) = -d(Y, s)` (Ozsváth–Szabó, *Absolutely graded Floer homologies*, Proposition 4.2),
for the gradings of `Y` and `-Y` related by negation.

**Boundaries in duality.** A chain of `CF⁺(-Y)` of degree `q` pairing to zero with every cycle of
`CF⁻(Y)` of degree `2 - q` is a boundary, and symmetrically
(`TauCeti.InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_left` and `_right`). The pairing
is also compatible with `U ^ k`, which is self-adjoint
(`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_X_pow_smul`), and with the projections onto the
summands of corresponding `ε`-classes
(`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_plusEpsilonProjection`).

* **A tower degree of `c'` gives a non-torsion degree of `c`.** Let `y ≠ 0` be a class of
  `HF⁺(c')` of degree `q` in the image of `HF^∞`. Suppose every class of `HF⁻(c)` of degree `2 - q`
  is `U`-torsion. For a cycle `w` of `CF⁻(Y)` of degree `2 - q`, the class of its projection `P w`
  onto `c` is then killed by some `U ^ k`, so `U ^ k P w = ∂⁻ e`. As the image of `HF^∞` is
  `U`-divisible, `y = U ^ k z` for a class `z` of `HF⁺(c')`, the class of a cycle `ζ` supported on
  `c'`. So `⟨y, w⟩ = ⟨ζ, U ^ k w⟩ = ⟨ζ, U ^ k P w⟩ = ⟨ζ, ∂⁻ e⟩ = ⟨∂⁺ ζ, e⟩ = 0`, and the cycles
  representing `y` are boundaries, a contradiction.
* **A non-torsion degree of `c` gives a tower degree of `c'`.** Let `a` be a class of `HF⁻(c)` of
  degree `2 - q` that no power of `U` kills, and take `M` so large that `q + 2 M - 1` exceeds every
  degree of `HF⁻(-Y)`. If `U ^ M` killed `HF⁺(c')` in degree `q + 2 M`, the same computation would
  make `U ^ M a` pair to zero with all of `HF⁺(-Y)` in degree `q + 2 M`, hence vanish. So some class
  `z` of `HF⁺(c')` of degree `q + 2 M` has `U ^ M z ≠ 0`. Its image under the connecting map
  `HF⁺ → HF⁻` has degree `q + 2 M - 1`, too large for `HF⁻(-Y)`, so it vanishes and `z` comes from
  `HF^∞`; then so does `U ^ M z`, a nonzero class of `HF⁺(c')` of degree `q`.

As throughout these files, the differentials count domains and `∂⁻ ∘ ∂⁻ = 0` is a hypothesis; the
gradings are relative Maslov gradings, so the statements concern the gradings of `Y` and `-Y`
related by negation, not their absolute normalizations.

## Main results

* `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_plusEpsilonProjection`: the projections onto
  the summands of corresponding `ε`-classes are adjoint.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_epsilonTowerDegrees_swap_iff`: the tower degrees
  of `c'` in `HF⁺(-Y)` are `2` minus the non-torsion degrees of `c` in `HF⁻(Y)`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_swap_of_finrank_eq_one`: when
  `HF⁻(c)` has rank one, the bottom of the tower of `c'` is `4` minus the bottom of the tower of
  `c`.

## References

* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 and
  Proposition 4.2 (the correction term and its behaviour under orientation reversal).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 and Proposition 2.5 (the diagram
  `(Σ, β, α, z)` of `-Y` and the duality between `HF⁺(-Y)` and `HF⁻(Y)`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

/-! ### Adjointness of `U ^ k` and of the projections -/

section Adjoint

variable [DecidableEq H.EpsilonClass] [DecidableEq H.swap.EpsilonClass]

/-- **The projections onto corresponding summands are adjoint.** Projecting a chain of `CF⁺(-Y)`
onto the summand of the class `c'` of `-Y` corresponding to an `ε`-class `c` of `Y` is adjoint to
projecting a chain of `CF⁻(Y)` onto the summand of `c`: the pairing is diagonal on the generators,
and a generator lies in `c` exactly when it lies in `c'`. -/
theorem swapPlusMinusPairing_plusEpsilonProjection (c : H.EpsilonClass)
    (v : (H.swap.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.swap.minusLattice (ZMod 2))
    (b : H.Generator →₀ (ZMod 2)[X]) :
    H.swapPlusMinusPairing (ZMod 2) (H.swap.plusEpsilonProjection (H.swapEpsilonClassEquiv c) v)
        b =
      H.swapPlusMinusPairing (ZMod 2) v (H.epsilonProjection (ZMod 2)[X] (ZMod 2)[X] c b) := by
  induction v using Submodule.Quotient.induction_on with | H a => ?_
  rw [plusEpsilonProjection_mk, swapPlusMinusPairing_mk, swapPlusMinusPairing_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : H.swap.epsilonClass (H.swapGeneratorEquiv x) = H.swapEpsilonClassEquiv c ↔
      H.epsilonClass x = c := by
    rw [← swapEpsilonClassEquiv_epsilonClass, Equiv.apply_eq_iff_eq]
  by_cases hc : H.epsilonClass x = c <;> simp [hc, hx]

/-- Moving `U ^ k` and the projection onto the summand of `c'` across the pairing:
`⟨U ^ k P' v, b⟩ = ⟨v, U ^ k P b⟩`, where `P'` and `P` project onto the summands of `c'` and `c`. -/
private theorem swapPlusMinusPairing_X_pow_smul_plusEpsilonProjection (c : H.EpsilonClass) (k : ℕ)
    (v : (H.swap.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.swap.minusLattice (ZMod 2))
    (b : H.Generator →₀ (ZMod 2)[X]) :
    H.swapPlusMinusPairing (ZMod 2)
        ((X : (ZMod 2)[X]) ^ k • H.swap.plusEpsilonProjection (H.swapEpsilonClassEquiv c) v) b =
      H.swapPlusMinusPairing (ZMod 2) v
        ((X : (ZMod 2)[X]) ^ k • H.epsilonProjection (ZMod 2)[X] (ZMod 2)[X] c b) := by
  rw [swapPlusMinusPairing_X_pow_smul, swapPlusMinusPairing_plusEpsilonProjection, map_smul]

end Adjoint

/-! ### Boundaries in duality -/

section Boundary

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ} {gr : H.Generator → ℚ}

/-- **Boundaries in duality.** For the negated grading on `-Y`, a chain of `CF⁺(-Y)` of degree `q`
which pairs to zero with every cycle of `CF⁻(Y)` of degree `2 - q` is a boundary, and a chain of
`CF⁻(Y)` of degree `2 - q` which pairs to zero with every cycle of `CF⁺(-Y)` of degree `q` is a
boundary. -/
private theorem mem_range_differential_of_forall_swap (h : H.IsMaslovGrading χ gr) (q : ℚ) :
    (∀ v ∈ (H.swap.plusGrading (ZMod 2) fun x' => -gr (H.swapGeneratorEquiv.symm x')).piece q,
      (∀ w ∈ H.minusGradedPiece (ZMod 2) gr (2 - q), H.minusDifferential χ w = 0 →
        H.swapPlusMinusPairing (ZMod 2) v w = 0) →
      v ∈ LinearMap.range (H.swap.plusDifferential χ)) ∧
    ∀ w ∈ H.minusGradedPiece (ZMod 2) gr (2 - q),
      (∀ v ∈ (H.swap.plusGrading (ZMod 2) fun x' => -gr (H.swapGeneratorEquiv.symm x')).piece q,
        H.swap.plusDifferential χ v = 0 → H.swapPlusMinusPairing (ZMod 2) v w = 0) →
      w ∈ LinearMap.range (H.minusDifferential χ) := by
  -- The two complexes, over `ZMod 2`, are in duality for the pairing.
  have hl : ∀ p,
      ∀ v ∈ (H.swap.plusGrading (ZMod 2) fun x' => -gr (H.swapGeneratorEquiv.symm x')).piece p,
        (∀ w ∈ (H.minusGrading (ZMod 2) gr).piece (2 - p),
          H.swapPlusMinusPairing (ZMod 2) v w = 0) → v = 0 := fun _ _ hv hw =>
    eq_zero_of_forall_swapPlusMinusPairing_eq_zero_left hv fun w hw' =>
      hw w (by rwa [minusGrading_piece])
  have hr : ∀ p, ∀ w ∈ (H.minusGrading (ZMod 2) gr).piece (2 - p),
      (∀ v ∈ (H.swap.plusGrading (ZMod 2) fun x' => -gr (H.swapGeneratorEquiv.symm x')).piece p,
        H.swapPlusMinusPairing (ZMod 2) v w = 0) → w = 0 := fun _ _ hw hv =>
    eq_zero_of_forall_swapPlusMinusPairing_eq_zero_right (by rwa [minusGrading_piece] at hw) hv
  have hfin : ∀ p, FiniteDimensional (ZMod 2) ((H.minusGrading (ZMod 2) gr).piece p) := fun _ => by
    rw [minusGrading_piece]; infer_instance
  have hhom :=
    (isMaslovGrading_swap_iff.mpr h).isHomogeneous_plusDifferential.restrictScalars (ZMod 2)
  have hhom' := h.isHomogeneous_minusDifferential_minusGrading.restrictScalars (ZMod 2)
  have hB := swapPlusMinusPairing_plusDifferential (H := H) χ
  refine ⟨fun v hv hvw => ?_, fun w hw hvw => ?_⟩
  · obtain ⟨u, -, hu⟩ := InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_left hl hr hfin
      hhom hhom' hB hv fun w hw hw0 => hvw w (by rwa [minusGrading_piece] at hw) hw0
    exact ⟨u, hu⟩
  · obtain ⟨u, -, hu⟩ := InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_right hl hr hfin
      hhom hhom' hB (p := q) (by rwa [minusGrading_piece]) hvw
    exact ⟨u, hu⟩

end Boundary

/-! ### The tower of `-Y` -/

namespace IsMaslovGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  [DecidableEq H.EpsilonClass] [DecidableEq H.swap.EpsilonClass]
  {χ : Region → ℤ} {gr : H.Generator → ℚ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}
  {c : H.EpsilonClass} {q : ℚ}

/-- **A tower degree of `-Y` gives a non-torsion degree of `Y`.** If `q` is a tower degree of the
class of `-Y` corresponding to `c`, then some class of `HF⁻(c)` of degree `2 - q` is killed by no
power of `U`. -/
theorem sub_mem_epsilonNonTorsionDegrees_of_mem_epsilonTowerDegrees_swap
    (h : H.IsMaslovGrading χ gr)
    (hq : q ∈ (isMaslovGrading_swap_iff.mpr h).epsilonTowerDegrees
      ((minusDifferential_swap_comp_self_eq_zero_iff χ).mpr hd) (H.swapEpsilonClassEquiv c)) :
    2 - q ∈ h.epsilonNonTorsionDegrees hd c := by
  have h' := isMaslovGrading_swap_iff.mpr h
  obtain ⟨y, hy, hyr, hyc, hy0⟩ := h'.mem_epsilonTowerDegrees_iff.mp hq
  by_contra hnt
  refine hy0 ?_
  obtain ⟨b, hb, hbc, rfl⟩ :=
    h'.exists_infinityToPlus_eq_of_mem_plusHomologyGrading_piece hy hyr hyc
  obtain ⟨v, hv, hvy⟩ := h'.mem_plusHomologyGrading_piece_iff.mp hy
  rw [← hvy, LinearMap.homologyπ_eq_zero_iff]
  refine (mem_range_differential_of_forall_swap h q).1 v hv fun w hw hw0 => ?_
  -- The class of the projection of `w` onto `c` is killed by a power `U ^ k`.
  let w' : LinearMap.ker (H.minusDifferential χ) :=
    ⟨H.epsilonProjection (ZMod 2)[X] (ZMod 2)[X] c w,
      LinearMap.map_mem_ker_of_comp_eq _ (epsilonProjection_comp_minusDifferential c) hw0⟩
  obtain ⟨k, hk⟩ :
      ∃ k : ℕ, (X : (ZMod 2)[X]) ^ k • (H.minusDifferential χ).homologyπ hd w' = 0 := by
    by_contra hk
    push Not at hk
    exact hnt (h.mem_epsilonNonTorsionDegrees_iff.mpr ⟨_, h.mem_minusHomologyGrading_piece_iff.mpr
      ⟨w', epsilonProjection_mem_minusGradedPiece hw, rfl⟩,
      homologyπ_mem_minusHomologySummand (epsilonProjection_epsilonProjection c w), hk⟩)
  rw [← map_smul, LinearMap.homologyπ_eq_zero_iff] at hk
  obtain ⟨e, he⟩ := hk
  -- Divide `b` by `U ^ k` in `HF^∞(c')`, and represent the image in `HF⁺(c')` by a cycle `z`
  -- supported on `c'`.
  obtain ⟨b', -, hb'c, hb'⟩ := h'.exists_X_pow_smul_eq_of_mem_infinityHomologyGrading_piece hb hbc k
  obtain ⟨z, hzc, hzb⟩ := mem_plusHomologySummand_iff_exists.mp
    (show H.swap.infinityToPlus _ b' ∈ H.swap.plusHomologySummand _ (H.swapEpsilonClassEquiv c) by
      rw [mem_plusHomologySummand_iff, ← infinityToPlus_infinityHomologyProjection,
        mem_infinityHomologySummand_iff.mp hb'c])
  -- The cycles `v` and `U ^ k z` have the same class.
  obtain ⟨e', he'⟩ : ((v - (X : (ZMod 2)[X]) ^ k • z : LinearMap.ker (H.swap.plusDifferential χ)) :
      (H.swap.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.swap.minusLattice (ZMod 2)) ∈
      LinearMap.range (H.swap.plusDifferential χ) := by
    rw [← LinearMap.homologyπ_eq_zero_iff, map_sub, map_smul, hvy, hzb, ← map_smul, hb', sub_self]
  have hv' : (v : (H.swap.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.swap.minusLattice (ZMod 2)) =
      H.swap.plusDifferential χ e' + (X : (ZMod 2)[X]) ^ k • (z : _) := by
    rw [he', Submodule.coe_sub, Submodule.coe_smul, sub_add_cancel]
  have he2 : (X : (ZMod 2)[X]) ^ k • H.epsilonProjection (ZMod 2)[X] (ZMod 2)[X] c w =
      H.minusDifferential χ e := by
    rw [he, Submodule.coe_smul]
  -- The boundary `∂⁺ e'` pairs to zero with the cycle `w`.
  have hbd : H.swapPlusMinusPairing (ZMod 2) (H.swap.plusDifferential χ e') w = 0 := by
    rw [swapPlusMinusPairing_plusDifferential, hw0, map_zero]
  -- `⟨U ^ k z, w⟩ = ⟨z, U ^ k P w⟩ = ⟨z, ∂⁻ e⟩ = ⟨∂⁺ z, e⟩ = 0`.
  have hz : H.swapPlusMinusPairing (ZMod 2) ((X : (ZMod 2)[X]) ^ k • (z : _)) w = 0 := by
    rw [← hzc, swapPlusMinusPairing_X_pow_smul_plusEpsilonProjection, he2,
      ← swapPlusMinusPairing_plusDifferential, LinearMap.mem_ker.mp z.property, map_zero,
      LinearMap.zero_apply]
  rw [hv', map_add, LinearMap.add_apply, hbd, hz, add_zero]

/-- **The duality step towards the tower of `-Y`.** If `U ^ M` does not kill a class of `HF⁻(c)`
of degree `2 - q`, then it does not kill some class of `HF⁺(c')` of degree `q + 2 M`: otherwise
`U ^ M` times a cycle representing the class would pair to zero with every cycle of `CF⁺(-Y)` of
degree `q + 2 M`, and so would be a boundary. -/
private theorem exists_X_pow_smul_ne_zero_swap (h : H.IsMaslovGrading χ gr) {M : ℕ}
    {a : H.minusHomology χ hd} (ha : a ∈ (h.minusHomologyGrading hd).piece (2 - q))
    (hac : a ∈ H.minusHomologySummand hd c) (hat : (X : (ZMod 2)[X]) ^ M • a ≠ 0) :
    ∃ z ∈ ((isMaslovGrading_swap_iff.mpr h).plusHomologyGrading
        ((minusDifferential_swap_comp_self_eq_zero_iff χ).mpr hd)).piece (q + 2 * M),
      z ∈ H.swap.plusHomologySummand ((minusDifferential_swap_comp_self_eq_zero_iff χ).mpr hd)
          (H.swapEpsilonClassEquiv c) ∧
        (X : (ZMod 2)[X]) ^ M • z ≠ 0 := by
  have h' := isMaslovGrading_swap_iff.mpr h
  -- Represent `a` by a cycle `w` of degree `2 - q` supported on `c`.
  obtain ⟨w₁, hw₁, rfl⟩ := h.mem_minusHomologyGrading_piece_iff.mp ha
  rw [← mem_minusHomologySummand_iff.mp hac, minusHomologyProjection_homologyπ] at hat
  set w : LinearMap.ker (H.minusDifferential χ) :=
    ⟨H.epsilonProjection (ZMod 2)[X] (ZMod 2)[X] c w₁, LinearMap.map_mem_ker_of_comp_eq _
      (epsilonProjection_comp_minusDifferential c) w₁.property⟩
  have hwc : H.epsilonProjection (ZMod 2)[X] (ZMod 2)[X] c w = w :=
    epsilonProjection_epsilonProjection c (w₁ : H.Generator →₀ (ZMod 2)[X])
  by_contra hz
  push Not at hz
  refine hat ?_
  rw [← map_smul, LinearMap.homologyπ_eq_zero_iff]
  have hMw : (X : (ZMod 2)[X]) ^ M • (w : H.Generator →₀ (ZMod 2)[X]) ∈
      H.minusGradedPiece (ZMod 2) gr (2 - (q + 2 * M)) := by
    have hw : (w : H.Generator →₀ (ZMod 2)[X]) ∈ (H.minusGrading (ZMod 2) gr).piece (2 - q) := by
      rw [minusGrading_piece]
      exact epsilonProjection_mem_minusGradedPiece hw₁
    have := InternalGrading.X_pow_smul_mem_piece (G := H.minusGrading (ZMod 2) gr)
      (fun _ _ hx => by rw [minusGrading_piece] at hx ⊢; exact X_smul_mem_minusGradedPiece hx) M hw
    rw [minusGrading_piece] at this
    convert this using 2
    rw [nsmul_eq_mul]
    ring
  refine (mem_range_differential_of_forall_swap h (q + 2 * M)).2 _ hMw fun v hv hv0 => ?_
  -- The projection of `v` onto `c'` is a cycle whose class is killed by `U ^ M`.
  let v' : LinearMap.ker (H.swap.plusDifferential χ) :=
    ⟨H.swap.plusEpsilonProjection (H.swapEpsilonClassEquiv c) v,
      LinearMap.map_mem_ker_of_comp_eq _ (plusEpsilonProjection_comp_plusDifferential _) hv0⟩
  have hPv : (v' : (H.swap.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.swap.minusLattice (ZMod 2)) ∈
      (H.swap.plusGrading (ZMod 2) fun x' => -gr (H.swapGeneratorEquiv.symm x')).piece
        (q + 2 * M) := by
    obtain ⟨v₀, hv₀, hvv₀⟩ := mem_plusGrading_piece_iff.mp hv
    rw [Subtype.coe_mk, ← hvv₀, plusEpsilonProjection_mk]
    exact mk_mem_plusGrading_piece (epsilonProjection_mem_infinityGradedPiece hv₀)
  have hv'0 := hz _ (h'.mem_plusHomologyGrading_piece_iff.mpr ⟨v', hPv, rfl⟩)
    (homologyπ_mem_plusHomologySummand (plusEpsilonProjection_plusEpsilonProjection _ v))
  rw [← map_smul, LinearMap.homologyπ_eq_zero_iff] at hv'0
  obtain ⟨e, he⟩ := hv'0
  have he2 : (X : (ZMod 2)[X]) ^ M • H.swap.plusEpsilonProjection (H.swapEpsilonClassEquiv c) v =
      H.swap.plusDifferential χ e := by
    rw [he, Submodule.coe_smul]
  -- `⟨v, U ^ M w⟩ = ⟨U ^ M P' v, w⟩ = ⟨∂⁺ e, w⟩ = ⟨e, ∂⁻ w⟩ = 0`.
  rw [Submodule.coe_smul, ← hwc, ← swapPlusMinusPairing_X_pow_smul_plusEpsilonProjection, he2,
    swapPlusMinusPairing_plusDifferential, LinearMap.mem_ker.mp w.property, map_zero]

/-- **A non-torsion degree of `Y` gives a tower degree of `-Y`.** If some class of `HF⁻(c)` of
degree `2 - q` is killed by no power of `U`, then `q` is a tower degree of the class of `-Y`
corresponding to `c`. -/
theorem mem_epsilonTowerDegrees_swap_of_sub_mem_epsilonNonTorsionDegrees
    (h : H.IsMaslovGrading χ gr) (hq : 2 - q ∈ h.epsilonNonTorsionDegrees hd c) :
    q ∈ (isMaslovGrading_swap_iff.mpr h).epsilonTowerDegrees
      ((minusDifferential_swap_comp_self_eq_zero_iff χ).mpr hd) (H.swapEpsilonClassEquiv c) := by
  have h' := isMaslovGrading_swap_iff.mpr h
  obtain ⟨a, ha, hac, hat⟩ := h.mem_epsilonNonTorsionDegrees_iff.mp hq
  -- Choose `M` so that `q + 2 M - 1` exceeds the grading of every generator of `-Y`.
  obtain ⟨L, hL⟩ := (Set.finite_range gr).bddBelow
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 - L - q) / 2)
  obtain ⟨z, hz, hzc, hz0⟩ := exists_X_pow_smul_ne_zero_swap h ha hac (hat M)
  -- In that degree, `z` comes from `HF^∞`, and so does `U ^ M z`, of degree `q`.
  have hzr := h'.mem_range_infinityToPlus_of_forall_lt (fun x => by
    have := hL ⟨H.swapGeneratorEquiv.symm x, rfl⟩
    rw [div_lt_iff₀ two_pos] at hM
    linarith) hz
  refine h'.mem_epsilonTowerDegrees_iff.mpr
    ⟨_, ?_, Submodule.smul_mem _ _ hzr, Submodule.smul_mem _ _ hzc, hz0⟩
  simpa using h'.X_pow_smul_mem_plusHomologyGrading_piece hz M

/-- **The tower of `HF⁺(-Y)` is dual to the non-torsion part of `HF⁻(Y)`.** For an `ε`-class `c`
of `Y` and the corresponding class `c'` of `-Y`, graded by the negated grading, `q` is the degree of
a nonzero class of `HF⁺(c')` in the image of `HF^∞` exactly when `2 - q` is the degree of a class of
`HF⁻(c)` killed by no power of `U`. -/
theorem mem_epsilonTowerDegrees_swap_iff (h : H.IsMaslovGrading χ gr) :
    q ∈ (isMaslovGrading_swap_iff.mpr h).epsilonTowerDegrees
        ((minusDifferential_swap_comp_self_eq_zero_iff χ).mpr hd) (H.swapEpsilonClassEquiv c) ↔
      2 - q ∈ h.epsilonNonTorsionDegrees hd c :=
  ⟨h.sub_mem_epsilonNonTorsionDegrees_of_mem_epsilonTowerDegrees_swap,
    h.mem_epsilonTowerDegrees_swap_of_sub_mem_epsilonNonTorsionDegrees⟩

/-- **Orientation reversal of the correction term.** If `HF⁻(c)` has rank one over `(ZMod 2)[U]`,
as for a rational homology sphere, the bottom of the tower of the class of `-Y` corresponding to
`c`, for the negated grading, is `4` minus the bottom of the tower of `c`. Since the correction term
is `d = epsilonTowerBottom - 2` in the conventions of Ozsváth and Szabó, this gives
`d(-Y, s) = -d(Y, s)` once the absolute gradings of `Y` and `-Y` are known to be related by
negation, which is not proved here: the gradings are relative. -/
theorem epsilonTowerBottom_swap_of_finrank_eq_one (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) :
    (isMaslovGrading_swap_iff.mpr h).epsilonTowerBottom
        ((minusDifferential_swap_comp_self_eq_zero_iff χ).mpr hd) (H.swapEpsilonClassEquiv c) =
      4 - h.epsilonTowerBottom hd c := by
  refine (isMaslovGrading_swap_iff.mpr h).epsilonTowerBottom_eq_of_isLeast ⟨?_, fun p hp => ?_⟩
  · rw [h.mem_epsilonTowerDegrees_swap_iff (hd := hd),
      h.epsilonNonTorsionDegrees_eq_range_of_finrank_eq_one hc]
    exact ⟨0, by push_cast; ring⟩
  · rw [h.mem_epsilonTowerDegrees_swap_iff (hd := hd),
      h.epsilonNonTorsionDegrees_eq_range_of_finrank_eq_one hc] at hp
    obtain ⟨k, hk⟩ := hp
    have : (0 : ℚ) ≤ k := k.cast_nonneg
    linarith

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
