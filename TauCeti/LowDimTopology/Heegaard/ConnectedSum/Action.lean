/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Homology
public import TauCeti.LowDimTopology.Heegaard.CurveAction

/-!
# The action of curves on the hat complex of `Y # #ᵏ (S¹ × S²)`

The connected sum `Y # (S¹ × S²)` of a pointed Heegaard diagram with the genus-one diagram of
`S¹ × S²`, taken in a region `r₀` containing a basepoint
(`TauCeti.HeegaardRegionSystem.sumCircleTimesSphere`), adds an `α`-curve and a `β`-curve meeting
in two points `p = 0` and `q = 1`, which bound the two bigons `B₁` and `B₂`; the rest of `r₀` is
joined to the lens they enclosed by a tube. The new `α`-arc starting at `p` separates `B₁` from
`r₀`, and so does the new `β`-arc starting at `p`. A curve entering `B₁` across the first and
leaving it across the second, then returning through the tube, is a closed curve dual to the new
`α`-curve: it meets it once, and it is the generator of `H₁(S¹ × S²)`. Its crossing data
(`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereDualCycle`) is a dual cycle in the sense of
`TauCeti.HeegaardRegionSystem.dualCycles`. The curves of the original diagram stay closed curves of
the connected sum, crossing no new arc
(`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereDualCyclesInl`).

When the original diagram is nice and weakly admissible, this file computes their actions on the
hat complex `CF̂(Y) ⊗ W` of the connected sum, `W` the span of `p` and `q`
(`TauCeti.HeegaardRegionSystem.hatCurveAction`):

* the new dual curve acts by `1 ⊗ (p ↦ q, q ↦ 0)`: of the two bigons from `(x, p)` to `(x, q)`,
  which cancel in the hat differential, only `B₁` has a boundary crossed by the curve
  (`TauCeti.HeegaardRegionSystem.hatCurveCoefficient_sumCircleTimesSphereDualCycle`);
* an old curve acts by `A_γ ⊗ 1`
  (`TauCeti.HeegaardRegionSystem.hatCurveCoefficient_sumCircleTimesSphereDualCyclesInl`).

Iterating, the `k`-fold connected sum `Y # #ᵏ (S¹ × S²)`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere`) carries the `k` dual curves of its
summands (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualCycle`), and the `j`-th of
them sends the generator `(x, ε)` to `(x, ε')`, where `ε'` changes `p` to `q` on the `j`-th new
curve, if `ε j = p`, and to zero otherwise
(`TauCeti.HeegaardRegionSystem.hatCurveCoefficient_iterateSumCircleTimesSphereDualCycle`). For the
diagram of `#ᵏ (S¹ × S²)` this is wedging with the `j`-th basis vector of the exterior algebra
`Λ^* 𝔽₂ᵏ`; see `TauCeti.LowDimTopology.Heegaard.ConnectedSum.Exterior`.

As elsewhere in `TauCeti.LowDimTopology.Heegaard`, these are counts of domains rather than of
holomorphic disks.

## Main definitions

* `TauCeti.HeegaardRegionSystem.sumCircleTimesSphereDualCycle`: the crossing data of the curve
  dual to the new `α`-curve of the connected sum with `S¹ × S²`.
* `TauCeti.HeegaardRegionSystem.sumCircleTimesSphereDualCyclesInl`: the crossing data of the
  curves of the original diagram, in the connected sum.
* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualCycle`: the crossing data of the
  `k` dual curves of the `k`-fold connected sum.

## Main results

* `TauCeti.HeegaardRegionSystem.hatCurveCoefficient_sumCircleTimesSphereDualCycle`,
  `TauCeti.HeegaardRegionSystem.hatCurveCoefficient_sumCircleTimesSphereDualCyclesInl`: the
  actions of the new and of the old curves on the hat complex of the connected sum.
* `TauCeti.HeegaardRegionSystem.hatCurveCoefficient_iterateSumCircleTimesSphereDualCycle`: the
  action of the `j`-th dual curve on the hat complex of the `k`-fold connected sum.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 (the `H₁`-action and the Floer
  homology of `#ᵏ (S¹ × S²)`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Function

/-! ### The curves of the connected sum -/

section Curves

variable [Fintype Point] (r₀ : Region)

/-- A curve of the original diagram crosses no new arc of the connected sum with `S¹ × S²`, and its
intersection number with the `α`-part of the boundary of a domain is that with the old regions. -/
theorem alphaBoundaryPairing_sumCircleTimesSphere_elim_zero (c : Point → ℤ)
    (D : Region ⊕ Fin 2 → ℤ) :
    (H.sumCircleTimesSphere r₀).alphaBoundaryPairing (Sum.elim c 0) D =
      H.alphaBoundaryPairing c (D ∘ Sum.inl) := by
  simp [alphaBoundaryPairing_def, Fintype.sum_sum_type]

/-- A curve of the original diagram crosses no new arc of the connected sum with `S¹ × S²`, and its
intersection number with the `β`-part of the boundary of a domain is that with the old regions. -/
theorem betaBoundaryPairing_sumCircleTimesSphere_elim_zero (c : Point → ℤ)
    (D : Region ⊕ Fin 2 → ℤ) :
    (H.sumCircleTimesSphere r₀).betaBoundaryPairing (Sum.elim c 0) D =
      H.betaBoundaryPairing c (D ∘ Sum.inl) := by
  simp [betaBoundaryPairing_def, Fintype.sum_sum_type]

/-- The crossing data of the **curves of the original diagram** in the connected sum with
`S¹ × S²`: they cross no new arc. -/
def sumCircleTimesSphereDualCyclesInl : H.dualCycles →+ (H.sumCircleTimesSphere r₀).dualCycles where
  toFun γ := ⟨(Sum.elim (γ : (Point → ℤ) × (Point → ℤ)).1 0,
      Sum.elim (γ : (Point → ℤ) × (Point → ℤ)).2 0), mem_dualCycles_iff.mpr fun D => by
    rw [alphaBoundaryPairing_sumCircleTimesSphere_elim_zero,
      betaBoundaryPairing_sumCircleTimesSphere_elim_zero]
    exact mem_dualCycles_iff.mp γ.property _⟩
  map_zero' := Subtype.ext <| Prod.ext (funext <| by rintro (p | _) <;> simp)
    (funext <| by rintro (p | _) <;> simp)
  map_add' γ γ' := Subtype.ext <| Prod.ext (funext <| by rintro (p | _) <;> simp)
    (funext <| by rintro (p | _) <;> simp)

@[simp]
theorem coe_sumCircleTimesSphereDualCyclesInl (γ : H.dualCycles) :
    (H.sumCircleTimesSphereDualCyclesInl r₀ γ : (Point ⊕ Fin 2 → ℤ) × (Point ⊕ Fin 2 → ℤ)) =
      (Sum.elim (γ : (Point → ℤ) × (Point → ℤ)).1 0,
        Sum.elim (γ : (Point → ℤ) × (Point → ℤ)).2 0) :=
  (rfl)

variable [DecidableEq Point]

/-- A curve crossing only the new `α`-arc starting at `p`, once, from `r₀` into the bigon `B₁`,
meets the `α`-part of the boundary of a domain `D` in `D(B₁) - D(r₀)` points. -/
theorem alphaBoundaryPairing_sumCircleTimesSphere_single (D : Region ⊕ Fin 2 → ℤ) :
    (H.sumCircleTimesSphere r₀).alphaBoundaryPairing (Pi.single (Sum.inr 0) 1) D =
      D (Sum.inr 0) - D (Sum.inl r₀) := by
  simp [alphaBoundaryPairing_def, Pi.single_apply]

/-- A curve crossing only the new `β`-arc starting at `p`, once, from the bigon `B₁` into `r₀`,
meets the `β`-part of the boundary of a domain `D` in `D(r₀) - D(B₁)` points. -/
theorem betaBoundaryPairing_sumCircleTimesSphere_single (D : Region ⊕ Fin 2 → ℤ) :
    (H.sumCircleTimesSphere r₀).betaBoundaryPairing (Pi.single (Sum.inr 0) 1) D =
      D (Sum.inl r₀) - D (Sum.inr 0) := by
  simp [betaBoundaryPairing_def, Pi.single_apply]

/-- The crossing data of the **curve dual to the new `α`-curve** of the connected sum with
`S¹ × S²`: it crosses the new `α`-arc starting at `p` from `r₀` into the bigon `B₁`, leaves `B₁`
across the new `β`-arc starting at `p`, and returns to its start through the tube. It meets the new
`α`-curve once and represents the generator of `H₁(S¹ × S²)`. -/
def sumCircleTimesSphereDualCycle : (H.sumCircleTimesSphere r₀).dualCycles :=
  ⟨(Pi.single (Sum.inr 0) 1, Pi.single (Sum.inr 0) 1), mem_dualCycles_iff.mpr fun D => by
    rw [alphaBoundaryPairing_sumCircleTimesSphere_single,
      betaBoundaryPairing_sumCircleTimesSphere_single, sub_add_sub_cancel', sub_self]⟩

@[simp]
theorem coe_sumCircleTimesSphereDualCycle :
    (H.sumCircleTimesSphereDualCycle r₀ : (Point ⊕ Fin 2 → ℤ) × (Point ⊕ Fin 2 → ℤ)) =
      (Pi.single (Sum.inr 0) 1, Pi.single (Sum.inr 0) 1) :=
  (rfl)

end Curves

/-! ### Their actions on the hat complex -/

section Action

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {r₀ : Region} {χ : Region → ℤ}

omit [DecidableEq Region] [Fintype Region] in
/-- The two bigons are distinct domains. -/
private theorem sum_elim_zero_single_zero_ne_one :
    (Sum.elim 0 (Pi.single 0 1) : Region ⊕ Fin 2 → ℤ) ≠
      (Sum.elim 0 (Pi.single 1 1) : Region ⊕ Fin 2 → ℤ) :=
  fun h => by simpa using congrFun h (Sum.inr 0)

/-- Every curve of the connected sum with `S¹ × S²` has coefficient zero from `(x, q)` to
`(y, p)`: no domain of the hat differential goes from `q` to `p`. -/
theorem hatCurveCoefficient_sumCircleTimesSphere_one_zero (hr₀ : r₀ ∈ Set.range H.basepoint)
    (γ : (H.sumCircleTimesSphere r₀).dualCycles) (x y : H.Generator) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀) γ
        (H.addBasepointGenerator r₀ x 1) (H.addBasepointGenerator r₀ y 0) = 0 :=
  hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty _
    (H.hatDomains_sumCircleTimesSphere_one_zero r₀ hr₀ x y)

variable {H} in
/-- When the original diagram is nice, every curve of the connected sum with `S¹ × S²` has
coefficient zero from `(x, p)` to `(y, q)` for `x ≠ y`: no domain of the hat differential goes
from one to the other. -/
theorem IsNice.hatCurveCoefficient_sumCircleTimesSphere_zero_one_of_ne
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hN : H.IsNice χ)
    (γ : (H.sumCircleTimesSphere r₀).dualCycles) {x y : H.Generator} (hxy : x ≠ y) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀) γ
        (H.addBasepointGenerator r₀ x 0) (H.addBasepointGenerator r₀ y 1) = 0 :=
  hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty _
    (hN.hatDomains_sumCircleTimesSphere_zero_one_of_ne r₀ hr₀ hxy)

/-- **The dual curve of `S¹ × S²` acts by `p ↦ q`.** When `r₀` contains a basepoint and the
original diagram is nice and weakly admissible, the coefficient of the action of the curve dual to
the new `α`-curve on the hat complex of the connected sum with `S¹ × S²`, from `(x, i)` to
`(y, j)`, is `1` exactly when `x = y`, `i = p` and `j = q`. Of the two bigons from `(x, p)` to
`(x, q)`, only `B₁` has a boundary that the curve crosses. -/
theorem hatCurveCoefficient_sumCircleTimesSphereDualCycle [DecidableEq Point]
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hN : H.IsNice χ) (hW : H.WeaklyAdmissible)
    (x y : H.Generator) (i j : Fin 2) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀)
        (H.sumCircleTimesSphereDualCycle r₀) (H.addBasepointGenerator r₀ x i)
        (H.addBasepointGenerator r₀ y j) =
      if x = y ∧ i = 0 ∧ j = 1 then 1 else 0 := by
  obtain ⟨z₀, hz₀⟩ := hr₀
  -- Between generators with the same new point, the counted domains vanish on the bigons and on
  -- `r₀`, which contains a basepoint, so the curve does not meet their boundaries.
  have hself (i : Fin 2) : (H.sumCircleTimesSphere r₀).hatCurveCoefficient
      (sumCircleTimesSphereEuler χ r₀) (H.sumCircleTimesSphereDualCycle r₀)
      (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y i) = 0 := by
    rw [hatCurveCoefficient_def, H.hatDomains_sumCircleTimesSphere_self r₀ ⟨z₀, hz₀⟩]
    refine finsum_mem_of_eqOn_zero ?_
    rintro _ ⟨E, hE, rfl⟩
    have hz := (mem_hatDomains_iff.mp hE).2.1 z₀
    simp [alphaBoundaryPairing_sumCircleTimesSphere_single, ← hz₀, hz]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · simpa using hself 0
  · by_cases hxy : x = y
    · subst hxy
      rw [hatCurveCoefficient_def,
        hN.hatDomains_sumCircleTimesSphere_zero_one_self r₀ ⟨z₀, hz₀⟩ hW x,
        finsum_mem_pair (sum_elim_zero_single_zero_ne_one (Region := Region)),
        coe_sumCircleTimesSphereDualCycle, alphaBoundaryPairing_sumCircleTimesSphere_single,
        alphaBoundaryPairing_sumCircleTimesSphere_single]
      simp
    · simp [hN.hatCurveCoefficient_sumCircleTimesSphere_zero_one_of_ne ⟨z₀, hz₀⟩ _ hxy, hxy]
  · simp [H.hatCurveCoefficient_sumCircleTimesSphere_one_zero ⟨z₀, hz₀⟩]
  · simpa using hself 1

/-- **An old curve acts on the old factor.** When `r₀` contains a basepoint and the original
diagram is nice and weakly admissible, the coefficient of the action of a curve of the original
diagram on the hat complex of the connected sum with `S¹ × S²`, from `(x, i)` to `(y, j)`, is its
coefficient from `x` to `y` when `i = j`, and zero otherwise. -/
theorem hatCurveCoefficient_sumCircleTimesSphereDualCyclesInl (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hN : H.IsNice χ) (hW : H.WeaklyAdmissible) (γ : H.dualCycles) (x y : H.Generator)
    (i j : Fin 2) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀)
        (H.sumCircleTimesSphereDualCyclesInl r₀ γ) (H.addBasepointGenerator r₀ x i)
        (H.addBasepointGenerator r₀ y j) =
      if i = j then H.hatCurveCoefficient χ γ x y else 0 := by
  -- Between generators with the same new point, the counted domains are the old ones, extended
  -- by zero on the bigons.
  have hself (i : Fin 2) : (H.sumCircleTimesSphere r₀).hatCurveCoefficient
      (sumCircleTimesSphereEuler χ r₀) (H.sumCircleTimesSphereDualCyclesInl r₀ γ)
      (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y i) =
        H.hatCurveCoefficient χ γ x y := by
    rw [hatCurveCoefficient_def, H.hatDomains_sumCircleTimesSphere_self r₀ hr₀,
      finsum_mem_image fun E _ E' _ h => by simpa using congrArg (· ∘ Sum.inl) h]
    simp [hatCurveCoefficient_def, alphaBoundaryPairing_sumCircleTimesSphere_elim_zero]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · simpa using hself 0
  · -- From `p` to `q` the counted domains are bigons, whose boundaries the old curve misses.
    by_cases hxy : x = y
    · subst hxy
      rw [hatCurveCoefficient_def, hN.hatDomains_sumCircleTimesSphere_zero_one_self r₀ hr₀ hW x,
        finsum_mem_pair (sum_elim_zero_single_zero_ne_one (Region := Region)),
        coe_sumCircleTimesSphereDualCyclesInl, alphaBoundaryPairing_sumCircleTimesSphere_elim_zero,
        alphaBoundaryPairing_sumCircleTimesSphere_elim_zero, Sum.elim_comp_inl, Sum.elim_comp_inl]
      simp
    · simp [hN.hatCurveCoefficient_sumCircleTimesSphere_zero_one_of_ne hr₀ _ hxy]
  · simp [H.hatCurveCoefficient_sumCircleTimesSphere_one_zero hr₀]
  · simpa using hself 1

end Action

/-! ### The `k`-fold connected sum -/

section Iterate

variable [Fintype Point] [DecidableEq Point] (r₀ : Region)

/-- The crossing data of the `k` **dual curves of the `k`-fold connected sum**
`Y # #ᵏ (S¹ × S²)`: the `j`-th is the curve dual to the new `α`-curve of the `j`-th connected sum,
which crosses no arc added later. -/
def iterateSumCircleTimesSphereDualCycle :
    ∀ k, Fin k → (H.iterateSumCircleTimesSphere r₀ k).dualCycles
  | 0 => Fin.elim0
  | k + 1 => Fin.lastCases
      ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereDualCycle (IteratedSum.inl r₀ k))
      fun j => (H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereDualCyclesInl
        (IteratedSum.inl r₀ k) (iterateSumCircleTimesSphereDualCycle k j)

/-- The last dual curve of the `(k + 1)`-fold connected sum is the dual curve of its last
summand. -/
@[simp]
theorem iterateSumCircleTimesSphereDualCycle_last (k : ℕ) :
    H.iterateSumCircleTimesSphereDualCycle r₀ (k + 1) (Fin.last k) =
      (H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereDualCycle
        (IteratedSum.inl r₀ k) := by
  simp only [iterateSumCircleTimesSphereDualCycle]
  exact Fin.lastCases_last

/-- The earlier dual curves of the `(k + 1)`-fold connected sum are those of the `k`-fold one. -/
@[simp]
theorem iterateSumCircleTimesSphereDualCycle_castSucc (k : ℕ) (j : Fin k) :
    H.iterateSumCircleTimesSphereDualCycle r₀ (k + 1) j.castSucc =
      (H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereDualCyclesInl (IteratedSum.inl r₀ k)
        (H.iterateSumCircleTimesSphereDualCycle r₀ k j) := by
  simp only [iterateSumCircleTimesSphereDualCycle]
  exact Fin.lastCases_castSucc j

variable [DecidableEq Region] [Fintype Region] {r₀} {χ : Region → ℤ}

/-- **The action of the dual curves of `Y # #ᵏ (S¹ × S²)`.** When `r₀` contains a basepoint and
the original diagram is nice and weakly admissible, the coefficient of the action of the `j`-th
dual curve of the `k`-fold connected sum, from the generator `(x, ε)` to the generator `(y, δ)`,
is `1` exactly when `x = y`, `ε` chooses `p` on the `j`-th new curve, and `δ` is `ε` with `p`
changed to `q` there. -/
theorem hatCurveCoefficient_iterateSumCircleTimesSphereDualCycle
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hN : H.IsNice χ) (hW : H.WeaklyAdmissible) :
    ∀ (k : ℕ) (j : Fin k) (x y : H.Generator) (ε δ : Fin k → Fin 2),
      (H.iterateSumCircleTimesSphere r₀ k).hatCurveCoefficient
          (iterateSumCircleTimesSphereEuler χ r₀ k)
          (H.iterateSumCircleTimesSphereDualCycle r₀ k j)
          (H.iterateSumCircleTimesSphereGenerator r₀ x k ε)
          (H.iterateSumCircleTimesSphereGenerator r₀ y k δ) =
        if x = y ∧ ε j = 0 ∧ δ = update ε j 1 then 1 else 0
  | 0, j => j.elim0
  | k + 1, j => by
    intro x y ε δ
    have hr₀' := H.inl_mem_range_basepoint_iterateSumCircleTimesSphere hr₀ k
    have hN' := (isNice_iterateSumCircleTimesSphere_iff hr₀ k).mpr hN
    have hW' := (H.weaklyAdmissible_iterateSumCircleTimesSphere_iff r₀ k).mpr hW
    have hgen (x y : H.Generator) (ε' δ' : Fin k → Fin 2) :
        H.iterateSumCircleTimesSphereGenerator r₀ x k ε' =
          H.iterateSumCircleTimesSphereGenerator r₀ y k δ' ↔ x = y ∧ ε' = δ' :=
      ⟨fun h => by
        simpa using H.iterateSumCircleTimesSphereGenerator_injective r₀ k (a₁ := (x, ε'))
          (a₂ := (y, δ')) h,
        fun ⟨hxy, hεδ⟩ => hxy ▸ hεδ ▸ rfl⟩
    -- The `(k + 1)`-fold sum is the connected sum of the `k`-fold one with `S¹ × S²`.
    rw [iterateSumCircleTimesSphereGenerator_succ, iterateSumCircleTimesSphereGenerator_succ,
      iterateSumCircleTimesSphereEuler_succ]
    induction j using Fin.lastCases with
    | last =>
      rw [iterateSumCircleTimesSphereDualCycle_last]
      refine ((H.iterateSumCircleTimesSphere r₀ k).hatCurveCoefficient_sumCircleTimesSphereDualCycle
        hr₀' hN' hW' _ _ _ _).trans ?_
      refine if_congr ?_ rfl rfl
      have hδ : δ = update ε (Fin.last k) 1 ↔ Fin.init δ = Fin.init ε ∧ δ (Fin.last k) = 1 := by
        conv_lhs => rw [← Fin.snoc_init_self δ, ← Fin.snoc_init_self ε, Fin.update_snoc_last,
          Fin.snoc_inj]
      rw [hgen, hδ]
      tauto
    | cast j =>
      rw [iterateSumCircleTimesSphereDualCycle_castSucc]
      refine (hatCurveCoefficient_sumCircleTimesSphereDualCyclesInl
        (H.iterateSumCircleTimesSphere r₀ k) hr₀' hN' hW' _ _ _ _ _).trans ?_
      rw [hatCurveCoefficient_iterateSumCircleTimesSphereDualCycle hr₀ hN hW k j, ← ite_and]
      refine if_congr ?_ rfl rfl
      have hδ : δ = update ε j.castSucc 1 ↔
          Fin.init δ = update (Fin.init ε) j 1 ∧ δ (Fin.last k) = ε (Fin.last k) := by
        conv_lhs => rw [← Fin.snoc_init_self δ, ← Fin.snoc_init_self ε, ← Fin.snoc_update,
          Fin.snoc_inj]
      rw [hδ]
      simp only [Fin.init]
      tauto

end Iterate

end HeegaardRegionSystem

end TauCeti
