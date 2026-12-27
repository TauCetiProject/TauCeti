/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ColumnDiagram
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Branching
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Product

/-!
# The branching map of the definite theta-lift weights

At each place `τ` of `Φ`, the definite top and bottom weights are the Young diagrams of their
columns twisted by the shift of the last lift. The shortened and kept columns split the top
diagram as in `TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`, which gives an integer
matrix `br` with `br ∘ ρ_top(diag(g, z)) = ∏_τ z_τ ^ n_τ • ρ_bottom(g) ∘ br`, `n_τ` the definite
branching exponent, with bounded Gram norm, whose complex multiples are all the maps equivariant
for `diag(u, 1)`, `u` unitary. A fixed such matrix is the *branching map*.

## Main definitions

* `TauCeti.ThetaLift.definiteTopDiagram`, `TauCeti.ThetaLift.definiteBottomDiagram`: the Young
  diagrams of the definite weights.
* `TauCeti.ThetaLift.definiteShift`: the determinant shift of the last lift.
* `TauCeti.ThetaLift.IsBranchingMap`: an integer matrix is a branching map.
* `TauCeti.ThetaLift.branching`: the branching map.

## Main results

* `TauCeti.ThetaLift.definiteTopWeight_eq_rowLen_definiteTopDiagram` (and the bottom analogue):
  the weights are the diagrams twisted by the shift.
* `TauCeti.ThetaLift.exists_isBranchingMap`: a branching map exists.
* `TauCeti.ThetaLift.isBranchingMap_branching`: the branching map is a branching map.
* `TauCeti.ThetaLift.IsBranchingMap.mul_prodSchurRep_glBlockSucc`: a branching map is
  equivariant for the block inclusion `g ↦ diag(g, 1)`.

## Provenance

The predicate, its existence and the chosen map follow `New.Data.IsBranchingMap`,
`New.Data.exists_isBranchingMap` and `New.Data.branching` in [ShortProof]. Two deviations: the
norm bound is the one of `TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`, in terms of any
bound `L` for the total number of cells of the bottom diagrams, rather than `exp(x ^ 70)`; and
the equivariance is stated over every commutative ring in `Type`, in particular over every field
of characteristic zero.

## References

* [ShortProof]: [grh-lean](https://github.com/lsernau/grh-lean),
  `grh/src/New/UpperBound/Objects/Columns.lean` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Matrix YoungDiagram TauCeti.DualWeylModule

namespace TauCeti.ThetaLift

/-- The Young diagram of the top weight of a chain of `m + 1` definite theta lifts: it has the
definite column counts of `definiteTopWeight` as columns of height `h` below the top rank. -/
def definiteTopDiagram (k step m a g κ₁ : ℕ) : YoungDiagram :=
  columnDiagram (k + (m + 1) * (2 * step) - 1 + 1)
    (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))

/-- The Young diagram of the bottom weight: it has the kept and shortened column counts of
`definiteBottomWeight` as columns of height `h` below the corank-one rank. -/
def definiteBottomDiagram (k step m a g κ₁ : ℕ) : YoungDiagram :=
  columnDiagram (k + (m + 1) * (2 * step) - 1)
    (branchColumnCount
      (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
      (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)))

/-- The row `i` of the top diagram counts the top columns of height above `i`. -/
theorem rowLen_definiteTopDiagram (k step m a g κ₁ i : ℕ) :
    (definiteTopDiagram k step m a g κ₁).rowLen i =
      ∑ h ∈ Ioo i (k + (m + 1) * (2 * step) - 1 + 1),
        definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h :=
  rowLen_columnDiagram _ _ _

/-- The row `i` of the bottom diagram counts the kept and shortened columns of height above `i`. -/
theorem rowLen_definiteBottomDiagram (k step m a g κ₁ i : ℕ) :
    (definiteBottomDiagram k step m a g κ₁).rowLen i =
      ∑ h ∈ Ioo i (k + (m + 1) * (2 * step) - 1),
        branchColumnCount
          (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
          (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)) h :=
  rowLen_columnDiagram _ _ _

/-- The top weight with determinant shift `e` is the top diagram twisted by `e`. -/
theorem definiteTopWeight_eq_rowLen_definiteTopDiagram (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1 + 1)) :
    definiteTopWeight k step m a g κ₁ e i = (definiteTopDiagram k step m a g κ₁).rowLen i + e := by
  rw [definiteTopWeight_apply, columnHighestWeight_def, rowLen_definiteTopDiagram, Nat.cast_sum,
    add_comm]

/-- The bottom weight with determinant shift `e` is the bottom diagram twisted by `e`. -/
theorem definiteBottomWeight_eq_rowLen_definiteBottomDiagram (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1)) :
    definiteBottomWeight k step m a g κ₁ e i =
      (definiteBottomDiagram k step m a g κ₁).rowLen i + e := by
  rw [definiteBottomWeight_apply, columnHighestWeight_def, rowLen_definiteBottomDiagram,
    Nat.cast_sum, add_comm]

/-- The determinant shift of the last of `m + 1` definite lifts: half the rank `k + 2 m step`
before the lift minus the last lift weight `κ₁ + 2 m g`. -/
def definiteShift (k step m g κ₁ : ℕ) : ℤ :=
  (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ)))

/-- The determinant shift is half the old rank minus the last lift weight. -/
theorem definiteShift_def (k step m g κ₁ : ℕ) :
    definiteShift k step m g κ₁ =
      (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ))) := (rfl)

/-- A diagram with columns of height below `n + 1` has at most `n` rows. -/
private theorem colLen_zero_columnDiagram_succ_le (n : ℕ) (κ : ℕ → ℕ) :
    (columnDiagram (n + 1) κ).colLen 0 ≤ n := by
  by_contra! h
  have hmem := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  rw [rowLen_columnDiagram, sum_eq_zero fun x hx ↦ by simp only [mem_Ioo] at hx; omega] at hmem
  exact Nat.lt_irrefl 0 hmem

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (k step m g : ℕ) (a κ₁ : Φ → ℕ)
  [∀ τ, DecidableEq (BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
    (definiteTopDiagram k step m (a τ) g (κ₁ τ)))]
  [∀ τ, DecidableEq (BoundedSSYT (k + (m + 1) * (2 * step) - 1)
    (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))]

/-- An integer matrix `br` from the tableau coordinates of the top weights to those of the
bottom weights of the definite chains at the places `τ` is a **branching map** if its complex
points are nonzero; if over every commutative ring
`br ∘ ρ_top(diag(g, z)) = ∏_τ z_τ ^ n_τ • ρ_bottom(g) ∘ br`, with `n_τ` the definite branching
exponent; if its squared operator norm for the Gram norms is at most `((L ^ L) ^ 3) ^ 2`
whenever `L` bounds the total number of cells of the bottom diagrams; and if every complex
matrix equivariant for `diag(u, 1)`, `u` unitary, is a complex multiple of `br`. -/
def IsBranchingMap
    (br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ) : Prop :=
  br.map (Int.castRingHom ℂ) ≠ 0 ∧
  (∀ (T : Type) [CommRing T] (x : Φ → GL (Fin (k + (m + 1) * (2 * step) - 1)) T) (z : Φ → Tˣ),
    br.map (Int.castRingHom T) *
        (prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) *
            glBlockSucc T _ (x τ)) : Matrix _ _ T) =
      (∏ τ, ((z τ ^ definiteBranchExponent k step m (a τ) g (κ₁ τ) : Tˣ) : T)) •
        ((prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ)) x : Matrix _ _ T) *
          br.map (Int.castRingHom T))) ∧
  (∀ L : ℕ, ∑ τ, (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).cells.card ≤ L →
    ∀ ξ : (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) → ℂ,
      (star (br.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
          prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1)
            (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ)) *ᵥ
            (br.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
        (((L : ℝ) ^ L) ^ 3) ^ 2 *
          (star ξ ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
            (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ)) *ᵥ ξ).re) ∧
  (∀ M : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℂ,
    (∀ u : Φ → unitaryGroup (Fin (k + (m + 1) * (2 * step) - 1)) ℂ,
      M * (prodSchurRep (R := ℂ) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ glBlockSucc ℂ _ (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * M) →
    ∃ c : ℂ, M = c • br.map (Int.castRingHom ℂ))

/-- **Existence of the branching map.** If `k` is positive and at every place the kept columns
fit within the top columns, then there is a branching map for the definite chains. -/
theorem exists_isBranchingMap (hk : 0 < k)
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    ∃ br, IsBranchingMap k step m g a κ₁ br := by
  have hkept : definiteColumnCount k step (m + 1) 0 (g - step) (g - step)
      (k + (m + 1) * (2 * step) - 1) = 0 := definiteColumnCount_pred_finalRank (by omega) _ _
  have hν (τ : Φ) (i : ℕ) : (definiteTopDiagram k step m (a τ) g (κ₁ τ)).rowLen i =
      (columnDiagram (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).rowLen i +
      (columnDiagram (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))).rowLen i := by
    rw [rowLen_definiteTopDiagram, rowLen_columnDiagram, rowLen_columnDiagram, ← sum_add_distrib]
    exact sum_congr rfl fun h hh ↦
      (Nat.sub_add_cancel (hle τ h (Ioo_subset_Ioo_left (Nat.zero_le i) hh))).symm
  have hκ₀ (τ : Φ) (i : ℕ) : (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).rowLen i =
      ((columnDiagram (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).dropRows 1).rowLen i +
      (columnDiagram (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))).rowLen i := by
    rw [rowLen_definiteBottomDiagram, rowLen_dropRows, rowLen_columnDiagram, rowLen_columnDiagram,
      add_comm 1 i]
    simp only [branchColumnCount_def, sum_add_distrib]
    rw [add_comm]
    congr 1
    · simpa only [Ico_add_one_left_eq_Ioo] using sum_Ico_add' (fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h) (i + 1)
            (k + (m + 1) * (2 * step) - 1) 1
    · refine sum_subset (Ioo_subset_Ioo_right (Nat.le_succ _)) fun h hh hout ↦ ?_
      obtain rfl : h = k + (m + 1) * (2 * step) - 1 := by simp only [mem_Ioo] at hh hout; omega
      exact hkept
  have hexp (τ : Φ) : definiteShift k step m g (κ₁ τ) +
      (((columnDiagram (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).rowLen 0 : ℕ) : ℤ) =
        definiteBranchExponent k step m (a τ) g (κ₁ τ) := by
    have hsum := sum_columnHighestWeight_sub_sum_branchColumnCount (hle τ)
      ((k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ τ : ℤ) + m * (2 * (g : ℤ))))
    rw [hkept, Nat.cast_zero, add_zero] at hsum
    rw [definiteShift_def, definiteBranchExponent_def]
    simp only [definiteTopWeight_apply, definiteBottomWeight_apply]
    rw [hsum, rowLen_columnDiagram, Nat.cast_sum]
  obtain ⟨br, hne, heq, hnorm, huniq⟩ := exists_int_prodBranchingMatrix (q := 0)
    (N := fun _ ↦ k + (m + 1) * (2 * step) - 1) (fun τ ↦ definiteShift k step m g (κ₁ τ))
    hν hκ₀ (fun _ ↦ colLen_zero_columnDiagram_succ_le _ _)
    (fun _ ↦ colLen_zero_columnDiagram_succ_le _ _) fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
  simp only [hexp] at heq
  exact ⟨br, hne, heq,
    fun L hL ↦ hnorm L ((sum_le_sum fun τ _ ↦ card_filter_le _ _).trans hL), huniq⟩

/-- **The branching map** of the definite chains: a fixed integer matrix satisfying
`IsBranchingMap`, when `k` is positive and the kept columns fit within the top columns. -/
noncomputable def branching (hk : 0 < k)
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ :=
  Classical.choose (exists_isBranchingMap k step m g a κ₁ hk hle)

/-- The branching map is a branching map. -/
theorem isBranchingMap_branching (hk : 0 < k)
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    IsBranchingMap k step m g a κ₁ (branching k step m g a κ₁ hk hle) :=
  Classical.choose_spec (exists_isBranchingMap k step m g a κ₁ hk hle)

variable {k step m g a κ₁} in
/-- A branching map intertwines `g ↦ ρ_top(diag(g, 1))` with `ρ_bottom` over every commutative
ring. -/
theorem IsBranchingMap.mul_prodSchurRep_glBlockSucc
    {br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ}
    (hbr : IsBranchingMap k step m g a κ₁ br) (T : Type) [CommRing T]
    (x : Φ → GL (Fin (k + (m + 1) * (2 * step) - 1)) T) :
    br.map (Int.castRingHom T) *
        (prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ glBlockSucc T _ (x τ)) : Matrix _ _ T) =
      (prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ)) x : Matrix _ _ T) *
        br.map (Int.castRingHom T) := by
  have h1 : (Fin.snoc (1 : Fin (k + (m + 1) * (2 * step) - 1) → Tˣ) 1 :
      Fin (k + (m + 1) * (2 * step) - 1 + 1) → Tˣ) = 1 :=
    Fin.snoc_init_self (1 : Fin (k + (m + 1) * (2 * step) - 1 + 1) → Tˣ)
  simpa only [Pi.one_apply, h1, map_one, one_mul, _root_.one_zpow, Units.val_one, prod_const_one,
    one_smul] using hbr.2.1 T x 1

end TauCeti.ThetaLift
