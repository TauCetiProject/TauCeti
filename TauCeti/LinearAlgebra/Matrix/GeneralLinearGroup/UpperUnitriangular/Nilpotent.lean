/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular.VanishesBelow
import Mathlib.Tactic.NoncommRing

/-!
# Nilpotence of upper-unitriangular matrix groups

For a ring `R`, filter `U_n(R)` by requiring the entries on the first `r - 1`
superdiagonals to vanish. Multiplication of matrices supported at least `r` and `s`
superdiagonals above the diagonal is supported at least `r + s` superdiagonals above it. This
gives the central-series estimate

```text
[U^r, U^s] ⊆ U^(r+s).
```

The first term is all of `U_n(R)`, while the `n`-th term is trivial. The `r`-th lower central
subgroup lies in `U^(r+1)`, so `U_n(R)` has nilpotency class at most `n - 1` (with truncated
subtraction when `n = 0`), and is therefore solvable, over every ring.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup`: the subgroup `U^r` whose first
  `r - 1` superdiagonals vanish, that is, of the `g` with `g - 1` vanishing below the `r`-th
  superdiagonal in the sense of `Matrix.VanishesBelow`
  (`TauCeti.UpperUnitriangularGroup.mem_superdiagonalSubgroup_iff_vanishesBelow`), equivalently
  in the support submodule `Matrix.vanishesBelowSubmodule`
  (`TauCeti.UpperUnitriangularGroup.mem_superdiagonalSubgroup_iff_sub_one_mem`).
* `TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup_antitone`: the filtration is
  decreasing.
* `TauCeti.UpperUnitriangularGroup.commutator_superdiagonalSubgroup_le`: the central-series
  estimate `[U^r, U^s] ≤ U^(r+s)`.
* `TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup_normal`: every `U^r` is normal.
* `TauCeti.UpperUnitriangularGroup.conj_apply_of_le_add`: conjugation by `Uₙ(R)` does not change
  the entries of `Q ∈ U^r` up to the `r`-th superdiagonal.
* `TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup_le_comap_map`: base change preserves
  every `U^r`.
* `TauCeti.UpperUnitriangularGroup.lowerCentralSeries_le_superdiagonalSubgroup`: the `r`-th
  lower central subgroup lies in `U^(r+1)`.
* `TauCeti.UpperUnitriangularGroup.instIsNilpotent`: upper-unitriangular matrix groups are
  nilpotent.
* `TauCeti.UpperUnitriangularGroup.nilpotencyClass_le`: the nilpotency class is at most the
  cardinality of the index type minus one.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.

Combined with the upper-unitriangular embedding characterization, this gives the implication
from unipotence to solvability.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti.UpperUnitriangularGroup

universe u

variable {R : Type u} [Ring R] {n : ℕ}

/-- For an upper-unitriangular `g`, the matrix `g - 1` vanishes on and below the diagonal. -/
theorem vanishesBelow_one_sub_one
    (g : upperUnitriangularGroup (Fin n) R) :
    VanishesBelow 1
      (((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1) := by
  refine vanishesBelow_iff.2 fun i j hij => ?_
  by_cases hji : j < i
  · simp [Matrix.sub_apply, isUpperTriangular g hji, ne_of_gt hji]
  · have hji' : j = i := by
      apply Fin.ext
      omega
    subst j
    simp [Matrix.sub_apply, apply_diag]

private theorem sub_one_isUpperTriangular
    (g : upperUnitriangularGroup (Fin n) R) :
    Matrix.IsUpperTriangular
      (((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1) :=
  (isUpperTriangular g).sub Matrix.blockTriangular_one

/-- The subgroup `U^r` of upper-unitriangular matrices whose entries below the `r`-th
superdiagonal vanish. Thus `U^1 = U_n`, and `U^n = 1` for `n × n` matrices. -/
def superdiagonalSubgroup (r : ℕ) : Subgroup (upperUnitriangularGroup (Fin n) R) where
  carrier := {g | VanishesBelow r
    (((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1)}
  one_mem' := by
    simpa using VanishesBelow.zero (R := R) (n := n) r
  mul_mem' := by
    intro g h hg hh
    let G := ((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
    let H := ((h : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
    have hprod : VanishesBelow r ((G - 1) * (H - 1)) :=
      hg.mul_isUpperTriangular (sub_one_isUpperTriangular h)
    have hsum : VanishesBelow r ((G - 1) + (H - 1) + (G - 1) * (H - 1)) :=
      (hg.add hh).add hprod
    have heq : G * H - 1 = (G - 1) + (H - 1) + (G - 1) * (H - 1) := by
      noncomm_ring
    -- Reduce subgroup membership to the matrix filtration used to define it.
    change VanishesBelow r (G * H - 1)
    rw [heq]
    exact hsum
  inv_mem' := by
    intro g hg
    let G := ((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
    let Ginv := (((g⁻¹ : upperUnitriangularGroup (Fin n) R) :
      Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
    have hprod : VanishesBelow r ((G - 1) * Ginv) :=
      hg.mul_isUpperTriangular (isUpperTriangular (g⁻¹))
    have heq : Ginv - 1 = -((G - 1) * Ginv) := by
      have hmul : G * Ginv = 1 := by
        -- The two matrices are the values of a unit and its inverse.
        change (g.val : Matrix (Fin n) (Fin n) R) *
          (g.val⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) = 1
        exact Units.mul_inv g.val
      calc
        Ginv - 1 = -(1 - Ginv) := by abel
        _ = -(G * Ginv - 1 * Ginv) := by rw [hmul, one_mul]
        _ = -((G - 1) * Ginv) := by rw [sub_mul]
    -- Reduce subgroup membership to the matrix filtration used to define it.
    change VanishesBelow r (Ginv - 1)
    rw [heq]
    exact hprod.neg

/-- Membership in `U^r` means that the matrix differs from the identity only on the `r`-th and
higher superdiagonals. -/
@[simp]
theorem mem_superdiagonalSubgroup_iff (r : ℕ)
    (g : upperUnitriangularGroup (Fin n) R) :
    g ∈ superdiagonalSubgroup (R := R) r ↔
      ∀ i j, j.val < i.val + r →
        ((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
          (1 : Matrix (Fin n) (Fin n) R) i j := by
  constructor
  · intro hg i j hij
    have h := (vanishesBelow_iff.1 hg) i j hij
    simpa only [Matrix.sub_apply, sub_eq_zero] using h
  · intro hg
    refine vanishesBelow_iff.2 fun i j hij => ?_
    simpa only [Matrix.sub_apply, sub_eq_zero] using hg i j hij

/-- Membership in `U^r` means that `g - 1` vanishes below the `r`-th superdiagonal. -/
theorem mem_superdiagonalSubgroup_iff_vanishesBelow (r : ℕ)
    (g : upperUnitriangularGroup (Fin n) R) :
    g ∈ superdiagonalSubgroup (R := R) r ↔
      VanishesBelow r
        (((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1) :=
  Iff.rfl

/-- Membership in `U^r` means that `g - 1` lies in the support submodule `N_r` of the matrices
vanishing below the `r`-th superdiagonal. -/
theorem mem_superdiagonalSubgroup_iff_sub_one_mem (r : ℕ)
    (g : upperUnitriangularGroup (Fin n) R) :
    g ∈ superdiagonalSubgroup (R := R) r ↔
      ((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1 ∈
        vanishesBelowSubmodule R r :=
  (mem_superdiagonalSubgroup_iff_vanishesBelow r g).trans mem_vanishesBelowSubmodule.symm

/-- The superdiagonal filtration is decreasing: requiring more initial superdiagonals to vanish
gives a smaller subgroup. -/
theorem superdiagonalSubgroup_antitone :
    Antitone (superdiagonalSubgroup (R := R) (n := n)) := by
  intro r s hrs g hg
  exact hg.mono hrs

/-- The first superdiagonal subgroup is the whole upper-unitriangular group. -/
@[simp]
theorem superdiagonalSubgroup_one :
    superdiagonalSubgroup (R := R) (n := n) 1 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  exact vanishesBelow_one_sub_one g

/-- Once the filtration index reaches the matrix size, the superdiagonal subgroup is trivial. -/
theorem superdiagonalSubgroup_eq_bot_of_le {r : ℕ} (hnr : n ≤ r) :
    superdiagonalSubgroup (R := R) (n := n) r = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  apply UpperUnitriangularGroup.ext
  intro i j hij
  have h := (mem_superdiagonalSubgroup_iff r g).mp hg i j (by omega)
  simpa [Matrix.one_apply, hij.ne] using h

/-- Commutators add filtration degrees: `[U^r, U^s] ≤ U^(r+s)`. -/
theorem commutator_superdiagonalSubgroup_le (r s : ℕ) :
    ⁅superdiagonalSubgroup (R := R) (n := n) r,
        superdiagonalSubgroup (R := R) (n := n) s⁆ ≤
      superdiagonalSubgroup (R := R) (n := n) (r + s) := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  let G := ((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  let H := ((h : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  have hGH : VanishesBelow (r + s) ((G - 1) * (H - 1)) := hg.mul hh
  have hHG : VanishesBelow (r + s) ((H - 1) * (G - 1)) := by
    simpa only [Nat.add_comm] using hh.mul hg
  have hdiff : VanishesBelow (r + s) (G * H - H * G) := by
    have heq : G * H - H * G = (G - 1) * (H - 1) - (H - 1) * (G - 1) := by
      noncomm_ring
    exact heq.symm ▸ hGH.sub hHG
  let Ginv := (((g⁻¹ : upperUnitriangularGroup (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  let Hinv := (((h⁻¹ : upperUnitriangularGroup (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  let K := (((h * g)⁻¹ : upperUnitriangularGroup (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin n) R)
  have hright : VanishesBelow (r + s) ((G * H - H * G) * (K : Matrix (Fin n) (Fin n) R)) :=
    hdiff.mul_isUpperTriangular (isUpperTriangular ((h * g)⁻¹))
  have heq :
      (((⁅g, h⁆ : upperUnitriangularGroup (Fin n) R) :
          Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1 =
        (G * H - H * G) * (K : Matrix (Fin n) (Fin n) R) := by
    have hmul : H * G * (K : Matrix (Fin n) (Fin n) R) = 1 := by
      -- The product and `K` are the values of a unit and its inverse.
      change ((h * g).val : Matrix (Fin n) (Fin n) R) *
        ((h * g).val⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) = 1
      exact Units.mul_inv (h * g).val
    have hK :
        Ginv * Hinv = (K : Matrix (Fin n) (Fin n) R) := by
      simp [Ginv, Hinv, K]
    rw [commutatorElement_def]
    simp only [Subgroup.coe_mul, Units.val_mul]
    -- The group wrappers have reduced; name their four underlying matrices explicitly.
    change G * H * Ginv * Hinv - 1 = (G * H - H * G) * (K : Matrix (Fin n) (Fin n) R)
    rw [mul_assoc (G * H), hK]
    calc
      G * H * (K : Matrix (Fin n) (Fin n) R) - 1 =
          G * H * (K : Matrix (Fin n) (Fin n) R) -
            H * G * (K : Matrix (Fin n) (Fin n) R) := by rw [hmul]
      _ = (G * H - H * G) * (K : Matrix (Fin n) (Fin n) R) := by rw [sub_mul]
  -- Reduce subgroup membership to the matrix filtration used to define it.
  change VanishesBelow (r + s)
    (((((⁅g, h⁆ : upperUnitriangularGroup (Fin n) R) :
      Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) - 1)
  exact heq.symm ▸ hright

/-- Every term of the superdiagonal filtration is a normal subgroup of `Uₙ(R)`. -/
instance superdiagonalSubgroup_normal (r : ℕ) :
    (superdiagonalSubgroup (R := R) (n := n) r).Normal :=
  Subgroup.commutator_top_left_le_iff.mp <| by
    rw [← superdiagonalSubgroup_one (R := R) (n := n)]
    exact (commutator_superdiagonalSubgroup_le 1 r).trans
      (superdiagonalSubgroup_antitone (Nat.le_add_left r 1))

/-- Conjugation by any `g ∈ Uₙ(R)` does not change the entries of `Q ∈ U^r` up to the `r`-th
superdiagonal: `(g Q g⁻¹)_{ij} = Q_{ij}` whenever `j ≤ i + r`. -/
theorem conj_apply_of_le_add (g : upperUnitriangularGroup (Fin n) R) {r : ℕ}
    {Q : upperUnitriangularGroup (Fin n) R} (hQ : Q ∈ superdiagonalSubgroup r) {i j : Fin n}
    (hij : (j : ℕ) ≤ i + r) :
    ((g * Q * g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) i j =
      (Q : GL (Fin n) R) i j := by
  let G : Matrix (Fin n) (Fin n) R := (g : GL (Fin n) R)
  let Y : Matrix (Fin n) (Fin n) R := (Q : GL (Fin n) R)
  let Z : Matrix (Fin n) (Fin n) R :=
    ((g * Q * g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R)
  have hZ : VanishesBelow r (Z - 1) := (superdiagonalSubgroup_normal r).conj_mem Q hQ g
  have hZG : Z * G = G * Y := by
    simp only [Z, G, Y]
    rw [← coe_mul, ← coe_mul, inv_mul_cancel_right]
  -- From `Z G = G Y`, the difference `Z - Y` is `(G - 1) (Y - 1) - (Z - 1) (G - 1)`, which
  -- vanishes below the `(r + 1)`-th superdiagonal.
  have heq : Z - Y = (G - 1) * (Y - 1) - (Z - 1) * (G - 1) + (Z * G - G * Y) := by
    noncomm_ring
  rw [hZG, sub_self, add_zero] at heq
  have hdiff : VanishesBelow (1 + r) (Z - Y) :=
    heq ▸ ((vanishesBelow_one_sub_one g).mul hQ).sub (by
      simpa only [Nat.add_comm] using hZ.mul (vanishesBelow_one_sub_one g))
  exact sub_eq_zero.1 (hdiff.apply_eq_zero (by omega))

/-- The `r`-th lower central subgroup has zero entries on the first `r` superdiagonals.
Mathlib numbers the lower central series starting with the whole group at `r = 0`. -/
theorem lowerCentralSeries_le_superdiagonalSubgroup (r : ℕ) :
    (⊤ : Subgroup (upperUnitriangularGroup (Fin n) R)).lowerCentralSeries r ≤
      superdiagonalSubgroup (R := R) (n := n) (r + 1) := by
  induction r with
  | zero =>
      simpa only [Subgroup.lowerCentralSeries_zero, zero_add, superdiagonalSubgroup_one] using
        (le_refl (⊤ : Subgroup (upperUnitriangularGroup (Fin n) R)))
  | succ r ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      refine (Subgroup.commutator_mono ih le_top).trans ?_
      simpa only [superdiagonalSubgroup_one, Nat.succ_eq_add_one, add_assoc] using
        commutator_superdiagonalSubgroup_le (R := R) (n := n) (r + 1) 1

private theorem lowerCentralSeries_pred_eq_bot :
    (⊤ : Subgroup (upperUnitriangularGroup (Fin n) R)).lowerCentralSeries (n - 1) = ⊥ := by
  apply le_antisymm _ bot_le
  refine (lowerCentralSeries_le_superdiagonalSubgroup (R := R) (n - 1)).trans ?_
  rw [superdiagonalSubgroup_eq_bot_of_le (R := R) (n := n) (by omega)]

private instance finIsNilpotent : Group.IsNilpotent (upperUnitriangularGroup (Fin n) R) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n - 1, lowerCentralSeries_pred_eq_bot⟩

/-- Upper-unitriangular matrices over every finite linearly ordered index type form a nilpotent
group over every ring. -/
instance instIsNilpotent {m : Type*} [Fintype m] [LinearOrder m] :
    Group.IsNilpotent (upperUnitriangularGroup m R) := by
  let e : Fin (Fintype.card m) ≃o m := Fintype.orderIsoFinOfCardEq m rfl
  let _ : Group.IsNilpotent (upperUnitriangularGroup (Fin (Fintype.card m)) R) :=
    finIsNilpotent
  exact Group.nilpotent_of_mulEquiv (e.reindexUpperUnitriangularGroup R)

/-- The nilpotency class of an upper-unitriangular matrix group is at most the size of its
index type minus one. The bound is zero for an empty or singleton index type. -/
theorem nilpotencyClass_le {m : Type*} [Fintype m] [LinearOrder m] :
    Group.nilpotencyClass (upperUnitriangularGroup m R) ≤ Fintype.card m - 1 := by
  let e := (Fintype.orderIsoFinOfCardEq m rfl).reindexUpperUnitriangularGroup R
  calc
    Group.nilpotencyClass (upperUnitriangularGroup m R) ≤
        Group.nilpotencyClass (upperUnitriangularGroup (Fin (Fintype.card m)) R) :=
      Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective
    _ ≤ Fintype.card m - 1 :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
        lowerCentralSeries_pred_eq_bot

end TauCeti.UpperUnitriangularGroup

namespace TauCeti.UpperUnitriangularGroup

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- Base change along a ring homomorphism preserves every term of the superdiagonal filtration. -/
theorem superdiagonalSubgroup_le_comap_map (f : R →+* S) (r : ℕ) :
    superdiagonalSubgroup (R := R) (n := n) r ≤
      (superdiagonalSubgroup (R := S) (n := n) r).comap (map f) := by
  intro g hg
  rw [Subgroup.mem_comap, mem_superdiagonalSubgroup_iff]
  intro i j hij
  rw [map_apply, (mem_superdiagonalSubgroup_iff r g).mp hg i j hij]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end TauCeti.UpperUnitriangularGroup
