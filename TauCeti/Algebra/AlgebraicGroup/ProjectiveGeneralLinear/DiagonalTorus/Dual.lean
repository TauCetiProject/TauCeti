/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Base
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
public import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# The root data of `SL_n` and `PGL_n` are dual

The diagonal torus of `SL_{r+1}` has character lattice `ℤ^{r+1} / ℤ (1, …, 1)`, and that of
`PGL_{r+1}` has cocharacter lattice `ℤ^{r+1} / ℤ (1, …, 1)`. The identity of `ℤ^{r+1}` therefore
identifies the characters of the first torus with the cocharacters of the second. It takes the
roots `e_i - e_j` of `SL_{r+1}` to the coroots of `PGL_{r+1}`, and its transpose takes the roots of
`PGL_{r+1}` to the coroots of `SL_{r+1}`. So the based root datum of each group is the dual of that
of the other. In particular the character lattice of `PGL_{r+1}` is the root lattice, and that of
`SL_{r+1}` is the weight lattice.

In the library the two tori have coordinates. The torus of `SL_{r+1}` has the coordinates of the
simple coroots `e_i - e_{i+1}`, that is, its characters are given by their pairings with these
coroots, and the torus of `PGL_{r+1}` has the coordinates `diag(s₀, …, s_{r-1}, 1)`. In these
coordinates the identification is `x ↦ (∑_{j ≥ i} x_j)_i`, with inverse `y ↦ (y_i - y_{i+1})_i`,
where `y_r = 0`, and its transpose is `x ↦ (∑_{j ≤ i} x_j)_i`.

## Main definitions

* `TauCeti.SpecialLinear.diagonalRootDatumEquivPGLFlip`: the equivalence from
  the root datum of `SL_{r+1}` to the dual of that of `PGL_{r+1}`.
* `TauCeti.ProjectiveGeneralLinear.diagonalRootDatumEquivSLFlip`: the equivalence from
  the root datum of `PGL_{r+1}` to the dual of that of `SL_{r+1}`.

## Main results

* `TauCeti.SpecialLinear.diagonalRootBase_map_diagonalRootDatumEquivPGLFlip`
  and `TauCeti.ProjectiveGeneralLinear.diagonalRootBase_map_diagonalRootDatumEquivSLFlip`:
  the equivalences match the simple roots with the simple coroots.

## References

* A. Borel, *Automorphic L-functions*, §2.
* J. S. Milne, *Algebraic Groups* (2017), §21 and Example 21.2.
-/

public section

namespace TauCeti.SpecialLinear

open SplitTorus

universe u

noncomputable section

variable {r : ℕ}

/-- A tail sum is the total sum minus a prefix sum. -/
private lemma sum_filter_le_down (x : ULift.{u} (Fin r) → ℤ) (a : ℕ) :
    ∑ j with a ≤ j.down.val, x j = ∑ j, x ⟨j⟩ - prefixSum a fun j ↦ x ⟨j⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.val < a) fun j ↦ x ⟨j⟩,
    prefixSum_def, add_sub_cancel_left, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.ulift.symm.sum_comp]
  simp

/-- Reading a character of the diagonal torus of `SL_{r+1}` in the coordinates of a cocharacter of
that of `PGL_{r+1}`. -/
private def tailSumEquiv (r : ℕ) : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) → ℤ) where
  toFun x i := ∑ j with i.down.val ≤ j.down.val, x j
  invFun y := Finsupp.equivFunOnFinite.symm fun i ↦
    (fun n ↦ if h : n < r then y ⟨⟨n, h⟩⟩ else 0) i.down -
      (fun n ↦ if h : n < r then y ⟨⟨n, h⟩⟩ else 0) (i.down + 1)
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.mul_sum]
  left_inv x := by
    ext i
    have h := prefixSum_succ i.down.isLt fun j ↦ x ⟨j⟩
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, sum_filter_le_down]
    by_cases hi : i.down.val + 1 < r
    · simp [hi, h]
    · rw [prefixSum_of_le (not_lt.mp hi)] at h
      simp [hi, h]
  right_inv y := by
    ext i
    let f : ℕ → ℤ := fun n ↦ if h : n < r then y ⟨⟨n, h⟩⟩ else 0
    have hf {k : ℕ} (hk : k ≤ r) :
        prefixSum k (fun j : Fin r ↦ f j - f (j + 1)) = f 0 - f k := by
      rw [prefixSum_eq_sum_range k fun n ↦ f n - f (n + 1), min_eq_left hk,
        Finset.sum_range_sub']
    have h : ∑ j : Fin r, (f j - f (j + 1)) - prefixSum i.down (fun j : Fin r ↦ f j - f (j + 1)) =
        f i.down - f r := by
      rw [← prefixSum_of_le le_rfl, hf le_rfl, hf i.down.isLt.le, sub_sub_sub_cancel_left]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, sum_filter_le_down]
    simpa [f] using h

private lemma tailSumEquiv_apply (x : ULift.{u} (Fin r) →₀ ℤ) (i : ULift.{u} (Fin r)) :
    tailSumEquiv r x i = ∑ j with i.down.val ≤ j.down.val, x j := (rfl)

private lemma tailSumEquiv_symm_apply (y : ULift.{u} (Fin r) → ℤ) (i : ULift.{u} (Fin r)) :
    (tailSumEquiv r).symm y i =
      y i - if h : (i.down : ℕ) + 1 < r then y ⟨⟨i.down + 1, h⟩⟩ else 0 := by
  -- By definition the left side is a difference of two values of `y` extended by zero.
  have h : (tailSumEquiv r).symm y i = (if h : (i.down : ℕ) < r then y ⟨⟨i.down, h⟩⟩ else 0) -
      if h : (i.down : ℕ) + 1 < r then y ⟨⟨i.down + 1, h⟩⟩ else 0 := rfl
  rw [h, dite_eq_left i.down.isLt]

/-- The root `ε_a - ε_b` of `PGL_{r+1}` pairs with a cocharacter of `PGL_{r+1}` as the coroot
`e_a - e_b` of `SL_{r+1}` pairs with the corresponding character. -/
private lemma dotPairing_root_tailSumEquiv (p : CoordinateRootIndex (Fin (r + 1)))
    (x : ULift.{u} (Fin r) →₀ ℤ) :
    dotPairing ((ProjectiveGeneralLinear.diagonalRootDatum.{u} r).root p) (tailSumEquiv r x) =
      dotPairing x ((diagonalRootDatum.{u} r).coroot p) := by
  have h (a : Fin (r + 1)) : ∑ i : ULift.{u} (Fin r),
      (if a = i.down.castSucc then 1 else 0) * ∑ j with i.down.val ≤ j.down.val, x j =
        ∑ j with a.val ≤ j.down.val, x j := by
    refine Fin.lastCases ?_ (fun a ↦ ?_) a
    · simp [Finset.sum_filter, Fin.castSucc_ne_last, eq_comm, (Fin.isLt _).not_ge]
    · rw [Finset.sum_eq_single ⟨a⟩] <;> simp +contextual [ULift.ext_iff, eq_comm]
  have h' (a : Fin (r + 1)) : ∑ i : ULift.{u} (Fin r),
      x i * (if a ≤ i.down.castSucc then 1 else 0) = ∑ j with a.val ≤ j.down.val, x j := by
    simp [Finset.sum_filter, Fin.le_def]
  simp only [dotPairing_apply]
  rw [Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  simp only [ProjectiveGeneralLinear.diagonalRootDatum_root_apply,
    ProjectiveGeneralLinear.diagonalTorusWeight_apply, Equiv.symm_apply_apply, sub_mul,
    Finset.sum_sub_distrib, tailSumEquiv_apply, h, diagonalRootDatum_coroot_apply, mul_sub, h']

/-- Coordinate `i` of the cocharacter of `PGL_{r+1}` corresponding to a character `x` of
`SL_{r+1}` is the pairing of `x` with the coroot `e_i - e_r` of `SL_{r+1}`. -/
private lemma tailSumEquiv_apply_eq_dotPairing (x : ULift.{u} (Fin r) →₀ ℤ)
    (i : ULift.{u} (Fin r)) :
    tailSumEquiv r x i = dotPairing x ((diagonalRootDatum.{u} r).coroot
      ⟨(i.down.castSucc, Fin.last r), (Fin.castSucc_lt_last i.down).ne⟩) := by
  rw [← dotPairing_root_tailSumEquiv, ProjectiveGeneralLinear.diagonalRootDatum_root_castSucc_last]
  simp

private lemma tailSumEquiv_root (p : CoordinateRootIndex (Fin (r + 1))) :
    tailSumEquiv r ((diagonalRootDatum.{u} r).root p) =
      (ProjectiveGeneralLinear.diagonalRootDatum.{u} r).coroot p := by
  ext i
  rw [tailSumEquiv_apply_eq_dotPairing, ← diagonalRootDatum_toLinearMap,
    RootPairing.root_coroot_eq_pairing, diagonalRootDatum_pairing_apply,
    ProjectiveGeneralLinear.diagonalRootDatum_coroot_apply]
  ring

variable (r)

/-- **The root data of `SL_{r+1}` and `PGL_{r+1}` are dual.** The equivalence takes a character of
the diagonal torus of `SL_{r+1}` with exponents `x` to the cocharacter of the diagonal torus of
`PGL_{r+1}` with exponents `∑_{j ≥ i} x_j`; the class of the character `e_k` goes to the class of
the cocharacter `e_k`. -/
def diagonalRootDatumEquivPGLFlip :
    (diagonalRootDatum.{u} r).Equiv (ProjectiveGeneralLinear.diagonalRootDatum.{u} r).flip :=
  .ofWeightEquiv _ _ (tailSumEquiv r) (.refl _) tailSumEquiv_root fun p x ↦ by
    simpa only [Equiv.refl_apply, RootPairing.flip_coroot', RootPairing.root', RootPairing.coroot',
      LinearMap.flip_apply, ProjectiveGeneralLinear.diagonalRootDatum_toLinearMap,
      diagonalRootDatum_toLinearMap] using dotPairing_root_tailSumEquiv p x

/-- The duality of `SL_{r+1}` and `PGL_{r+1}` is the identity on root indices. -/
@[simp]
theorem indexEquiv_diagonalRootDatumEquivPGLFlip :
    (diagonalRootDatumEquivPGLFlip.{u} r).indexEquiv = .refl _ :=
  RootPairing.Equiv.indexEquiv_ofWeightEquiv _ _

private lemma weightEquiv_eq_tailSumEquiv :
    (diagonalRootDatumEquivPGLFlip.{u} r).weightEquiv = tailSumEquiv r :=
  RootPairing.Equiv.weightEquiv_ofWeightEquiv _ _

private lemma weightMap_eq_tailSumEquiv (x : ULift.{u} (Fin r) →₀ ℤ) :
    (diagonalRootDatumEquivPGLFlip.{u} r).weightMap x = tailSumEquiv r x := by
  rw [← RootPairing.Equiv.weightEquiv_apply, weightEquiv_eq_tailSumEquiv]

/-- The duality takes a character of the torus of `SL_{r+1}` to the cocharacter of the torus of
`PGL_{r+1}` whose exponents are the tail sums. -/
@[simp]
theorem diagonalRootDatumEquivPGLFlip_weightMap_apply
    (x : ULift.{u} (Fin r) →₀ ℤ) (i : ULift.{u} (Fin r)) :
    (diagonalRootDatumEquivPGLFlip.{u} r).weightMap x i = ∑ j with i ≤ j, x j := by
  simp only [weightMap_eq_tailSumEquiv, tailSumEquiv_apply, ← ULift.down_le, Fin.le_def]

/-- The duality takes a cocharacter of the torus of `PGL_{r+1}` to the character of the torus of
`SL_{r+1}` whose exponents are the consecutive differences. -/
@[simp]
theorem diagonalRootDatumEquivPGLFlip_weightEquiv_symm_apply
    (y : ULift.{u} (Fin r) → ℤ) (i : ULift.{u} (Fin r)) :
    (diagonalRootDatumEquivPGLFlip.{u} r).weightEquiv.symm y i =
      y i - if h : (i.down : ℕ) + 1 < r then y ⟨⟨i.down + 1, h⟩⟩ else 0 := by
  rw [weightEquiv_eq_tailSumEquiv, tailSumEquiv_symm_apply]

/-- The duality takes the weight `e_k` of the standard representation of `SL_{r+1}` to the
cocharacter of `PGL_{r+1}` given by the diagonal matrices with `c` at `k` and `1` elsewhere. -/
theorem diagonalRootDatumEquivPGLFlip_weightMap_diagonalTorusWeight
    (k : Fin (r + 1)) (i : ULift.{u} (Fin r)) :
    (diagonalRootDatumEquivPGLFlip.{u} r).weightMap
        (Finsupp.equivFunOnFinite.symm (diagonalTorusWeight r k)) i =
      (if k = i.down.castSucc then 1 else 0) - if k = Fin.last r then 1 else 0 := by
  rw [weightMap_eq_tailSumEquiv, tailSumEquiv_apply_eq_dotPairing,
    dotPairing_diagonalTorusWeight_coroot]

/-- The duality takes a character of the torus of `PGL_{r+1}` to the cocharacter of the torus of
`SL_{r+1}` whose exponents are the partial sums. -/
@[simp]
theorem diagonalRootDatumEquivPGLFlip_coweightMap_apply
    (x : ULift.{u} (Fin r) →₀ ℤ) (i : ULift.{u} (Fin r)) :
    (diagonalRootDatumEquivPGLFlip.{u} r).coweightMap x i = ∑ j with j ≤ i, x j := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
  | single j n =>
    have h := (diagonalRootDatumEquivPGLFlip.{u} r).toHom.coroot_coweightMap_apply _ _
      ⟨(j.down.castSucc, Fin.last r), (Fin.castSucc_lt_last j.down).ne⟩
    rw [RootPairing.flip_coroot, ProjectiveGeneralLinear.diagonalRootDatum_root_castSucc_last,
      indexEquiv_diagonalRootDatumEquivPGLFlip] at h
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, h]
    simp [Finsupp.single_apply, ← ULift.down_le]

/-- **The based root data of `SL_{r+1}` and `PGL_{r+1}` are dual**: the duality takes the simple
roots `e_i - e_{i+1}` of `SL_{r+1}` to the simple coroots of `PGL_{r+1}`. -/
@[simp]
theorem diagonalRootBase_map_diagonalRootDatumEquivPGLFlip :
    (diagonalRootBase.{u} r).map (diagonalRootDatumEquivPGLFlip.{u} r) =
      (ProjectiveGeneralLinear.diagonalRootBase.{u} r).flip := by
  classical
  rw [RootPairing.Base.ext_iff, RootPairing.Base.support_map_eq,
    indexEquiv_diagonalRootDatumEquivPGLFlip, RootPairing.Base.flip_support,
    ProjectiveGeneralLinear.diagonalRootBase_support]
  simp

end

end TauCeti.SpecialLinear

namespace TauCeti.ProjectiveGeneralLinear

open SpecialLinear

universe u

noncomputable section

variable (r : ℕ)

/-- **The root data of `PGL_{r+1}` and `SL_{r+1}` are dual**: the transpose of
`TauCeti.SpecialLinear.diagonalRootDatumEquivPGLFlip`. It takes a character of
the diagonal torus of `PGL_{r+1}` with exponents `x` to the cocharacter of the diagonal torus of
`SL_{r+1}` with exponents `∑_{j ≤ i} x_j`. -/
def diagonalRootDatumEquivSLFlip :
    (diagonalRootDatum.{u} r).Equiv (SpecialLinear.diagonalRootDatum.{u} r).flip :=
  -- Flipping a root pairing twice gives it back by definition.
  (diagonalRootDatumEquivPGLFlip r).flip

/-- The duality of `PGL_{r+1}` and `SL_{r+1}` is the transpose of that of `SL_{r+1}` and
`PGL_{r+1}`. -/
theorem diagonalRootDatumEquivSLFlip_eq_flip :
    diagonalRootDatumEquivSLFlip.{u} r = (diagonalRootDatumEquivPGLFlip.{u} r).flip :=
  (rfl)

private lemma toHom_diagonalRootDatumEquivSLFlip :
    (diagonalRootDatumEquivSLFlip.{u} r).toHom =
      (diagonalRootDatumEquivPGLFlip.{u} r).toHom.flip := by
  rw [diagonalRootDatumEquivSLFlip_eq_flip, RootPairing.Equiv.toHom_flip]

/-- The duality of `PGL_{r+1}` and `SL_{r+1}` is the identity on root indices. -/
@[simp]
theorem indexEquiv_diagonalRootDatumEquivSLFlip :
    (diagonalRootDatumEquivSLFlip.{u} r).indexEquiv = .refl _ := by
  rw [toHom_diagonalRootDatumEquivSLFlip, RootPairing.Hom.flip_indexEquiv,
    indexEquiv_diagonalRootDatumEquivPGLFlip, Equiv.refl_symm]

/-- The duality takes a character of the torus of `PGL_{r+1}` to the cocharacter of the torus of
`SL_{r+1}` whose exponents are the partial sums. -/
@[simp]
theorem diagonalRootDatumEquivSLFlip_weightMap_apply
    (x : ULift.{u} (Fin r) →₀ ℤ) (i : ULift.{u} (Fin r)) :
    (diagonalRootDatumEquivSLFlip.{u} r).weightMap x i = ∑ j with j ≤ i, x j := by
  rw [toHom_diagonalRootDatumEquivSLFlip, RootPairing.Hom.flip_weightMap,
    diagonalRootDatumEquivPGLFlip_coweightMap_apply]

/-- The duality takes a cocharacter of the torus of `SL_{r+1}` to the character of the torus of
`PGL_{r+1}` whose exponents are the consecutive differences. -/
@[simp]
theorem diagonalRootDatumEquivSLFlip_weightEquiv_symm_apply
    (y : ULift.{u} (Fin r) → ℤ) (i : ULift.{u} (Fin r)) :
    (diagonalRootDatumEquivSLFlip.{u} r).weightEquiv.symm y i =
      y i - if 0 < (i.down : ℕ) then y ⟨⟨i.down - 1, by omega⟩⟩ else 0 := by
  obtain ⟨x, rfl⟩ := (diagonalRootDatumEquivSLFlip.{u} r).weightEquiv.surjective y
  -- The exponents of the cocharacter are prefix sums of `x`, so their differences are those of `x`.
  have h (j : ULift.{u} (Fin r)) : (diagonalRootDatumEquivSLFlip.{u} r).weightEquiv x j =
      prefixSum (j.down + 1) fun l ↦ x ⟨l⟩ := by
    rw [RootPairing.Equiv.weightEquiv_apply, diagonalRootDatumEquivSLFlip_weightMap_apply,
      prefixSum_def, Finset.sum_filter, Finset.sum_filter, ← Equiv.ulift.symm.sum_comp]
    simp only [← ULift.down_le, Fin.le_def, Nat.lt_succ_iff, Equiv.ulift_symm_apply]
  rw [LinearEquiv.symm_apply_apply, h, h, prefixSum_succ i.down.isLt]
  split_ifs with hi
  · simp [Nat.sub_add_cancel hi]
  · have h0 : prefixSum i.down.val (fun l ↦ x ⟨l⟩) = 0 := by
      rw [Nat.eq_zero_of_not_pos hi, prefixSum_zero]
    rw [h0, zero_add, sub_zero]

/-- The duality takes a character of the torus of `SL_{r+1}` to the cocharacter of the torus of
`PGL_{r+1}` whose exponents are the tail sums. -/
@[simp]
theorem diagonalRootDatumEquivSLFlip_coweightMap_apply
    (x : ULift.{u} (Fin r) →₀ ℤ) (i : ULift.{u} (Fin r)) :
    (diagonalRootDatumEquivSLFlip.{u} r).coweightMap x i = ∑ j with i ≤ j, x j := by
  rw [toHom_diagonalRootDatumEquivSLFlip, RootPairing.Hom.flip_coweightMap,
    diagonalRootDatumEquivPGLFlip_weightMap_apply]

/-- **The based root data of `PGL_{r+1}` and `SL_{r+1}` are dual**: the duality takes the simple
roots of `PGL_{r+1}` to the simple coroots of `SL_{r+1}`. -/
@[simp]
theorem diagonalRootBase_map_diagonalRootDatumEquivSLFlip :
    (diagonalRootBase.{u} r).map (diagonalRootDatumEquivSLFlip.{u} r) =
      (SpecialLinear.diagonalRootBase.{u} r).flip := by
  classical
  rw [RootPairing.Base.ext_iff, RootPairing.Base.support_map_eq,
    indexEquiv_diagonalRootDatumEquivSLFlip, RootPairing.Base.flip_support,
    diagonalRootBase_support]
  simp

end

end TauCeti.ProjectiveGeneralLinear
