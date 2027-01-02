/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Slopes
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.TwistedReduction
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.Fundamental
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.Valuation.ZPow
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Affine Deligne–Lusztig sets of `GL_n` and points of minimal displacement

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
that are upper triangular modulo `π`. An element `w` of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n` acts on
`ℚ ^ n` by affine transformations, and has a monomial lift `m` for the uniformizer `π`
(`TauCeti.GeneralLinear.iwahoriWeylLift`).

Suppose that `w` moves a point `y` of the closed fundamental alcove `y 0 ≥ y 1 ≥ ⋯ ≥ y 0 - 1` by a
vector `ν` which is fixed by the linear part of `w`. Then `y` is a point of minimal displacement of
`w`. This file proves that all elements of the double coset `I m I` are `σ`-conjugate to `m`, and
that their Newton slopes are the numbers `-ν i`. So for `b ∈ GL_n(L)` the affine Deligne–Lusztig set
`X_w(b) = {g I | g⁻¹ b σ(g) ∈ I m I}` is nonempty exactly when `b` is `σ`-conjugate to `m`.

Every `w` can be brought to this form: it reduces, by conjugations with simple reflections that do
not increase the length, to an element `g` with such a point `y`. Then `X_g(b)` is nonempty exactly
when `b` is `σ`-conjugate to the lift of `w`.

## The proof

The condition on `w` implies that `w` is a `P`-alcove element for the parabolic subgroup `P`
defined by `ν`. So every element of `I m I` is `σ`-conjugate to `a m` for an element `a` of the
Iwahori subgroup of the centralizer of `ν`
(`TauCeti.ADLV.exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le`). The point `y`
defines the filtration of `L ^ n` whose step `t ∈ ℚ` consists of the vectors `x` such that `x i` has
valuation at least `t - y i` for all `i`. It is stable under `I`, and `x ↦ m σ(x)` carries the step
`t` to the step `t - c` on the coordinates `i` with `ν i = c`. So `-c` is the only slope of
`x ↦ a m σ(x)` on these coordinates. By the theorem of Dieudonné and Manin the slopes determine the
`σ`-conjugacy class.

## Main results

* `TauCeti.ADLV.hasNewtonSlopes_mk_of_minimalDisplacement`: the elements of `I m I` have the Newton
  slopes `-ν i`.
* `TauCeti.ADLV.mk_eq_mk_iwahoriWeylLift_of_minimalDisplacement`: the elements of `I m I` are
  `σ`-conjugate to `m`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_minimalDisplacement` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_of_minimalDisplacement`:
  `X_w(b)` is nonempty if and only if `b` is `σ`-conjugate to `m`, or if and only if `b` has the
  Newton slopes `-ν i`. There are versions for the fraction field of the Witt vectors of an
  algebraically closed field, and for the completion `Breve E` of the maximal unramified extension
  of a nonarchimedean local field `E` of any characteristic.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk_one_of_fixedPoint`: if `w` fixes a
  point of the closed fundamental alcove, then `X_w(b)` is nonempty if and only if `b` is
  `σ`-conjugate to `1`. This applies to every permutation `w`.
* `TauCeti.ADLV.exists_twistedReduces_forall_affineDeligneLusztigPoints_nonempty_iff`: every `w`
  reduces to an element `g` such that, for every `b`, `X_g(b)` is nonempty if and only if `b` is
  `σ`-conjugate to the lift of `w`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §3 and Theorem 4.8, for elements of minimal length in their conjugacy class.
  There the proof uses Lang's theorem for a finite reductive group instead of the filtration.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927, for the points of minimal displacement.
* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, for `P`-alcove elements.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom TauCeti.GeneralLinear WithZero
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

universe v

variable {n : ℕ} {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
  {y ν : Fin n → ℚ}

section Lattice

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L} {u : Lˣ}

/-- The normalized valuation of `L`. -/
local notation "v" => IsDedekindDomain.HeightOneSpectrum.valuation L
  (IsDiscreteValuationRing.maximalIdeal O)

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin n) O)

variable (y ν O L) in
/-- The step `t` of the filtration of `L ^ n` defined by the point `y`, in the coordinates `i` with
`ν i = q`: the vectors `x` such that `x i` has valuation at least `t - y i` for all these `i`. -/
private def step (q t : ℚ) : Set (Fin n → L) :=
  {x | ∀ i, ν i = q → v (x i) ≤ exp ⌊y i - t⌋}

private theorem exists_mem_step (q : ℚ) (x : Fin n → L) : ∃ t, x ∈ step y ν O L q t := by
  have h (i : Fin n) : ∃ t : ℚ, v (x i) ≤ exp ⌊y i - t⌋ := by
    refine ⟨y i - log (v (x i)), ?_⟩
    rw [sub_sub_cancel, Int.floor_intCast]
    exact le_exp_log
  choose t ht using h
  obtain ⟨t₀, ht₀⟩ := (Set.finite_range t).bddBelow
  exact ⟨t₀, fun i _ ↦ (ht i).trans <| exp_le_exp.2 <| Int.floor_le_floor <|
    sub_le_sub_left (ht₀ ⟨i, rfl⟩) _⟩

private theorem eq_zero_of_forall_mem_step {q : ℚ} {x : Fin n → L}
    (h : ∀ t, x ∈ step y ν O L q t) {i : Fin n} (hi : ν i = q) : x i = 0 := by
  by_contra hx
  have := h (y i - log (v (x i)) + 1) i hi
  rw [← log_le_iff_le_exp (by simpa using hx), Int.le_floor] at this
  linarith

private theorem mulVec_mem_step (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1) {a : GL (Fin n) L}
    (ha : a ∈ leviSubgroup ν L ⊓ I) {q t : ℚ} {x : Fin n → L} (hx : x ∈ step y ν O L q t) :
    a.val *ᵥ x ∈ step y ν O L q t := by
  obtain ⟨ha, a, haI, rfl⟩ := ha
  rintro i rfl
  rw [mulVec_eq_sum, Finset.sum_apply]
  refine Valuation.map_sum_le _ fun j _ ↦ ?_
  rw [Pi.smul_apply, op_smul_eq_mul, transpose_apply]
  rcases eq_or_ne (ν i) (ν j) with hij | hij
  · have hv : v (GeneralLinearGroup.map (algebraMap O L) a i j) ≤
        exp (-((if j < i then 1 else 0 : ℕ) : ℤ)) := by
      rw [GeneralLinearGroup.map_apply,
        IsDiscreteValuationRing.valuation_algebraMap_le_exp_neg_iff]
      split_ifs with h
      · simpa using mem_upperTriangularCongruenceSubgroup_iff.1 haI h
      · simp
    rw [map_mul]
    refine (mul_le_mul' hv (hx j hij.symm)).trans ?_
    rw [← exp_add, exp_le_exp, neg_add_eq_sub, ← Int.floor_sub_natCast]
    refine Int.floor_le_floor ?_
    split_ifs with h
    · linarith [hy' j i, Nat.cast_one (R := ℚ)]
    · linarith [hy (not_lt.1 h), Nat.cast_zero (R := ℚ)]
  · simp [(mem_leviSubgroup ν).1 ha i j hij]

private theorem mulVec_mem_step_iff (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
    {a : GL (Fin n) L} (ha : a ∈ leviSubgroup ν L ⊓ I) {q t : ℚ} {x : Fin n → L} :
    a.val *ᵥ x ∈ step y ν O L q t ↔ x ∈ step y ν O L q t :=
  ⟨fun h ↦ by simpa using mulVec_mem_step hy hy' (inv_mem ha) h, mulVec_mem_step hy hy' ha⟩

private theorem iwahoriWeylLift_mulVec_mem_step_iff (hv : ∀ x, v (σ x) = v x)
    (hu : v u.val = exp (-1))
    (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
    (hν : ∀ i, ν (w.right i) = ν i) {q t : ℚ} {x : Fin n → L} :
    (iwahoriWeylLift u w).val *ᵥ (σ ∘ x) ∈ step y ν O L q (t + -q) ↔ x ∈ step y ν O L q t := by
  refine w.right.forall_congr_right.symm.trans (forall_congr' fun i ↦ ?_)
  rw [hν]
  refine imp_congr_right fun hi ↦ ?_
  have hfloor : ⌊y (w.right i) - (t + -q)⌋ = (w.left (w.right i)).toAdd + ⌊y i - t⌋ := by
    rw [← Int.floor_intCast_add]
    congr 1
    linarith [hw i]
  have hval : v (((iwahoriWeylLift u w).val *ᵥ (σ ∘ x)) (w.right i)) =
      exp (w.left (w.right i)).toAdd * v (x i) := by
    simp [iwahoriWeylLift_mulVec_apply, Valuation.map_zpow_of_eq_exp_neg_one _ hu, hv]
  rw [hval, hfloor, exp_add, mul_le_mul_iff_right₀ exp_pos]

/-- An eigenvector of an iterate of `x ↦ a m σ(x)` has slope `-ν i` for every `i` at which its
coordinate is nonzero. -/
private theorem eq_mul_of_iterate_eq (hv : ∀ x, v (σ x) = v x) (hu : v u.val = exp (-1))
    (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
    (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
    (hν : ∀ i, ν (w.right i) = ν i) {a : GL (Fin n) L} (ha : a ∈ leviSubgroup ν L ⊓ I)
    {x : Fin n → L} {i : Fin n} (hx : x i ≠ 0) {r : ℕ} {c : ℤ}
    (h : ((a * iwahoriWeylLift u w).val.mulVecSemilinear σ)^[r] x = u.val ^ c • x) :
    (c : ℚ) = r * -ν i := by
  refine LinearMap.eq_mul_of_iterate_eq_zpow_smul (F := step y ν O L (ν i))
    (fun t t' ht x hx j hj ↦ ?_) (fun t x ↦ forall₂_congr fun j _ ↦ ?_) (fun t x ↦ ?_)
    (exists_mem_step _ x) ?_ h
  · exact (hx j hj).trans (exp_le_exp.2 (Int.floor_le_floor (by linarith)))
  · have hval : v ((u.val • x) j) = exp (-1) * v (x j) := by simp [hu]
    have hfloor : ⌊y j - (t + 1)⌋ = -1 + ⌊y j - t⌋ := by
      rw [← sub_sub, Int.floor_sub_one, sub_eq_neg_add]
    rw [hval, hfloor, exp_add, mul_le_mul_iff_right₀ exp_pos]
  · rw [mulVecSemilinear_apply, Units.val_mul, ← mulVec_mulVec, mulVec_mem_step_iff hy hy' ha,
      iwahoriWeylLift_mulVec_mem_step_iff hv hu hw hν]
  · contrapose! hx
    exact eq_zero_of_forall_mem_step hx rfl

end Lattice

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {b : GL (Fin n) L} {u : Lˣ} (hu : (u : L) = algebraMap O L π)
  (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
  (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
  (hν : ∀ i, ν (w.right i) = ν i)

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin n) O)

include hσ hf hφ hπ hφπ hu hy hy' hw hν

/-- The Newton slopes of `a m` for `a` in the Iwahori subgroup of the centralizer of `ν`. -/
private theorem hasNewtonSlopes_mul_iwahoriWeylLift {a : GL (Fin n) L}
    (ha : a ∈ leviSubgroup ν L ⊓ I) :
    (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (a * iwahoriWeylLift u w)).HasNewtonSlopes
      (algebraMap O L π) fun i ↦ -ν i := by
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ)
  have hvπ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  rw [TwistedConjClasses.hasNewtonSlopes_mk]
  rw [← hu] at hvπ ⊢
  set g := a * iwahoriWeylLift u w
  set Φ := g.val.mulVecSemilinear σ with hΦ
  have hgν : g ∈ leviSubgroup ν L := mul_mem ha.1 (iwahoriWeylLift_mem_leviSubgroup u hν)
  obtain ⟨s, hs⟩ := LinearMap.exists_hasNewtonSlopes hσ hf hφ hπ hφπ (Φ := Φ)
    (mulVecSemilinear_injective σ.injective (mulVec_injective_of_isUnit g.isUnit))
    (Module.finrank_fin_fun L)
  rw [← hu] at hs
  refine hs.of_forall_mem_slopeSpace hv u.ne_zero (by rw [hvπ]; decide) (Pi.basisFun L (Fin n))
    fun i ↦ ?_
  -- The projection `P` to the coordinates `j` with `ν j = ν i` commutes with `Φ`.
  let P : (Fin n → L) →ₗ[L] Fin n → L := (diagonal fun j ↦ if ν j = ν i then 1 else 0).mulVecLin
  have hP (c j) : P c j = if ν j = ν i then c j else 0 := by simp [P, mulVec_diagonal]
  have hPΦ : Semiconj P Φ Φ := fun c ↦ by
    have hσP : σ ∘ P c = P (σ ∘ c) := funext fun j ↦ by simp [hP, apply_ite σ]
    have hcomm := commute_diagonal_of_mem_leviSubgroup hgν fun q ↦ if q = ν i then (1 : L) else 0
    simp only [hΦ, mulVecSemilinear_apply, hσP]
    simp only [P, mulVecLin_apply, mulVec_mulVec, hcomm.eq]
  -- So `P` maps every slope space of `Φ` into the slope space of slope `-ν i`.
  have key : ⊤ ≤ (Φ.slopeSpace u.val (-ν i)).comap P := by
    rw [← hs.iSup_slopeSpace_eq_top, iSup_le_iff]
    refine fun q ↦ LinearMap.slopeSpace_le_iff.2 fun r c x hr _ hx ↦ ?_
    rw [Submodule.mem_comap]
    by_cases hPx : P x = 0
    · exact hPx ▸ zero_mem _
    obtain ⟨j, hj⟩ := ne_iff.1 hPx
    have hji : ν j = ν i := by
      by_contra h
      simp [hP, h] at hj
    have hPx : Φ^[r] (P x) = u.val ^ c • P x := by rw [← hPΦ.iterate_right r x, hx, map_smul]
    exact LinearMap.mem_slopeSpace_of_iterate_eq hr
      (hji ▸ eq_mul_of_iterate_eq hv hvπ hy hy' hw hν ha hj hPx) hPx
  have hi : P (Pi.single i 1) = Pi.single i 1 := funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  simpa [hi] using key (x := Pi.single i 1) trivial

omit hσ hf hφ hπ hφπ hu hν in
/-- An element with a displacement `ν` is a `P`-alcove element for the parabolic subgroup of `ν`. -/
private theorem ite_le_of_lt {i j : Fin n} (hij : ν i < ν j) :
    (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd := by
  have h₁ : y j - y i ≤ if j < i then 1 else 0 := by
    split_ifs with h
    · exact hy' j i
    · exact sub_nonpos.2 (hy (not_lt.1 h))
  have h₂ : (if w.right j < w.right i then 1 else 0) - 1 ≤ y (w.right j) - y (w.right i) := by
    split_ifs with h
    · simpa using hy h.le
    · linarith [hy' (w.right i) (w.right j)]
  have h₃ : (((if w.right j < w.right i then 1 else 0) - 1 : ℤ) : ℚ) <
      ((if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd : ℤ) := by
    push_cast
    linarith [hw i, hw j]
  exact Int.sub_one_lt_iff.1 (mod_cast h₃)

/-- **The Newton slopes of an Iwahori double coset.** Let `y` be a point of the closed fundamental
alcove which `w` moves by a vector `ν` fixed by the linear part of `w`. Then every element of
`I m I` has the Newton slopes `-ν i`. -/
theorem hasNewtonSlopes_mk_of_minimalDisplacement {x : GL (Fin n) L}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w) I I) :
    (TwistedConjClasses.mk (GeneralLinearGroup.map σ) x).HasNewtonSlopes
      (algebraMap O L π) fun i ↦ -ν i := by
  obtain ⟨g, -, a, ha, h⟩ := exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le hσ hf
    hφ hπ hφπ hu (fun i j ↦ by rw [hν, hν]) (fun _ _ ↦ ite_le_of_lt hy hy' hw) hx
  rw [← TwistedConjClasses.mk_inv_mul_mul g x, ← twistedConjugate_apply, h]
  exact hasNewtonSlopes_mul_iwahoriWeylLift hσ hf hφ hπ hφπ hu hy hy' hw hν ha

/-- Let `w` move a point `y` of the closed fundamental alcove by a vector `ν` fixed by the linear
part of `w`. The matrix `b` is `σ`-conjugate to the lift `m` of `w` if and only if it has the Newton
slopes `-ν i`. -/
theorem mk_eq_mk_iwahoriWeylLift_iff_of_minimalDisplacement :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) b = .mk _ (iwahoriWeylLift u w) ↔
      (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (algebraMap O L π)
        fun i ↦ -ν i := by
  have h := hasNewtonSlopes_mk_of_minimalDisplacement hσ hf hφ hπ hφπ hu hy hy' hw hν
    (DoubleCoset.mem_doubleCoset_self _ _ _)
  exact ⟨fun hb ↦ hb ▸ h, fun hb ↦ hb.eq_of_hasNewtonSlopes (by rw [hσ, hφπ])
    (fun _ ↦ IsLocalRing.exists_minimalPeriod_eq_of_injective (IsFractionRing.injective O L)
      hσ hf hφ) h⟩

/-- **The Iwahori double coset of `w` lies in a single `σ`-conjugacy class** of `GL_n(L)`, if `w`
moves a point `y` of the closed fundamental alcove by a vector `ν` fixed by the linear part of `w`:
every element of `I m I` is `σ`-conjugate to `m`. -/
theorem mk_eq_mk_iwahoriWeylLift_of_minimalDisplacement {x : GL (Fin n) L}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w) I I) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) x = .mk _ (iwahoriWeylLift u w) :=
  (mk_eq_mk_iwahoriWeylLift_iff_of_minimalDisplacement hσ hf hφ hπ hφπ hu hy hy' hw hν).2 <|
    hasNewtonSlopes_mk_of_minimalDisplacement hσ hf hφ hπ hφπ hu hy hy' hw hν hx

/-- **Nonemptiness.** Let `w` move a point `y` of the closed fundamental alcove by a vector `ν`
fixed by the linear part of `w`. The affine Deligne–Lusztig set of `b` and `w` at Iwahori level is
nonempty if and only if `b` is `σ`-conjugate to the lift `m` of `w`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_minimalDisplacement :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map σ) b = .mk _ (iwahoriWeylLift u w) :=
  affineDeligneLusztigPoints_nonempty_iff_of_forall_mk_eq fun _ ↦
    mk_eq_mk_iwahoriWeylLift_of_minimalDisplacement hσ hf hφ hπ hφπ hu hy hy' hw hν

/-- **Nonemptiness in terms of Newton slopes.** Let `w` move a point `y` of the closed fundamental
alcove by a vector `ν` fixed by the linear part of `w`. The affine Deligne–Lusztig set of `b` and
`w` at Iwahori level is nonempty if and only if `b` has the Newton slopes `-ν i`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_of_minimalDisplacement :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (algebraMap O L π)
        fun i ↦ -ν i :=
  (affineDeligneLusztigPoints_nonempty_iff_of_minimalDisplacement hσ hf hφ hπ hφπ hu hy hy' hw
    hν).trans (mk_eq_mk_iwahoriWeylLift_iff_of_minimalDisplacement hσ hf hφ hπ hφπ hu hy hy' hw hν)

omit hw hν in
/-- **Elements of finite parahoric Weyl groups.** If `w` fixes a point `y` of the closed fundamental
alcove, then the affine Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only
if `b` is `σ`-conjugate to `1`. For `y = 0` this applies to the permutations `w`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk_one_of_fixedPoint
    (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map σ) b = .mk _ 1 := by
  rw [affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_of_minimalDisplacement (ν := 0) hσ
    hf hφ hπ hφπ hu hy hy' (by simpa using hw) (by simp),
    ← mk_eq_mk_iwahoriWeylLift_iff_of_minimalDisplacement (w := 1) (y := 0) hσ hf hφ hπ hφπ hu
      antitone_const (by simp) (by simp) (by simp), map_one]

omit hy hy' hw hν in
/-- **Reduction to minimal displacement.** Every element `w` of the Iwahori–Weyl group reduces, by
conjugations with simple reflections that do not increase the length, to an element `g` such that
for every `b` the affine Deligne–Lusztig set of `b` and `g` at Iwahori level is nonempty if and only
if `b` is `σ`-conjugate to the lift of `w`. The element `g` does not depend on `b`. -/
theorem exists_twistedReduces_forall_affineDeligneLusztigPoints_nonempty_iff
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)),
      (MonoidHom.id _).TwistedReduces (diagonalRootBase n).iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
          ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
        (diagonalExtendedAffineWeylGroupMulEquiv _ g) ∧
      ∀ b : GL (Fin (n + 1)) L, (affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
          ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L))) b
          (iwahoriWeylLift u g)).Nonempty ↔
        TwistedConjClasses.mk (GeneralLinearGroup.map σ) b = .mk _ (iwahoriWeylLift u w) := by
  obtain ⟨g, hwg, y, ν, hy, hy', hg, hν⟩ := exists_twistedReduces_minimalDisplacement w
  refine ⟨g, hwg, fun b ↦ ?_⟩
  rw [affineDeligneLusztigPoints_nonempty_iff_of_minimalDisplacement hσ hf hφ hπ hφπ hu hy hy' hg
    hν]
  -- `g` is conjugate to `w`, and `σ` fixes the lifts, so the lifts are `σ`-conjugate.
  obtain ⟨x, -, hx⟩ := hwg.exists_mem_closure
  obtain ⟨x, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv _).surjective x
  rw [MonoidHom.id_apply, ← map_inv, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq] at hx
  have hσu : Units.map (σ : L →* L) u = u := Units.ext (by simp [hu, hσ, hφπ])
  have hgw : TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u g) =
      .mk _ (iwahoriWeylLift u w) := TwistedConjClasses.mk_eq_mk_iff.2
    ⟨iwahoriWeylLift u x, by rw [map_iwahoriWeylLift, hσu, ← map_inv, ← map_mul, ← map_mul, hx]⟩
  rw [hgw]

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {b : GL (Fin n) K(p, k)} {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p)
  (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
  (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
  (hν : ∀ i, ν (w.right i) = ν i)

/-- The Iwahori subgroup of `GL_n(K(p, k))`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))
    (iwahori (Fin n) (_root_.WittVector p k))

include hu hy hy' hw hν

/-- **Nonemptiness over the Witt vectors** of an algebraically closed field of characteristic `p`.
Let `w` move a point `y` of the closed fundamental alcove by a vector `ν` fixed by the linear part
of `w`. The affine Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only if
`b` is conjugate to the lift `m` of `w` for the uniformizer `p`, twisted by the Frobenius of
`K(p, k)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_wittVector_of_minimalDisplacement :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k)) I b
      (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b = .mk _ (iwahoriWeylLift u w) :=
  affineDeligneLusztigPoints_nonempty_iff_of_minimalDisplacement (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hy hy' hw hν

/-- **Nonemptiness over the Witt vectors in terms of Newton slopes.** Let `w` move a point `y` of
the closed fundamental alcove by a vector `ν` fixed by the linear part of `w`. The affine
Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only if `b` has the Newton
slopes `-ν i` with respect to `p`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_wittVector_of_minimalDisplacement :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k)) I b
      (iwahoriWeylLift u w)).Nonempty ↔
      (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b).HasNewtonSlopes (p : K(p, k))
        fun i ↦ -ν i := by
  rw [← map_natCast (algebraMap (_root_.WittVector p k) K(p, k))]
  exact affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_of_minimalDisplacement
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hy hy' hw hν

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π)
  {b : GL (Fin n) (Breve E)} {u : (Breve E)ˣ} (hu : (u : Breve E) = algebraMap E (Breve E) π)
  (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
  (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
  (hν : ∀ i, ν (w.right i) = ν i)

/-- The arithmetic Frobenius of `Breve E`, acting entrywise on `GL_n(Breve E)`. -/
local notation "Φ" => GeneralLinearGroup.map (n := Fin n) (frobenius E : Breve E →+* Breve E)
/-- The Iwahori subgroup of `GL_n(Breve E)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))
    (iwahori (Fin n) 𝒪[Breve E])

include hπ hu hy hy' hw hν

/-- **Nonemptiness over `Breve E`** for the arithmetic Frobenius `σ` of a nonarchimedean local field
`E`. Let `w` move a point `y` of the closed fundamental alcove by a vector `ν` fixed by the linear
part of `w`. The affine Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only
if `b` is `σ`-conjugate to the lift `m` of `w` for a uniformizer of `E`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_breve_of_minimalDisplacement :
    (affineDeligneLusztigPoints Φ I b (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk Φ b = .mk _ (iwahoriWeylLift u w) := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at hu
  exact affineDeligneLusztigPoints_nonempty_iff_of_minimalDisplacement (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hπ.algebraMap_integer_breve (by simp)
    hu hy hy' hw hν

/-- **Nonemptiness over `Breve E` in terms of Newton slopes.** Let `w` move a point `y` of the
closed fundamental alcove by a vector `ν` fixed by the linear part of `w`. The affine
Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only if `b` has the Newton
slopes `-ν i` with respect to a uniformizer of `E`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_breve_of_minimalDisplacement :
    (affineDeligneLusztigPoints Φ I b (iwahoriWeylLift u w)).Nonempty ↔
      (TwistedConjClasses.mk Φ b).HasNewtonSlopes (algebraMap E (Breve E) π) fun i ↦ -ν i := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at hu ⊢
  exact affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_of_minimalDisplacement
    (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hπ.algebraMap_integer_breve (by simp)
    hu hy hy' hw hν

end LocalField

end TauCeti.ADLV
