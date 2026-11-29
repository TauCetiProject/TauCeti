/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.B
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Basic
public import TauCeti.LinearAlgebra.RootSystem.ZeroSumTypeA
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinate model for folding even type `A₂ₙ` under diagram reversal

This file develops the explicit coordinate model for folding `typeAZeroSumRootPairing K (2 * n)`
along its diagram reversal `typeAZeroSumRevAut K (2 * n)` (including fixed-submodule antisymmetry
`mem_fixedSubmodule_typeAZeroSumRevAut_iff` and orbit-sum characterization
`mem_foldedIndices_typeAZeroSumRevAut_iff`) and identifies it with `typeBBaseChangeRootSystem K n`
on `Fin n → K` via `evenTypeAFixedBasis` and `evenTypeAFixedCoordEquiv`.

## References
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates I--II.
* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, page 1.
-/

public section

namespace TauCeti.DynkinType

open Finset Function Submodule

/-- The `i`-th left coordinate index `i < n` inside `Fin (2 * n + 1)`. -/
def evenTypeALeftIdx (n : ℕ) (i : Fin n) : Fin (2 * n + 1) := ⟨i, by have := i.isLt; omega⟩

/-- The middle coordinate index `n` inside `Fin (2 * n + 1)`, fixed by `Fin.rev`. -/
def evenTypeAMidIdx (n : ℕ) : Fin (2 * n + 1) := ⟨n, by omega⟩

/-- Coercing `evenTypeALeftIdx n i` to `ℕ` gives `i`. -/
@[simp] theorem val_evenTypeALeftIdx (n : ℕ) (i : Fin n) : (evenTypeALeftIdx n i : ℕ) = i := (rfl)

/-- Coercing `evenTypeAMidIdx n` to `ℕ` gives `n`. -/
@[simp] theorem val_evenTypeAMidIdx (n : ℕ) : (evenTypeAMidIdx n : ℕ) = n := (rfl)

/-- Reversing `evenTypeAMidIdx n` fixes it. -/
@[simp] theorem rev_evenTypeAMidIdx (n : ℕ) : (evenTypeAMidIdx n).rev = evenTypeAMidIdx n := by
  ext; rw [Fin.val_rev, val_evenTypeAMidIdx]; omega

/-- Coercing `(evenTypeALeftIdx n i).rev` to `ℕ` gives `2 * n - i`. -/
theorem val_rev_evenTypeALeftIdx (n : ℕ) (i : Fin n) :
    ((evenTypeALeftIdx n i).rev : ℕ) = 2 * n - i := by
  have := i.isLt; rw [Fin.val_rev, val_evenTypeALeftIdx]; omega

private lemma castSucc_mk_eq_evenTypeALeftIdx (n : ℕ) (k : Fin n) (hk : (k : ℕ) < 2 * n) :
    (⟨(k : ℕ), hk⟩ : Fin (2 * n)).castSucc = evenTypeALeftIdx n k :=
  Fin.ext (by simp)

private lemma succ_mk_eq_evenTypeALeftIdx (n : ℕ) (k : Fin n) (hlt : (k : ℕ) + 1 < n)
    (hk : (k : ℕ) < 2 * n) :
    (⟨(k : ℕ), hk⟩ : Fin (2 * n)).succ = evenTypeALeftIdx n ⟨(k : ℕ) + 1, hlt⟩ :=
  Fin.ext (by simp)

/-- `a : Fin (2 * n + 1)` is fixed by `Fin.rev` if and only if `a = evenTypeAMidIdx n`. -/
theorem rev_eq_self_iff_eq_evenTypeAMidIdx {n : ℕ} {a : Fin (2 * n + 1)} :
    a.rev = a ↔ a = evenTypeAMidIdx n := by
  have := a.isLt; simp only [Fin.ext_iff, Fin.val_rev, val_evenTypeAMidIdx]; omega

/-- The `i`-th basis vector `fᵢ = eᵢ - e₂ₙ₋ᵢ` of the reversal-fixed subspace. -/
def evenTypeABasisVec (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :
    singleParityCheckCode R (Fin (2 * n + 1)) :=
  typeAZeroSumVec R (evenTypeALeftIdx n i) (evenTypeALeftIdx n i).rev

/-- `evenTypeABasisVec` is fixed by `typeAZeroSumNegRevEquiv`. -/
@[simp] theorem typeAZeroSumNegRevEquiv_evenTypeABasisVec (R : Type*) [CommRing R] (n : ℕ)
    (i : Fin n) :
    typeAZeroSumNegRevEquiv R (2 * n) (evenTypeABasisVec R n i) = evenTypeABasisVec R n i := by
  rw [evenTypeABasisVec, typeAZeroSumNegRevEquiv_typeAZeroSumVec, Fin.rev_rev]

/-- Evaluating `evenTypeABasisVec R n i` at a left index `evenTypeALeftIdx n j` gives `[i = j]`. -/
@[simp] theorem evenTypeABasisVec_apply_left (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
    (evenTypeABasisVec R n i : Fin (2 * n + 1) → R) (evenTypeALeftIdx n j) =
      if i = j then 1 else 0 := by
  have := i.isLt; have := j.isLt
  simp only [evenTypeABasisVec, typeAZeroSumVec_apply, Fin.ext_iff, val_evenTypeALeftIdx,
    val_rev_evenTypeALeftIdx]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- Evaluating `evenTypeABasisVec R n i` at the middle index `n` gives `0`. -/
@[simp] theorem evenTypeABasisVec_apply_mid (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :
    (evenTypeABasisVec R n i : Fin (2 * n + 1) → R) (evenTypeAMidIdx n) = 0 := by
  have := i.isLt
  simp only [evenTypeABasisVec, typeAZeroSumVec_apply, Fin.ext_iff, val_evenTypeALeftIdx,
    val_rev_evenTypeALeftIdx, val_evenTypeAMidIdx]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- The vectors `evenTypeABasisVec R n i` are pairwise orthogonal of squared length `2`. -/
theorem evenTypeABasisVec_dotProduct_evenTypeABasisVec (R : Type*) [CommRing R] (n : ℕ)
    (i j : Fin n) :
    (evenTypeABasisVec R n i : Fin (2 * n + 1) → R) ⬝ᵥ
        (evenTypeABasisVec R n j : Fin (2 * n + 1) → R) = if i = j then 2 else 0 := by
  have := i.isLt; have := j.isLt
  simp only [evenTypeABasisVec, typeAZeroSumVec_dotProduct_typeAZeroSumVec, Fin.ext_iff,
    val_evenTypeALeftIdx, val_rev_evenTypeALeftIdx]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- Every long-root combination `±fᵢ ± fⱼ` (`i ≠ j`) has squared length `4`. -/
theorem evenTypeABasisVec_signed_add_dotProduct_self (R : Type*) [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) {x : singleParityCheckCode R (Fin (2 * n + 1))}
    (hx : x = evenTypeABasisVec R n i + evenTypeABasisVec R n j ∨
      x = evenTypeABasisVec R n i - evenTypeABasisVec R n j ∨
      x = -evenTypeABasisVec R n i + evenTypeABasisVec R n j ∨
      x = -evenTypeABasisVec R n i - evenTypeABasisVec R n j) :
    (x : Fin (2 * n + 1) → R) ⬝ᵥ (x : Fin (2 * n + 1) → R) = 4 := by
  rcases hx with rfl | rfl | rfl | rfl <;>
  · simp [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      evenTypeABasisVec_dotProduct_evenTypeABasisVec, hij, hij.symm]; norm_num

/-- Pairing `fᵢ` with a long-root combination `±fᵢ ± fⱼ` (`i ≠ j`) gives `2` or `-2`. -/
theorem evenTypeABasisVec_dotProduct_signed_add (R : Type*) [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) {x : singleParityCheckCode R (Fin (2 * n + 1))}
    (hx : x = evenTypeABasisVec R n i + evenTypeABasisVec R n j ∨
      x = evenTypeABasisVec R n i - evenTypeABasisVec R n j ∨
      x = -evenTypeABasisVec R n i + evenTypeABasisVec R n j ∨
      x = -evenTypeABasisVec R n i - evenTypeABasisVec R n j) :
    (evenTypeABasisVec R n i : Fin (2 * n + 1) → R) ⬝ᵥ (x : Fin (2 * n + 1) → R) = 2 ∨
      (evenTypeABasisVec R n i : Fin (2 * n + 1) → R) ⬝ᵥ (x : Fin (2 * n + 1) → R) = -2 := by
  rcases hx with rfl | rfl | rfl | rfl <;> [left; left; right; right] <;>
    simp [dotProduct_add, dotProduct_sub, dotProduct_neg,
      evenTypeABasisVec_dotProduct_evenTypeABasisVec, hij]

private def evenTypeAFoldAtom (R : Type*) [CommRing R] (n : ℕ) (a : Fin (2 * n + 1)) :
    singleParityCheckCode R (Fin (2 * n + 1)) := typeAZeroSumVec R a a.rev

private lemma evenTypeAFoldAtom_mid (R : Type*) [CommRing R] (n : ℕ) :
    evenTypeAFoldAtom R n (evenTypeAMidIdx n) = 0 := by
  rw [evenTypeAFoldAtom, rev_evenTypeAMidIdx, typeAZeroSumVec_self]

private lemma evenTypeAFoldAtom_left (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :
    evenTypeAFoldAtom R n (evenTypeALeftIdx n i) = evenTypeABasisVec R n i := rfl

private lemma add_rev_typeAZeroSumVec (R : Type*) [CommRing R] (n : ℕ) (a b : Fin (2 * n + 1)) :
    typeAZeroSumVec R a b + typeAZeroSumVec R b.rev a.rev =
      evenTypeAFoldAtom R n a - evenTypeAFoldAtom R n b := by
  ext; simp [evenTypeAFoldAtom]; ring

section Field

variable (K : Type*) [Field K] [CharZero K]

/-- Every `evenTypeABasisVec` lies in the fixed submodule of `typeAZeroSumRevAut K (2 * n)`. -/
theorem evenTypeABasisVec_mem_fixedSubmodule (n : ℕ) (i : Fin n) :
    evenTypeABasisVec K n i ∈
      LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap := by
  rw [LinearMap.mem_fixedSubmodule_iff, weightMap_typeAZeroSumRevAut, LinearEquiv.coe_coe,
    typeAZeroSumNegRevEquiv_evenTypeABasisVec]

/-- A sum-zero vector is fixed by `typeAZeroSumRevAut K (2 * n)` if and only if its coordinates
are antisymmetric under `Fin.rev`. -/
theorem mem_fixedSubmodule_typeAZeroSumRevAut_iff {n : ℕ}
    (x : singleParityCheckCode K (Fin (2 * n + 1))) :
    x ∈ LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap ↔
      ∀ a : Fin (2 * n + 1), (x : Fin (2 * n + 1) → K) a.rev = -(x : Fin (2 * n + 1) → K) a := by
  rw [LinearMap.mem_fixedSubmodule_iff, weightMap_typeAZeroSumRevAut, LinearEquiv.coe_coe,
    Subtype.ext_iff, funext_iff]
  exact forall_congr' fun a ↦ by rw [coe_typeAZeroSumNegRevEquiv_apply, neg_eq_iff_eq_neg]

/-- Any vector fixed by `typeAZeroSumRevAut K (2 * n)` is antisymmetric under `Fin.rev`. -/
theorem coe_apply_rev_of_mem_fixedSubmodule_typeAZeroSumRevAut {n : ℕ}
    {x : singleParityCheckCode K (Fin (2 * n + 1))}
    (hx : x ∈ LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap)
    (a : Fin (2 * n + 1)) :
    (x : Fin (2 * n + 1) → K) a.rev = -(x : Fin (2 * n + 1) → K) a :=
  (mem_fixedSubmodule_typeAZeroSumRevAut_iff K x).mp hx a

/-- Any vector fixed by `typeAZeroSumRevAut K (2 * n)` vanishes at the middle index `n`. -/
theorem coe_apply_mid_of_mem_fixedSubmodule_typeAZeroSumRevAut {n : ℕ}
    {x : singleParityCheckCode K (Fin (2 * n + 1))}
    (hx : x ∈ LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap) :
    (x : Fin (2 * n + 1) → K) (evenTypeAMidIdx n) = 0 := by
  have h := coe_apply_rev_of_mem_fixedSubmodule_typeAZeroSumRevAut K hx (evenTypeAMidIdx n)
  rw [rev_evenTypeAMidIdx] at h
  exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * _ = 0)).resolve_left two_ne_zero

private noncomputable def evenTypeAFixedLeftEquiv (n : ℕ) :
    LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap ≃ₗ[K] (Fin n → K) where
  toFun x i := ((x : singleParityCheckCode K (Fin (2 * n + 1))) : Fin (2 * n + 1) → K)
    (evenTypeALeftIdx n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨∑ i : Fin n, y i • evenTypeABasisVec K n i,
    sum_mem fun i _ ↦ Submodule.smul_mem _ _ (evenTypeABasisVec_mem_fixedSubmodule K n i)⟩
  right_inv y := by ext j; simp [evenTypeABasisVec_apply_left]
  left_inv x := by
    let y : LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap :=
      ⟨∑ i : Fin n, ((x : singleParityCheckCode K (Fin (2 * n + 1))) : _ → K)
        (evenTypeALeftIdx n i) • evenTypeABasisVec K n i,
        sum_mem fun i _ ↦ Submodule.smul_mem _ _ (evenTypeABasisVec_mem_fixedSubmodule K n i)⟩
    have hleft (j : Fin n) : ((y : singleParityCheckCode K (Fin (2 * n + 1))) : _ → K)
        (evenTypeALeftIdx n j) = ((x : singleParityCheckCode K (Fin (2 * n + 1))) : _ → K)
        (evenTypeALeftIdx n j) := by simp [y, evenTypeABasisVec_apply_left]
    refine Subtype.ext <| Subtype.ext <| funext fun a ↦ ?_
    rcases lt_trichotomy (a : ℕ) n with hlt | heq | hgt
    · exact hleft ⟨a, hlt⟩
    · rw [(Fin.ext heq : a = evenTypeAMidIdx n),
        coe_apply_mid_of_mem_fixedSubmodule_typeAZeroSumRevAut K y.property,
        coe_apply_mid_of_mem_fixedSubmodule_typeAZeroSumRevAut K x.property]
    · have ha : a = (evenTypeALeftIdx n ⟨2 * n - a, by have := a.isLt; omega⟩).rev :=
        Fin.ext (by rw [val_rev_evenTypeALeftIdx]; dsimp; have := a.isLt; omega)
      rw [ha, coe_apply_rev_of_mem_fixedSubmodule_typeAZeroSumRevAut K y.property,
        coe_apply_rev_of_mem_fixedSubmodule_typeAZeroSumRevAut K x.property, hleft _]

private lemma evenTypeAFixedLeftEquiv_apply (n : ℕ)
    (x : LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap) (i : Fin n) :
    evenTypeAFixedLeftEquiv K n x i =
      ((x : singleParityCheckCode K (Fin (2 * n + 1))) : Fin (2 * n + 1) → K)
        (evenTypeALeftIdx n i) := rfl

/-- The vectors `fᵢ = eᵢ - e₂ₙ₋ᵢ` (`i : Fin n`) form a `K`-basis of the fixed subspace. -/
noncomputable def evenTypeAFixedBasis (n : ℕ) :
    Module.Basis (Fin n) K (LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap) :=
  Module.Basis.ofEquivFun (evenTypeAFixedLeftEquiv K n)

/-- The `i`-th vector of `evenTypeAFixedBasis K n` coerces to `evenTypeABasisVec K n i`. -/
@[simp] theorem coe_evenTypeAFixedBasis_apply (n : ℕ) (i : Fin n) :
    (evenTypeAFixedBasis K n i : singleParityCheckCode K (Fin (2 * n + 1))) =
      evenTypeABasisVec K n i := by
  rw [evenTypeAFixedBasis, congrFun (Module.Basis.coe_ofEquivFun _) i]
  dsimp [evenTypeAFixedLeftEquiv]; simp [Pi.single_apply]

/-- The `i`-th coordinate of `x` in `evenTypeAFixedBasis K n` is its coordinate at `i < n`. -/
@[simp] theorem evenTypeAFixedBasis_repr_apply (n : ℕ)
    (x : LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap) (i : Fin n) :
    (evenTypeAFixedBasis K n).repr x i =
      ((x : singleParityCheckCode K (Fin (2 * n + 1))) : Fin (2 * n + 1) → K)
        (evenTypeALeftIdx n i) :=
  Module.Basis.ofEquivFun_repr_apply _ x i

private lemma orbitSum_typeAZeroSumRevAut_eq (n : ℕ) (p : TypeAIndex (2 * n)) :
    (typeAZeroSumRootPairing K (2 * n)).orbitSum (typeAZeroSumRevAut K (2 * n)) p =
      if p.val.2 = p.val.1.rev then evenTypeAFoldAtom K n p.val.1
      else evenTypeAFoldAtom K n p.val.1 - evenTypeAFoldAtom K n p.val.2 := by
  rw [RootPairing.orbitSum_def, orbitIndices_typeAZeroSumRevAut]
  by_cases hfix : p.val.2 = p.val.1.rev
  · rw [ite_eq_left hfix, (finDistinctPairsRevSwap_eq_self_iff_snd_eq_rev p).mpr hfix,
      pair_eq_singleton, sum_singleton, root_typeAZeroSumRootPairing, hfix, evenTypeAFoldAtom]
  · have hp : p ≠ finDistinctPairsRevSwap (2 * n + 1) p :=
      fun hc ↦ hfix ((finDistinctPairsRevSwap_eq_self_iff_snd_eq_rev p).mp hc.symm)
    rw [ite_eq_right hfix, sum_pair hp, root_typeAZeroSumRootPairing, root_typeAZeroSumRootPairing,
      finDistinctPairsRevSwap_apply_val, add_rev_typeAZeroSumVec]

/-- On the `k`-th simple pair (`k < n`), the orbit sum is `f_k - f_{k+1}` or `f_{n-1}`. -/
theorem orbitSum_typeAZeroSumRevAut_typeAZeroSumSimplePair (n : ℕ) (k : Fin n) :
    (typeAZeroSumRootPairing K (2 * n)).orbitSum (typeAZeroSumRevAut K (2 * n))
        (typeAZeroSumSimplePair (2 * n) ⟨k, by have := k.isLt; omega⟩) =
      if h : (k : ℕ) + 1 < n then
        evenTypeABasisVec K n k - evenTypeABasisVec K n ⟨(k : ℕ) + 1, h⟩
      else evenTypeABasisVec K n k := by
  have hk := k.isLt
  rw [orbitSum_typeAZeroSumRevAut_eq, ite_eq_right (by simp [Fin.ext_iff]; omega),
    typeAZeroSumSimplePair_val, castSucc_mk_eq_evenTypeALeftIdx, evenTypeAFoldAtom_left]
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [dite_eq_left hlt, succ_mk_eq_evenTypeALeftIdx _ _ hlt, evenTypeAFoldAtom_left]
  · rw [dite_eq_right hlt, show (⟨(k : ℕ), _⟩ : Fin (2 * n)).succ = evenTypeAMidIdx n from
      Fin.ext (by simp; omega), evenTypeAFoldAtom_mid, sub_zero]

/-- The fixed positive root pair `(i, 2 * n - i)` lifting the `i`-th short root `fᵢ`. -/
def evenTypeAFixedShortLift (n : ℕ) (i : Fin n) : TypeAIndex (2 * n) :=
  ⟨(evenTypeALeftIdx n i, (evenTypeALeftIdx n i).rev), by have := i.isLt; simp [Fin.ext_iff]; omega⟩

/-- Underlying pair of `evenTypeAFixedShortLift n i`. -/
@[simp] theorem evenTypeAFixedShortLift_val (n : ℕ) (i : Fin n) :
    (evenTypeAFixedShortLift n i).val = (evenTypeALeftIdx n i, (evenTypeALeftIdx n i).rev) := (rfl)

/-- The middle positive pair `(i, n)` whose size-`2` orbit sums to `fᵢ`. -/
def evenTypeAPairedShortLift (n : ℕ) (i : Fin n) : TypeAIndex (2 * n) :=
  ⟨(evenTypeALeftIdx n i, evenTypeAMidIdx n), by have := i.isLt; simp [Fin.ext_iff]; omega⟩

/-- Underlying pair of `evenTypeAPairedShortLift n i`. -/
@[simp] theorem evenTypeAPairedShortLift_val (n : ℕ) (i : Fin n) :
    (evenTypeAPairedShortLift n i).val = (evenTypeALeftIdx n i, evenTypeAMidIdx n) := (rfl)

/-- `evenTypeAFixedShortLift n i` is positive, has orbit size `1`, and has orbit sum `fᵢ`. -/
theorem evenTypeAFixedShortLift_spec (n : ℕ) (i : Fin n) :
    (typeAZeroSumBase K (2 * n)).IsPos (evenTypeAFixedShortLift n i) ∧
      #((typeAZeroSumRootPairing K (2 * n)).orbitIndices (typeAZeroSumRevAut K (2 * n))
        (evenTypeAFixedShortLift n i)) = 1 ∧
      (typeAZeroSumRootPairing K (2 * n)).orbitSum (typeAZeroSumRevAut K (2 * n))
        (evenTypeAFixedShortLift n i) = evenTypeABasisVec K n i :=
  ⟨by have := i.isLt; rw [isPos_typeAZeroSumBase_iff, evenTypeAFixedShortLift_val, Fin.lt_def,
      val_evenTypeALeftIdx, val_rev_evenTypeALeftIdx]; omega,
    by rw [orbitIndices_typeAZeroSumRevAut, (finDistinctPairsRevSwap_eq_self_iff_snd_eq_rev _).mpr
      rfl, pair_eq_singleton, card_singleton],
    by rw [orbitSum_typeAZeroSumRevAut_eq, evenTypeAFixedShortLift_val, ite_eq_left rfl,
      evenTypeAFoldAtom_left]⟩

/-- `evenTypeAPairedShortLift n i` is positive, has orbit size `2`, and has orbit sum `fᵢ`. -/
theorem evenTypeAPairedShortLift_spec (n : ℕ) (i : Fin n) :
    (typeAZeroSumBase K (2 * n)).IsPos (evenTypeAPairedShortLift n i) ∧
      #((typeAZeroSumRootPairing K (2 * n)).orbitIndices (typeAZeroSumRevAut K (2 * n))
        (evenTypeAPairedShortLift n i)) = 2 ∧
      (typeAZeroSumRootPairing K (2 * n)).orbitSum (typeAZeroSumRevAut K (2 * n))
        (evenTypeAPairedShortLift n i) = evenTypeABasisVec K n i := by
  have hi := i.isLt
  have hne : (evenTypeAPairedShortLift n i).val.2 ≠ (evenTypeAPairedShortLift n i).val.1.rev := by
    simp [Fin.ext_iff]; omega
  exact ⟨by rw [isPos_typeAZeroSumBase_iff, evenTypeAPairedShortLift_val, Fin.lt_def]; exact hi,
    by rw [orbitIndices_typeAZeroSumRevAut]; exact card_pair fun hc ↦
      hne ((finDistinctPairsRevSwap_eq_self_iff_snd_eq_rev _).mp hc.symm),
    by rw [orbitSum_typeAZeroSumRevAut_eq, ite_eq_right hne, evenTypeAPairedShortLift_val,
      evenTypeAFoldAtom_left, evenTypeAFoldAtom_mid, sub_zero]⟩

private def typeBFundamentalCoordMap (n : ℕ) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun y k := if h : (k : ℕ) + 1 < n then y k - y ⟨(k : ℕ) + 1, h⟩ else 2 * y k
  map_add' _ _ := funext fun _ ↦ by simp; split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by simp; split_ifs <;> ring

omit [CharZero K] in
private lemma typeBFundamentalCoordMap_apply (n : ℕ) (y : Fin n → K) (k : Fin n) :
    typeBFundamentalCoordMap K n y k =
      if h : (k : ℕ) + 1 < n then y k - y ⟨(k : ℕ) + 1, h⟩ else 2 * y k := rfl

private lemma typeBFundamentalCoordMap_injective : ∀ n, Injective (typeBFundamentalCoordMap K n)
  | 0 => fun _ _ _ ↦ Subsingleton.elim _ _
  | m + 1 => (injective_iff_map_eq_zero _).mpr fun y hy ↦ funext <| Fin.reverseInduction
      (by have h := congrFun hy (Fin.last m)
          rw [typeBFundamentalCoordMap_apply, dite_eq_right (by simp)] at h
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero)
      fun k ih ↦ by
        have h := congrFun hy k.castSucc
        rw [typeBFundamentalCoordMap_apply, dite_eq_left (by simp)] at h
        exact (sub_eq_zero.mp h).trans ih

private lemma typeBFundamentalCoordMap_bijective (n : ℕ) :
    Bijective (typeBFundamentalCoordMap K n) :=
  ⟨typeBFundamentalCoordMap_injective K n, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    rfl).mp (typeBFundamentalCoordMap_injective K n)⟩

/-- Fundamental-weight coordinate equivalence from the reversal-fixed subspace to `Fin n → K`. -/
noncomputable def evenTypeAFixedCoordEquiv (n : ℕ) :
    LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap ≃ₗ[K] (Fin n → K) :=
  (evenTypeAFixedLeftEquiv K n).trans <|
    LinearEquiv.ofBijective (typeBFundamentalCoordMap K n) (typeBFundamentalCoordMap_bijective K n)

/-- Coordinate formula for `evenTypeAFixedCoordEquiv K n`: scales the `k`-th simple coroot pairing
by `1` off the middle (`k + 1 < n`) and by `2` at the middle (`k + 1 = n`). -/
theorem evenTypeAFixedCoordEquiv_apply (n : ℕ)
    (x : LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap) (k : Fin n) :
    evenTypeAFixedCoordEquiv K n x k =
      (if (k : ℕ) + 1 = n then (2 : K) else 1) *
        (typeAZeroSumRootPairing K (2 * n)).coroot'
          (typeAZeroSumSimplePair (2 * n) ⟨k, by have := k.isLt; omega⟩) (x : _) := by
  have hk := k.isLt
  rw [evenTypeAFixedCoordEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    typeBFundamentalCoordMap_apply, coroot'_typeAZeroSumRootPairing, typeAZeroSumSimplePair_val,
    castSucc_mk_eq_evenTypeALeftIdx]
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [dite_eq_left hlt, ite_eq_right (by omega), one_mul, succ_mk_eq_evenTypeALeftIdx _ _ hlt,
      evenTypeAFixedLeftEquiv_apply, evenTypeAFixedLeftEquiv_apply]
  · have hlast : (k : ℕ) + 1 = n := by omega
    rw [dite_eq_right hlt, ite_eq_left hlast, show (⟨(k : ℕ), _⟩ : Fin (2 * n)).succ =
      evenTypeAMidIdx n from Fin.ext hlast,
      coe_apply_mid_of_mem_fixedSubmodule_typeAZeroSumRevAut K x.property, sub_zero,
      evenTypeAFixedLeftEquiv_apply]

/-- `evenTypeAFixedCoordEquiv K n` sends `fᵢ` to `TypeB.weight n i`. -/
theorem evenTypeAFixedCoordEquiv_evenTypeABasisVec (n : ℕ) (i : Fin n) :
    evenTypeAFixedCoordEquiv K n
        ⟨evenTypeABasisVec K n i, evenTypeABasisVec_mem_fixedSubmodule K n i⟩ =
      Pi.algebraMap (Fin n) ℤ K (TypeB.weight n i) := by
  ext k; have := i.isLt; have := k.isLt
  rw [evenTypeAFixedCoordEquiv_apply, piAlgebraMap_apply, TypeB.weight_apply,
    coroot'_typeAZeroSumRootPairing, typeAZeroSumSimplePair_val, algebraMap_int_eq, eq_intCast]
  push_cast
  simp only [evenTypeABasisVec, typeAZeroSumVec_apply, Fin.ext_iff,
    val_evenTypeALeftIdx, val_rev_evenTypeALeftIdx, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (ring; done) | (exfalso; omega)

private def evenTypeASignedIdx (n : ℕ) (u : Fin (2 * n)) : Fin (2 * n + 1) :=
  if h : (u : ℕ) < n then evenTypeALeftIdx n ⟨u, h⟩
  else (evenTypeALeftIdx n ⟨(u : ℕ) - n, by have := u.isLt; omega⟩).rev

private lemma evenTypeASignedIdx_ne_mid (n : ℕ) (u : Fin (2 * n)) :
    evenTypeASignedIdx n u ≠ evenTypeAMidIdx n := by
  have := u.isLt; simp only [evenTypeASignedIdx, ne_eq, Fin.ext_iff, val_evenTypeAMidIdx]
  split_ifs <;> simp only [val_evenTypeALeftIdx, val_rev_evenTypeALeftIdx] <;> omega

private lemma rev_evenTypeASignedIdx (n : ℕ) (u : Fin (2 * n)) :
    (evenTypeASignedIdx n u).rev = evenTypeASignedIdx n (TypeB.opp u) := by
  have := u.isLt; ext; simp only [evenTypeASignedIdx, TypeB.coe_opp, Fin.val_rev]
  split_ifs <;> simp only [val_evenTypeALeftIdx, val_rev_evenTypeALeftIdx] <;> omega

private lemma evenTypeASignedIdx_injective (n : ℕ) : Injective (evenTypeASignedIdx n) := by
  intro u v huv; have := u.isLt; have := v.isLt; have hval := congrArg Fin.val huv
  simp only [evenTypeASignedIdx] at hval
  split_ifs at hval <;> simp only [val_evenTypeALeftIdx, val_rev_evenTypeALeftIdx] at hval <;>
    exact Fin.ext (by omega)

private lemma exists_evenTypeASignedIdx {n : ℕ} {a : Fin (2 * n + 1)}
    (ha : a ≠ evenTypeAMidIdx n) : ∃ u : Fin (2 * n), evenTypeASignedIdx n u = a := by
  have := a.isLt; have hane : (a : ℕ) ≠ n := fun hc ↦ ha (Fin.ext hc)
  by_cases hlt : (a : ℕ) < n
  · exact ⟨⟨a, by omega⟩, by simp [evenTypeASignedIdx, hlt, evenTypeALeftIdx]⟩
  · refine ⟨⟨n + (2 * n - a), by omega⟩, Fin.ext ?_⟩
    have hnot : ¬ (n + (2 * n - (a : ℕ)) < n) := by omega
    simp [evenTypeASignedIdx, hnot]; omega

private def evenTypeAFoldAtomFixed (n : ℕ) (a : Fin (2 * n + 1)) :
    LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap :=
  ⟨evenTypeAFoldAtom K n a, by
    rw [LinearMap.mem_fixedSubmodule_iff, weightMap_typeAZeroSumRevAut, LinearEquiv.coe_coe,
      evenTypeAFoldAtom, typeAZeroSumNegRevEquiv_typeAZeroSumVec, Fin.rev_rev]⟩

@[simp] private lemma coe_evenTypeAFoldAtomFixed (n : ℕ) (a : Fin (2 * n + 1)) :
    (evenTypeAFoldAtomFixed K n a : singleParityCheckCode K (Fin (2 * n + 1))) =
      evenTypeAFoldAtom K n a := rfl

private lemma evenTypeAFoldAtomFixed_left (n : ℕ) (i : Fin n) :
    evenTypeAFoldAtomFixed K n (evenTypeALeftIdx n i) =
      ⟨evenTypeABasisVec K n i, evenTypeABasisVec_mem_fixedSubmodule K n i⟩ :=
  Subtype.ext (evenTypeAFoldAtom_left K n i)

private lemma evenTypeAFoldAtomFixed_rev (n : ℕ) (a : Fin (2 * n + 1)) :
    evenTypeAFoldAtomFixed K n a.rev = -evenTypeAFoldAtomFixed K n a :=
  Subtype.ext (by simp [evenTypeAFoldAtom])

private lemma evenTypeAFixedCoordEquiv_foldAtom_mid (n : ℕ) :
    evenTypeAFixedCoordEquiv K n (evenTypeAFoldAtomFixed K n (evenTypeAMidIdx n)) = 0 := by
  rw [← map_zero (evenTypeAFixedCoordEquiv K n)]
  exact congrArg _ (Subtype.ext (by simp [evenTypeAFoldAtom_mid]))

private lemma evenTypeAFixedCoordEquiv_signedIdx (n : ℕ) (u : Fin (2 * n)) :
    evenTypeAFixedCoordEquiv K n (evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n u)) =
      Pi.algebraMap (Fin n) ℤ K (TypeB.signedWeight u) := by
  have := u.isLt; by_cases hlt : (u : ℕ) < n
  · rw [TypeB.signedWeight_def, TypeB.sgn_def, TypeB.axis_def, ite_eq_left hlt, ite_eq_left hlt,
      one_smul, ← evenTypeAFixedCoordEquiv_evenTypeABasisVec K n ⟨u, hlt⟩, evenTypeASignedIdx,
      dite_eq_left hlt, evenTypeAFoldAtomFixed_left]
  · rw [TypeB.signedWeight_def, TypeB.sgn_def, TypeB.axis_def, ite_eq_right hlt, ite_eq_right hlt,
      neg_one_smul, map_neg, ← evenTypeAFixedCoordEquiv_evenTypeABasisVec K n ⟨(u : ℕ) - n,
      by omega⟩, evenTypeASignedIdx, dite_eq_right hlt, evenTypeAFoldAtomFixed_rev,
      map_neg (evenTypeAFixedCoordEquiv K n), evenTypeAFoldAtomFixed_left]

private lemma eq_evenTypeAFoldAtomFixed_of_coordEquiv_eq_rootOfPair {n : ℕ}
    {x : LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap} {u v : Fin (2 * n)}
    (h : evenTypeAFixedCoordEquiv K n x = Pi.algebraMap (Fin n) ℤ K (TypeB.rootOfPair u v)) :
    (u = v → x = evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n u)) ∧
      (u ≠ v → x = evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n u) +
        evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n v)) :=
  ⟨fun heq ↦ (evenTypeAFixedCoordEquiv K n).injective <| by
      rw [h, heq, TypeB.rootOfPair_self, evenTypeAFixedCoordEquiv_signedIdx],
    fun hne ↦ (evenTypeAFixedCoordEquiv K n).injective <| by
      rw [h, TypeB.rootOfPair_of_ne hne, map_add, map_add (evenTypeAFixedCoordEquiv K n),
        evenTypeAFixedCoordEquiv_signedIdx, evenTypeAFixedCoordEquiv_signedIdx]⟩

private lemma mem_foldedIndices_of_mem_range_typeB {n : ℕ}
    {x : LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap}
    (hx : evenTypeAFixedCoordEquiv K n x ∈ Set.range (typeBBaseChangeRootSystem K n).root) :
    (x : singleParityCheckCode K (Fin (2 * n + 1))) ∈
      (typeAZeroSumRootPairing K (2 * n)).foldedIndices (typeAZeroSumRevAut K (2 * n)) := by
  rw [RootPairing.mem_foldedIndices]
  obtain ⟨idx, hidx⟩ := hx; rw [root_typeBBaseChangeRootSystem] at hidx
  obtain ⟨u, v, huv, hr⟩ := mem_range_root_typeBSimplyConnectedRootDatum_iff.mp ⟨idx, rfl⟩
  have hcase :=
    eq_evenTypeAFoldAtomFixed_of_coordEquiv_eq_rootOfPair K (hidx.symm.trans (congrArg _ hr))
  rcases eq_or_ne u v with rfl | hne
  · exact ⟨⟨(evenTypeASignedIdx n u, (evenTypeASignedIdx n u).rev), fun hc ↦
      evenTypeASignedIdx_ne_mid n u (rev_eq_self_iff_eq_evenTypeAMidIdx.mp hc.symm)⟩,
      by rw [hcase.1 rfl, orbitSum_typeAZeroSumRevAut_eq, ite_eq_left rfl,
        coe_evenTypeAFoldAtomFixed]⟩
  · let a := evenTypeASignedIdx n u; let b := (evenTypeASignedIdx n v).rev
    have hab : a ≠ b := fun hc ↦ huv.ne_opp (evenTypeASignedIdx_injective n (by
      simpa [a, b, rev_evenTypeASignedIdx] using hc))
    refine ⟨⟨(a, b), hab⟩, ?_⟩
    have hnotfix : b ≠ a.rev :=
      fun hc ↦ hne (evenTypeASignedIdx_injective n (Fin.rev_inj.mp hc).symm)
    rw [hcase.2 hne, show evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n v) =
      -evenTypeAFoldAtomFixed K n b by rw [← evenTypeAFoldAtomFixed_rev, Fin.rev_rev],
      Submodule.coe_add, Submodule.coe_neg, orbitSum_typeAZeroSumRevAut_eq,
      ite_eq_right hnotfix, sub_eq_add_neg, coe_evenTypeAFoldAtomFixed, coe_evenTypeAFoldAtomFixed]

private lemma evenTypeAFoldAtom_mem_range_typeB (n : ℕ) {a : Fin (2 * n + 1)}
    (ha : a ≠ evenTypeAMidIdx n) :
    evenTypeAFixedCoordEquiv K n (evenTypeAFoldAtomFixed K n a) ∈
      Set.range (typeBBaseChangeRootSystem K n).root := by
  obtain ⟨u, rfl⟩ := exists_evenTypeASignedIdx ha
  rw [evenTypeAFixedCoordEquiv_signedIdx, ← TypeB.rootOfPair_self,
    piAlgebraMap_mem_range_root_typeBBaseChangeRootSystem_iff,
    mem_range_root_typeBSimplyConnectedRootDatum_iff]
  exact ⟨u, u, (TypeB.isPair_iff u u).mpr (Or.inl rfl), rfl⟩

private lemma evenTypeAFoldAtom_sub_mem_range_typeB (n : ℕ) {a b : Fin (2 * n + 1)}
    (hab : a ≠ b) (hnotfix : b ≠ a.rev) :
    evenTypeAFixedCoordEquiv K n (evenTypeAFoldAtomFixed K n a - evenTypeAFoldAtomFixed K n b) ∈
      Set.range (typeBBaseChangeRootSystem K n).root := by
  rw [map_sub (evenTypeAFixedCoordEquiv K n)]
  by_cases ha : a = evenTypeAMidIdx n
  · rw [ha, evenTypeAFixedCoordEquiv_foldAtom_mid, zero_sub,
      ← map_neg (evenTypeAFixedCoordEquiv K n), ← evenTypeAFoldAtomFixed_rev]
    exact evenTypeAFoldAtom_mem_range_typeB K n fun hc ↦
      hab (ha.trans (by simpa [rev_evenTypeAMidIdx] using (congrArg Fin.rev hc).symm))
  · by_cases hb : b = evenTypeAMidIdx n
    · rw [hb, evenTypeAFixedCoordEquiv_foldAtom_mid, sub_zero]
      exact evenTypeAFoldAtom_mem_range_typeB K n ha
    · obtain ⟨u, hu⟩ := exists_evenTypeASignedIdx ha
      obtain ⟨v, hv⟩ := exists_evenTypeASignedIdx (a := b.rev)
        (fun hc ↦ hb (by simpa [rev_evenTypeAMidIdx] using congrArg Fin.rev hc))
      have huv_ne : u ≠ v := fun hc ↦ hnotfix (by rw [← hu, hc, hv, Fin.rev_rev])
      have huv_opp : u ≠ TypeB.opp v := fun hc ↦
        hab (by rw [← hu, hc, ← rev_evenTypeASignedIdx, hv, Fin.rev_rev])
      rw [← hu, ← Fin.rev_rev b, ← hv, evenTypeAFoldAtomFixed_rev,
        map_neg (evenTypeAFixedCoordEquiv K n), sub_neg_eq_add, evenTypeAFixedCoordEquiv_signedIdx,
        evenTypeAFixedCoordEquiv_signedIdx, ← map_add, ← TypeB.rootOfPair_of_ne huv_ne,
        piAlgebraMap_mem_range_root_typeBBaseChangeRootSystem_iff,
        mem_range_root_typeBSimplyConnectedRootDatum_iff]
      exact ⟨u, v, (TypeB.isPair_iff u v).mpr (Or.inr fun hax ↦
        (TypeB.eq_or_eq_opp_of_axis_eq hax).elim huv_ne huv_opp), rfl⟩

/-- `evenTypeAFixedCoordEquiv K n` maps the folded roots of `typeAZeroSumRootPairing K (2 * n)`
bijectively onto the roots of `typeBBaseChangeRootSystem K n`. -/
theorem mem_range_root_typeBBaseChangeRootSystem_iff_mem_foldedIndices (n : ℕ)
    (x : LinearMap.fixedSubmodule (typeAZeroSumRevAut K (2 * n)).weightMap) :
    evenTypeAFixedCoordEquiv K n x ∈ Set.range (typeBBaseChangeRootSystem K n).root ↔
      (x : singleParityCheckCode K (Fin (2 * n + 1))) ∈
        (typeAZeroSumRootPairing K (2 * n)).foldedIndices (typeAZeroSumRevAut K (2 * n)) := by
  refine ⟨mem_foldedIndices_of_mem_range_typeB K, fun hx ↦ ?_⟩
  obtain ⟨p, hp⟩ := RootPairing.mem_foldedIndices.mp hx
  by_cases hfix : p.val.2 = p.val.1.rev
  · have hx' : x = evenTypeAFoldAtomFixed K n p.val.1 :=
      Subtype.ext (by rw [← hp, orbitSum_typeAZeroSumRevAut_eq, ite_eq_left hfix,
        coe_evenTypeAFoldAtomFixed])
    exact hx' ▸ evenTypeAFoldAtom_mem_range_typeB K n
      (fun hc ↦ p.property (by rw [hfix, hc, rev_evenTypeAMidIdx]))
  · have hx' : x = evenTypeAFoldAtomFixed K n p.val.1 - evenTypeAFoldAtomFixed K n p.val.2 :=
      Subtype.ext (by rw [← hp, orbitSum_typeAZeroSumRevAut_eq, ite_eq_right hfix,
        Submodule.coe_sub, coe_evenTypeAFoldAtomFixed, coe_evenTypeAFoldAtomFixed])
    exact hx' ▸ evenTypeAFoldAtom_sub_mem_range_typeB K n p.property hfix

omit [CharZero K] in
private lemma evenTypeAFoldAtom_rev (n : ℕ) (a : Fin (2 * n + 1)) :
    evenTypeAFoldAtom K n a.rev = -evenTypeAFoldAtom K n a := by
  rw [evenTypeAFoldAtom, Fin.rev_rev, evenTypeAFoldAtom, neg_typeAZeroSumVec]

private lemma evenTypeAFoldAtomFixed_signedIdx (n : ℕ) (u : Fin (2 * n)) :
    (evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n u) :
        singleParityCheckCode K (Fin (2 * n + 1))) =
      if (u : ℕ) < n then evenTypeABasisVec K n ⟨TypeB.axis u, TypeB.axis_lt u⟩
      else -evenTypeABasisVec K n ⟨TypeB.axis u, TypeB.axis_lt u⟩ := by
  have := u.isLt; by_cases hu : (u : ℕ) < n
  · have hax : (⟨TypeB.axis u, TypeB.axis_lt u⟩ : Fin n) = ⟨u, hu⟩ :=
      Fin.ext ((TypeB.axis_def u).trans (ite_eq_left hu))
    simp [hu, hax, evenTypeASignedIdx, evenTypeAFoldAtom_left]
  · have hax : (⟨TypeB.axis u, TypeB.axis_lt u⟩ : Fin n) = ⟨(u : ℕ) - n, by omega⟩ :=
      Fin.ext ((TypeB.axis_def u).trans (ite_eq_right hu))
    simp [hu, hax, evenTypeASignedIdx, evenTypeAFoldAtom_rev, evenTypeAFoldAtom_left]

private lemma mem_foldedIndices_typeAZeroSumRevAut_mp {n : ℕ}
    {x : singleParityCheckCode K (Fin (2 * n + 1))}
    (hx : x ∈ (typeAZeroSumRootPairing K (2 * n)).foldedIndices (typeAZeroSumRevAut K (2 * n))) :
    (∃ i : Fin n, x = evenTypeABasisVec K n i ∨ x = -evenTypeABasisVec K n i) ∨
      (∃ i j : Fin n, i ≠ j ∧
        (x = evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨
         x = evenTypeABasisVec K n i - evenTypeABasisVec K n j ∨
         x = -evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨
         x = -evenTypeABasisVec K n i - evenTypeABasisVec K n j)) := by
  obtain ⟨idx, hidx⟩ := (mem_range_root_typeBBaseChangeRootSystem_iff_mem_foldedIndices K n
    ⟨x, (RootPairing.mem_foldedIndices.mp hx).choose_spec ▸
      RootPairing.orbitSum_mem_fixedSubmodule _ _ _⟩).mpr hx
  rw [root_typeBBaseChangeRootSystem] at hidx
  obtain ⟨u, v, huv, hr⟩ := mem_range_root_typeBSimplyConnectedRootDatum_iff.mp ⟨idx, rfl⟩
  have hcase :=
    eq_evenTypeAFoldAtomFixed_of_coordEquiv_eq_rootOfPair K (hidx.symm.trans (congrArg _ hr))
  rcases eq_or_ne u v with rfl | hne
  · have hu : x = (evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n u) : _) :=
      congrArg Subtype.val (hcase.1 rfl)
    rw [evenTypeAFoldAtomFixed_signedIdx] at hu
    exact Or.inl ⟨⟨TypeB.axis u, TypeB.axis_lt u⟩, by by_cases hlu : (u : ℕ) < n <;> simp [hu, hlu]⟩
  · have hax : TypeB.axis u ≠ TypeB.axis v := ((TypeB.isPair_iff u v).mp huv).resolve_left hne
    have hx' : x = (evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n u) : _) +
        (evenTypeAFoldAtomFixed K n (evenTypeASignedIdx n v) : _) :=
      congrArg Subtype.val (hcase.2 hne)
    rw [evenTypeAFoldAtomFixed_signedIdx, evenTypeAFoldAtomFixed_signedIdx] at hx'
    refine Or.inr ⟨⟨TypeB.axis u, TypeB.axis_lt u⟩, ⟨TypeB.axis v, TypeB.axis_lt v⟩,
      fun hc ↦ hax (congrArg Fin.val hc), ?_⟩
    by_cases hlu : (u : ℕ) < n <;> by_cases hlv : (v : ℕ) < n <;>
      simp [hx', hlu, hlv, sub_eq_add_neg]

private lemma mem_foldedIndices_typeAZeroSumRevAut_mpr {n : ℕ}
    {x : singleParityCheckCode K (Fin (2 * n + 1))}
    (hx : (∃ i : Fin n, x = evenTypeABasisVec K n i ∨ x = -evenTypeABasisVec K n i) ∨
      (∃ i j : Fin n, i ≠ j ∧
        (x = evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨
         x = evenTypeABasisVec K n i - evenTypeABasisVec K n j ∨
         x = -evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨
         x = -evenTypeABasisVec K n i - evenTypeABasisVec K n j))) :
    x ∈ (typeAZeroSumRootPairing K (2 * n)).foldedIndices (typeAZeroSumRevAut K (2 * n)) := by
  have hdiff (a b : Fin (2 * n + 1)) (hab : a ≠ b) (hba : b ≠ a.rev) :
      evenTypeAFoldAtom K n a - evenTypeAFoldAtom K n b ∈
        (typeAZeroSumRootPairing K (2 * n)).foldedIndices (typeAZeroSumRevAut K (2 * n)) :=
    RootPairing.mem_foldedIndices.mpr
      ⟨⟨(a, b), hab⟩, by rw [orbitSum_typeAZeroSumRevAut_eq, ite_eq_right hba]⟩
  have hsingle (i : Fin n) : evenTypeABasisVec K n i ∈
      (typeAZeroSumRootPairing K (2 * n)).foldedIndices (typeAZeroSumRevAut K (2 * n)) :=
    (evenTypeAFixedShortLift_spec K n i).2.2 ▸ RootPairing.orbitSum_mem_foldedIndices _ _ _
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, hx⟩
  · exact hsingle i
  · obtain ⟨p, hp⟩ := RootPairing.mem_foldedIndices.mp (hsingle i)
    exact RootPairing.mem_foldedIndices.mpr
      ⟨_, (RootPairing.orbitSum_reflectionPerm_self _ _ p).trans (congrArg Neg.neg hp)⟩
  · have := i.isLt; have := j.isLt; have hij' := Fin.val_ne_of_ne hij
    rcases hx with rfl | rfl | rfl | rfl
    · simpa [evenTypeAFoldAtom_left, evenTypeAFoldAtom_rev, sub_neg_eq_add] using hdiff
        (evenTypeALeftIdx n i) (evenTypeALeftIdx n j).rev
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    · simpa [evenTypeAFoldAtom_left] using hdiff (evenTypeALeftIdx n i) (evenTypeALeftIdx n j)
        (by simp [Fin.ext_iff, hij']) (by simp [Fin.ext_iff]; omega)
    · simpa [evenTypeAFoldAtom_left, evenTypeAFoldAtom_rev, sub_neg_eq_add, add_comm] using
        hdiff (evenTypeALeftIdx n i).rev (evenTypeALeftIdx n j).rev
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    · simpa [evenTypeAFoldAtom_left, evenTypeAFoldAtom_rev, sub_eq_add_neg] using hdiff
        (evenTypeALeftIdx n i).rev (evenTypeALeftIdx n j)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

/-- Ambient characterization of `foldedIndices` for `typeAZeroSumRootPairing K (2 * n)` under
`typeAZeroSumRevAut K (2 * n)`: its elements are precisely `±fᵢ` and `±fᵢ ± fⱼ` (`i ≠ j`). -/
theorem mem_foldedIndices_typeAZeroSumRevAut_iff (n : ℕ)
    (x : singleParityCheckCode K (Fin (2 * n + 1))) :
    x ∈ (typeAZeroSumRootPairing K (2 * n)).foldedIndices (typeAZeroSumRevAut K (2 * n)) ↔
      (∃ i : Fin n, x = evenTypeABasisVec K n i ∨ x = -evenTypeABasisVec K n i) ∨
        (∃ i j : Fin n, i ≠ j ∧
          (x = evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨
           x = evenTypeABasisVec K n i - evenTypeABasisVec K n j ∨
           x = -evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨
           x = -evenTypeABasisVec K n i - evenTypeABasisVec K n j)) :=
  ⟨mem_foldedIndices_typeAZeroSumRevAut_mp K, mem_foldedIndices_typeAZeroSumRevAut_mpr K⟩

/-- `evenTypeAFixedCoordEquiv K n` sends the `k`-th simple orbit sum of `A₂ₙ` to the `k`-th
Bourbaki simple root of `typeBBaseChangeRootSystem K n`. -/
theorem evenTypeAFixedCoordEquiv_orbitSum_typeAZeroSumSimplePair (n : ℕ) (k : Fin n) :
    evenTypeAFixedCoordEquiv K n
        ⟨(typeAZeroSumRootPairing K (2 * n)).orbitSum (typeAZeroSumRevAut K (2 * n))
          (typeAZeroSumSimplePair (2 * n) ⟨k, by have := k.isLt; omega⟩),
          RootPairing.orbitSum_mem_fixedSubmodule _ _ _⟩ =
      (typeBBaseChangeRootSystem K n).root (typeBSimpleIndex n k) := by
  have hk := k.isLt
  have hrhs : (typeBBaseChangeRootSystem K n).root (typeBSimpleIndex n k) =
      Pi.algebraMap (Fin n) ℤ K (TypeB.weight n k - TypeB.weight n ((k : ℕ) + 1)) := by
    ext j; have := j.isLt
    simp only [root_typeBBaseChangeRootSystem, piAlgebraMap_apply, root_typeBSimpleIndex,
      CartanMatrix.B, Matrix.of_apply, Pi.sub_apply, TypeB.weight_apply, Fin.ext_iff]
    congr 1; split_ifs <;> omega
  rw [hrhs]
  have h₀ := orbitSum_typeAZeroSumRevAut_typeAZeroSumSimplePair K n k
  by_cases hlt : (k : ℕ) + 1 < n <;>
    [rw [map_sub, ← evenTypeAFixedCoordEquiv_evenTypeABasisVec K n k,
      ← evenTypeAFixedCoordEquiv_evenTypeABasisVec K n ⟨(k : ℕ) + 1, hlt⟩, ← map_sub];
     rw [TypeB.weight_eq_zero_of_le (by omega : n ≤ (k : ℕ) + 1), sub_zero,
      ← evenTypeAFixedCoordEquiv_evenTypeABasisVec K n k]] <;>
    exact congrArg _ (Subtype.ext (by simp [h₀, hlt]))

end Field

end TauCeti.DynkinType
