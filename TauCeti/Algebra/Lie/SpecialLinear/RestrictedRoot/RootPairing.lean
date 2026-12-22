/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RootPairing
public import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Basic
public import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.LinearAlgebra.RootSystem.TypeAPairing

/-!
# The restricted root system of `𝔰𝔩_n(ℝ)` has type `A`

On `𝔰𝔩_{r+1}(ℝ)` with the Cartan involution `θ X = -Xᵀ` and the maximal abelian subspace
`𝔞 ⊆ 𝔭` of trace-zero diagonal matrices, the restricted roots are the `e_i - e_j`, `i ≠ j`, with
root spaces the lines `ℝ E_ij` (`TauCeti.mem_restrictedRoots_specialLinearDiagonal_iff`,
`TauCeti.restrictedRootSpace_specialLinearRestrictedRoot`). This file reads off the restricted
root pairing `LieEquiv.IsCartanInvolution.restrictedRootPairing` of this example:

* the restricted coroot of `e_i - e_j` is `E_ii - E_jj`, so the pairing of `e_i - e_j` with the
  coroot of `e_k - e_l` is `δ_ik - δ_il - δ_jk + δ_jl`;
* the simple roots `e_k - e_{k+1}`, `k < r`, form a base, whose Cartan matrix is
  `CartanMatrix.A r`: the restricted root system has Cartan type `A_r`;
* every restricted root has multiplicity `1`.

The reducedness, the base and the Cartan type depend only on the pairing formula, and are read off
it by the general results `RootPairing.isReduced_of_pairing_eq_delta`, `RootPairing.typeABase` and
`RootPairing.hasCartanType_typeABase` of `TauCeti.LinearAlgebra.RootSystem.TypeAPairing`.

## Main definitions

* `TauCeti.specialLinearRestrictedRootPairing`: the restricted root pairing of `𝔰𝔩_{r+1}(ℝ)`.
* `TauCeti.specialLinearRestrictedRootIndex`: the restricted root `e_i - e_j` as an index.
* `TauCeti.specialLinearRestrictedRootBase`: the base of simple roots `e_k - e_{k+1}`;
  `TauCeti.specialLinearIndivisibleRestrictedRootBase` is the same base of the indivisible
  restricted roots, with simple roots `TauCeti.specialLinearSimpleRoot`.

## Main results

* `TauCeti.specialLinearRestrictedRootPairing_coroot`: the coroot of `e_i - e_j` is `E_ii - E_jj`.
* `TauCeti.hasCartanType_specialLinearRestrictedRootPairing`: the restricted root system of
  `𝔰𝔩_{r+1}(ℝ)` has Cartan type `A_r`.
* `TauCeti.finrank_restrictedRootSpace_specialLinearDiagonal`: every restricted root of
  `𝔰𝔩_{r+1}(ℝ)` has multiplicity `1`.
* `TauCeti.mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff`: for a trace-zero diagonal `H`, the
  sum of the eigenspaces of `ad H` with nonnegative eigenvalue consists of the `X` with `X i j = 0`
  whenever `H i i < H j j`; `TauCeti.mem_positiveRestrictedRootSpace_specialLinearDiagonal_iff` is
  the form for the positive restricted root space, with `H i i ≤ H j j`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear LieEquiv.IsCartanInvolution Module Submodule Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {r : ℕ}

variable (r) in
/-- **The restricted root pairing of `𝔰𝔩_{r+1}(ℝ)`**, for the Cartan involution `X ↦ -Xᵀ` and the
trace-zero diagonal matrices `𝔞`. -/
noncomputable abbrev specialLinearRestrictedRootPairing :
    RootPairing (specialLinearDiagonal r ℝ).restrictedRoots ℝ
      (Dual ℝ (specialLinearDiagonal r ℝ)) (specialLinearDiagonal r ℝ) :=
  isCartanInvolution_cartanInvolution.restrictedRootPairing
    isMaximalAbelianInP_specialLinearDiagonal

variable (r) in
/-- The restricted root `e_i - e_j`, for `i ≠ j`, as an index of the restricted root pairing. -/
def specialLinearRestrictedRootIndex (i j : Fin (r + 1)) (hij : i ≠ j) :
    (specialLinearDiagonal r ℝ).restrictedRoots :=
  ⟨specialLinearRestrictedRoot r ℝ i j,
    mem_restrictedRoots_specialLinearDiagonal_iff.mpr ⟨i, j, hij, rfl⟩⟩

@[simp]
theorem coe_specialLinearRestrictedRootIndex {i j : Fin (r + 1)} (hij : i ≠ j) :
    (specialLinearRestrictedRootIndex r i j hij : Dual ℝ (specialLinearDiagonal r ℝ)) =
      specialLinearRestrictedRoot r ℝ i j :=
  (rfl)

/-- Every restricted root of `𝔰𝔩_{r+1}(ℝ)` is some `e_i - e_j`. -/
theorem exists_eq_specialLinearRestrictedRootIndex
    (μ : (specialLinearDiagonal r ℝ).restrictedRoots) :
    ∃ i j, ∃ hij : i ≠ j, μ = specialLinearRestrictedRootIndex r i j hij := by
  obtain ⟨i, j, hij, h⟩ := mem_restrictedRoots_specialLinearDiagonal_iff.mp μ.property
  exact ⟨i, j, hij, Subtype.ext h⟩

/-- **The restricted coroot of `e_i - e_j` is `E_ii - E_jj`.** -/
theorem specialLinearRestrictedRootPairing_coroot {i j : Fin (r + 1)} (hij : i ≠ j) :
    (specialLinearRestrictedRootPairing r).coroot (specialLinearRestrictedRootIndex r i j hij) =
      ⟨singleSubSingle i j 1, singleSubSingle_mem_specialLinearDiagonal r ℝ i j 1⟩ := by
  -- `E_ij` spans `𝔤_{e_i - e_j}`, so the `𝔰𝔩₂` triple `(H', E_ij, F)` of the restricted root
  -- has `F = c E_ji`, hence `H' = [E_ij, F] = c (E_ii - E_jj)`, and `(e_i - e_j)(H') = 2`
  -- forces `c = 1`.
  have hθ := isCartanInvolution_cartanInvolution (n := Fin (r + 1)) (K := ℝ)
  have h𝔞 := isMaximalAbelianInP_specialLinearDiagonal (r := r)
  have hμ : specialLinearRestrictedRoot r ℝ i j ≠ 0 :=
    (Submodule.mem_restrictedRoots.mp (specialLinearRestrictedRootIndex r i j hij).property).1
  have hE : single i j hij (1 : ℝ) ∈
      (specialLinearDiagonal r ℝ).restrictedRootSpace (specialLinearRestrictedRoot r ℝ i j) := by
    rw [restrictedRootSpace_specialLinearRestrictedRoot hij]
    exact mem_span_singleton_self _
  obtain ⟨F, hF, hT⟩ := hθ.exists_isSl2Triple_restrictedCoroot h𝔞 hμ hE
    (isSl2Triple_single (R := ℝ) hij).e_ne_zero
  rw [neg_specialLinearRestrictedRoot, restrictedRootSpace_specialLinearRestrictedRoot hij.symm,
    mem_span_singleton] at hF
  obtain ⟨c, rfl⟩ := hF
  have hH := hT.lie_e_f
  rw [lie_smul, lie_single_single_eq_singleSubSingle hij 1] at hH
  have h2 := hθ.apply_restrictedCoroot h𝔞.le_cartanP hμ
  rw [specialLinearRestrictedRoot_apply, ← hH] at h2
  simp only [SetLike.val_smul, Matrix.smul_apply, val_singleSubSingle, Matrix.sub_apply,
    Matrix.single_apply, hij, hij.symm, and_self, ite_true, ite_false, smul_eq_mul] at h2
  have hc : c = 1 := by linarith
  subst hc
  rw [LieEquiv.IsCartanInvolution.restrictedRootPairing_coroot]
  exact Subtype.ext (hH.symm.trans (one_smul ℝ _))

/-- The pairing of `e_i - e_j` with the coroot of `e_k - e_l` is `δ_ik - δ_il - δ_jk + δ_jl`. -/
theorem specialLinearRestrictedRootPairing_pairing {i j k l : Fin (r + 1)} (hij : i ≠ j)
    (hkl : k ≠ l) :
    (specialLinearRestrictedRootPairing r).pairing (specialLinearRestrictedRootIndex r i j hij)
        (specialLinearRestrictedRootIndex r k l hkl) =
      (if i = k then 1 else 0) - (if i = l then 1 else 0) - (if j = k then 1 else 0) +
        (if j = l then 1 else 0) := by
  rw [← RootPairing.root_coroot_eq_pairing, specialLinearRestrictedRootPairing_coroot,
    LieEquiv.IsCartanInvolution.restrictedRootPairing_toLinearMap_apply,
    LieEquiv.IsCartanInvolution.restrictedRootPairing_root, coe_specialLinearRestrictedRootIndex,
    specialLinearRestrictedRoot_apply]
  simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, and_self]
  split_ifs <;> subst_vars <;> simp_all

/-- The restricted roots of `𝔰𝔩_{r+1}(ℝ)` form a finite set. -/
instance finite_restrictedRoots_specialLinearDiagonal :
    Finite (specialLinearDiagonal r ℝ).restrictedRoots :=
  ((isCartanInvolution_cartanInvolution (n := Fin (r + 1)) (K := ℝ)).finite_restrictedRoots
    _).to_subtype

/-- **The restricted root system of `𝔰𝔩_{r+1}(ℝ)` is reduced**: the only restricted roots
proportional to a restricted root `α` are `±α`. -/
instance isReduced_specialLinearRestrictedRootPairing :
    (specialLinearRestrictedRootPairing r).IsReduced :=
  RootPairing.isReduced_of_pairing_eq_delta exists_eq_specialLinearRestrictedRootIndex
    fun _ _ _ _ ↦ specialLinearRestrictedRootPairing_pairing

/-! ### The base of simple roots -/

variable (r) in
/-- The simple restricted root `e_k - e_{k+1}` of `𝔰𝔩_{r+1}(ℝ)`, for `k < r`. -/
def specialLinearSimpleRestrictedRootIndex (k : Fin r) :
    (specialLinearDiagonal r ℝ).restrictedRoots :=
  specialLinearRestrictedRootIndex r k.castSucc k.succ Fin.castSucc_lt_succ.ne

theorem specialLinearSimpleRestrictedRootIndex_def (k : Fin r) :
    specialLinearSimpleRestrictedRootIndex r k =
      specialLinearRestrictedRootIndex r k.castSucc k.succ Fin.castSucc_lt_succ.ne :=
  (rfl)

/-- Distinct indices give distinct simple restricted roots. -/
theorem specialLinearSimpleRestrictedRootIndex_injective :
    Function.Injective (specialLinearSimpleRestrictedRootIndex r) :=
  RootPairing.injective_of_pairing_eq_delta (P := specialLinearRestrictedRootPairing r)
    (fun _ _ _ _ ↦ specialLinearRestrictedRootPairing_pairing)
    specialLinearSimpleRestrictedRootIndex_def

/-- `e_i - e_j = (e_i - e_0) - (e_j - e_0)`. -/
private theorem specialLinearRestrictedRootPairing_root_eq_sub (i j : Fin (r + 1)) (hij : i ≠ j) :
    (specialLinearRestrictedRootPairing r).root (specialLinearRestrictedRootIndex r i j hij) =
      specialLinearRestrictedRoot r ℝ i 0 - specialLinearRestrictedRoot r ℝ j 0 := by
  rw [LieEquiv.IsCartanInvolution.restrictedRootPairing_root,
    coe_specialLinearRestrictedRootIndex,
    specialLinearRestrictedRoot_sub_specialLinearRestrictedRoot]

variable (r) in
/-- **The base of simple restricted roots** `e_k - e_{k+1}`, `k < r`, of `𝔰𝔩_{r+1}(ℝ)`. -/
noncomputable def specialLinearRestrictedRootBase :
    (specialLinearRestrictedRootPairing r).Base :=
  RootPairing.typeABase (fun a ↦ specialLinearRestrictedRoot r ℝ a 0)
    exists_eq_specialLinearRestrictedRootIndex
    (fun _ _ _ _ ↦ specialLinearRestrictedRootPairing_pairing)
    specialLinearRestrictedRootPairing_root_eq_sub specialLinearSimpleRestrictedRootIndex_def
    (by rw [Subspace.dual_finrank_eq, finrank_eq_card_basis (specialLinearCorootBasis r ℝ),
      Fintype.card_fin])

/-- The simple roots of `TauCeti.specialLinearRestrictedRootBase` are the `e_k - e_{k+1}`. -/
theorem specialLinearRestrictedRootBase_support :
    (specialLinearRestrictedRootBase r).support =
      simpleSupport (specialLinearSimpleRestrictedRootIndex_injective (r := r)) :=
  RootPairing.typeABase_support ..

/-- The pairing of the simple roots `e_a - e_{a+1}` and `e_b - e_{b+1}` is the `(a, b)` entry of
the Cartan matrix of type `A_r`. -/
theorem specialLinearRestrictedRootPairing_pairing_simple (a b : Fin r) :
    (specialLinearRestrictedRootPairing r).pairing (specialLinearSimpleRestrictedRootIndex r a)
        (specialLinearSimpleRestrictedRootIndex r b) =
      (CartanMatrix.A r a b : ℝ) :=
  RootPairing.pairing_eq_cartanMatrix_A_of_pairing_eq_delta
    (fun _ _ _ _ ↦ specialLinearRestrictedRootPairing_pairing)
    specialLinearSimpleRestrictedRootIndex_def a b

/-- **The restricted root system of `𝔰𝔩_{r+1}(ℝ)` has Cartan type `A_r`**: relative to the base
of simple roots `e_k - e_{k+1}` its Cartan matrix is `CartanMatrix.A r`. In particular the
restricted root system of `𝔰𝔩₃(ℝ)` has type `A₂`. -/
theorem hasCartanType_specialLinearRestrictedRootPairing :
    HasCartanType (specialLinearRestrictedRootPairing r) (specialLinearRestrictedRootBase r)
      (.A r) :=
  RootPairing.hasCartanType_typeABase ..

/-- **Every restricted root of `𝔰𝔩_{r+1}(ℝ)` has multiplicity `1`**: its root space is the line
`ℝ E_ij`. -/
theorem finrank_restrictedRootSpace_specialLinearDiagonal
    (μ : (specialLinearDiagonal r ℝ).restrictedRoots) :
    finrank ℝ ((specialLinearDiagonal r ℝ).restrictedRootSpace μ) = 1 := by
  obtain ⟨i, j, hij, rfl⟩ := exists_eq_specialLinearRestrictedRootIndex μ
  rw [coe_specialLinearRestrictedRootIndex, restrictedRootSpace_specialLinearRestrictedRoot hij,
    finrank_span_singleton (isSl2Triple_single (R := ℝ) hij).e_ne_zero]

/-! ### Eigenspaces of a diagonal matrix -/

/-- The restricted root spaces of the trace-zero diagonal matrices span `𝔰𝔩_{r+1}(ℝ)`. -/
theorem iSup_restrictedRootSpace_specialLinearDiagonal_eq_top :
    ⨆ μ : Dual ℝ (specialLinearDiagonal r ℝ), (specialLinearDiagonal r ℝ).restrictedRootSpace μ =
      ⊤ :=
  isCartanInvolution_cartanInvolution.iSup_restrictedRootSpace_eq_top
    isMaximalAbelianInP_specialLinearDiagonal.le_cartanP
    fun _ hx _ hy ↦ isMaximalAbelianInP_specialLinearDiagonal.lie_eq_zero hx hy

/-- An element of the sum of the restricted root spaces `𝔤_μ` with `μ(H) ≥ 0` has zero `(i, j)`
entry when `H i i < H j j`. -/
private theorem apply_eq_zero_of_mem_nonnegEigenspaces (H : specialLinearDiagonal r ℝ)
    {X : sl (Fin (r + 1)) ℝ}
    (hX : X ∈ (ad ℝ (sl (Fin (r + 1)) ℝ) (H : sl (Fin (r + 1)) ℝ)).nonnegEigenspaces)
    {i j : Fin (r + 1)} (hij : specialLinearRestrictedRoot r ℝ i j H < 0) :
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  rw [nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace
    iSup_restrictedRootSpace_specialLinearDiagonal_eq_top] at hX
  let e : sl (Fin (r + 1)) ℝ →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ i j ∘ₗ (sl (Fin (r + 1)) ℝ).toSubmodule.subtype
  suffices _ ≤ LinearMap.ker e from this hX
  refine iSup₂_le fun μ hμ Y hY ↦ ?_
  have h := mem_restrictedRootSpace_specialLinearDiagonal_iff.mp hY H i j
  exact (mul_eq_zero.mp h).resolve_left
    (sub_neg.mpr (hij.trans_le hμ)).ne

/-- An element of the sum of the restricted root spaces `𝔤_μ` with `μ(H) > 0` has zero `(i, j)`
entry when `H i i ≤ H j j`. -/
private theorem apply_eq_zero_of_mem_positiveRestrictedRootSpace {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} (hX : X ∈ (specialLinearDiagonal r ℝ).positiveRestrictedRootSpace H)
    {i j : Fin (r + 1)} (hij : specialLinearRestrictedRoot r ℝ i j H ≤ 0) :
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  let e : sl (Fin (r + 1)) ℝ →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ i j ∘ₗ (sl (Fin (r + 1)) ℝ).toSubmodule.subtype
  suffices _ ≤ LinearMap.ker e from this hX
  refine positiveRestrictedRootSpace_le_iff.mpr fun μ hμ Y hY ↦ ?_
  have h := mem_restrictedRootSpace_specialLinearDiagonal_iff.mp hY H i j
  exact (mul_eq_zero.mp h).resolve_left
    (sub_neg.mpr (hij.trans_lt hμ)).ne

/-- **The eigenspaces of `ad H` with nonnegative eigenvalue**, for a trace-zero diagonal matrix `H`:
their sum consists of the `X` with `X i j = 0` whenever `H i i < H j j`. -/
theorem mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} :
    X ∈ (ad ℝ (sl (Fin (r + 1)) ℝ) (H : sl (Fin (r + 1)) ℝ)).nonnegEigenspaces ↔
      ∀ i j, specialLinearRestrictedRoot r ℝ i j H < 0 →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  refine ⟨fun hX i j ↦ apply_eq_zero_of_mem_nonnegEigenspaces H hX, fun h ↦ ?_⟩
  obtain ⟨q, hq, m, hm, rfl⟩ := mem_sup.mp (nonnegEigenspaces_ad_sup_positiveRestrictedRootSpace_neg
    iSup_restrictedRootSpace_specialLinearDiagonal_eq_top H ▸ mem_top (x := X))
  have hm0 : m = 0 := by
    ext i j
    rcases le_or_gt 0 (specialLinearRestrictedRoot r ℝ i j H) with hij | hij
    · exact apply_eq_zero_of_mem_positiveRestrictedRootSpace hm (by rwa [map_neg, neg_nonpos])
    · have := h i j hij
      rwa [AddMemClass.coe_add, Matrix.add_apply, apply_eq_zero_of_mem_nonnegEigenspaces H hq hij,
        zero_add] at this
  rwa [hm0, add_zero]

/-- **The positive restricted root space** of a trace-zero diagonal matrix `H` consists of the `X`
with `X i j = 0` whenever `H i i ≤ H j j`. -/
theorem mem_positiveRestrictedRootSpace_specialLinearDiagonal_iff {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} :
    X ∈ (specialLinearDiagonal r ℝ).positiveRestrictedRootSpace H ↔
      ∀ i j, specialLinearRestrictedRoot r ℝ i j H ≤ 0 →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  refine ⟨fun hX i j ↦ apply_eq_zero_of_mem_positiveRestrictedRootSpace hX, fun h ↦ ?_⟩
  obtain ⟨q, hq, m, hm, rfl⟩ := mem_sup.mp (nonnegEigenspaces_ad_sup_positiveRestrictedRootSpace_neg
    iSup_restrictedRootSpace_specialLinearDiagonal_eq_top (-H) ▸ mem_top (x := X))
  rw [neg_neg] at hm
  have hq0 : q = 0 := by
    ext i j
    rcases le_or_gt (specialLinearRestrictedRoot r ℝ i j H) 0 with hij | hij
    · have := h i j hij
      rwa [AddMemClass.coe_add, Matrix.add_apply,
        apply_eq_zero_of_mem_positiveRestrictedRootSpace hm hij, add_zero] at this
    · exact apply_eq_zero_of_mem_nonnegEigenspaces (-H) hq (by rwa [map_neg, neg_lt_zero])
  rwa [hq0, zero_add]

/-! ### The base of simple roots -/

variable (r) in
/-- The base of simple restricted roots `e_k - e_{k+1}` of `𝔰𝔩_{r+1}(ℝ)`, as a base of the
indivisible restricted roots; every restricted root of `𝔰𝔩_{r+1}(ℝ)` is indivisible. -/
noncomputable def specialLinearIndivisibleRestrictedRootBase :
    (specialLinearRestrictedRootPairing r).indivisible.Base :=
  have : HasUniqueDiv (Dual ℝ (specialLinearDiagonal r ℝ)) := .of_isTorsionFree ℝ _
  (specialLinearRestrictedRootBase r).indivisible
    (specialLinearRestrictedRootPairing r).isIndivisible_of_isReduced

theorem mem_support_specialLinearIndivisibleRestrictedRootBase
    {i : {i // (specialLinearRestrictedRootPairing r).IsIndivisible i}} :
    i ∈ (specialLinearIndivisibleRestrictedRootBase r).support ↔
      ∃ k, specialLinearSimpleRestrictedRootIndex r k = i := by
  rw [specialLinearIndivisibleRestrictedRootBase, RootPairing.Base.mem_support_indivisible,
    specialLinearRestrictedRootBase_support, mem_simpleSupport]

variable (r) in
/-- The simple root `e_k - e_{k+1}`, `k < r`, as an element of the support of
`TauCeti.specialLinearIndivisibleRestrictedRootBase`. -/
def specialLinearSimpleRoot (k : Fin r) :
    (specialLinearIndivisibleRestrictedRootBase r).support :=
  have : HasUniqueDiv (Dual ℝ (specialLinearDiagonal r ℝ)) := .of_isTorsionFree ℝ _
  ⟨⟨specialLinearSimpleRestrictedRootIndex r k,
    (specialLinearRestrictedRootPairing r).isIndivisible_of_isReduced _⟩,
    mem_support_specialLinearIndivisibleRestrictedRootBase.mpr ⟨k, rfl⟩⟩

/-- The restricted root indexed by `TauCeti.specialLinearSimpleRoot r k` is `e_k - e_{k+1}`. -/
theorem root_specialLinearSimpleRoot (k : Fin r) :
    (specialLinearRestrictedRootPairing r).indivisible.root (specialLinearSimpleRoot r k) =
      specialLinearRestrictedRoot r ℝ k.castSucc k.succ := by
  have h : (specialLinearSimpleRoot r k).val.val = specialLinearSimpleRestrictedRootIndex r k := rfl
  rw [RootPairing.indivisible_root, restrictedRootPairing_root, h,
    specialLinearSimpleRestrictedRootIndex_def, coe_specialLinearRestrictedRootIndex]

/-- The simple roots of `𝔰𝔩_{r+1}(ℝ)` are the `e_k - e_{k+1}`, `k < r`, without repetition. -/
theorem specialLinearSimpleRoot_bijective : Function.Bijective (specialLinearSimpleRoot r) := by
  refine ⟨fun k l h ↦ specialLinearSimpleRestrictedRootIndex_injective ?_, fun j ↦ ?_⟩
  · exact congrArg (fun j : (specialLinearIndivisibleRestrictedRootBase r).support ↦ j.val.val) h
  · obtain ⟨k, hk⟩ := mem_support_specialLinearIndivisibleRestrictedRootBase.mp j.property
    exact ⟨k, Subtype.ext (Subtype.ext hk)⟩

end TauCeti
