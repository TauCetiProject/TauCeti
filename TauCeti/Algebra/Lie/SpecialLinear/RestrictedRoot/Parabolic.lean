/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.RootPairing

/-!
# Standard parabolic subalgebras of `𝔰𝔩_n(ℝ)` are block upper triangular

On `𝔰𝔩_{r+1}(ℝ)` take the Cartan involution `X ↦ -Xᵀ`, the trace-zero diagonal matrices `𝔞` and the
simple restricted roots `α_k = e_k - e_{k+1}`, `k < r`. A set `J` of simple roots cuts `{0, …, r}`
into blocks: `k` and `k + 1` lie in the same block exactly when `k ∈ J`. This file proves that the
standard parabolic subalgebra `𝔮_J` consists of the matrices that are upper triangular by blocks:
the entry `X i j` with `j < i` vanishes unless every `k` with `j ≤ k < i` lies in `J`
(`TauCeti.mem_specialLinearStandardParabolic_iff`).

## Main definitions

* `TauCeti.specialLinearIndivisibleRestrictedRootBase`: the base of simple roots `e_k - e_{k+1}`, as
  a base of the indivisible restricted roots.
* `TauCeti.specialLinearStandardParabolic`: the standard parabolic subalgebra `𝔮_J` of a set `J` of
  simple roots, given by their indices `k < r`.

## Main results

* `TauCeti.mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff`: for a trace-zero diagonal `H`, the
  sum of the eigenspaces of `ad H` with nonnegative eigenvalue consists of the `X` with `X i j = 0`
  whenever `H i i < H j j`.
* `TauCeti.mem_specialLinearStandardParabolic_iff`: `𝔮_J` is block upper triangular.
* `TauCeti.toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces`: the dynamical
  description of `𝔮_J` by a diagonal matrix with weakly decreasing entries.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear LieEquiv.IsCartanInvolution Module Submodule Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {r : ℕ}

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

/-! ### Standard parabolic subalgebras -/

variable (r) in
/-- The **standard parabolic subalgebra** `𝔮_J` of `𝔰𝔩_{r+1}(ℝ)` for the set of simple roots
`e_k - e_{k+1}`, `k ∈ J`. -/
noncomputable def specialLinearStandardParabolic (J : Set (Fin r)) :
    LieSubalgebra ℝ (sl (Fin (r + 1)) ℝ) :=
  standardParabolic (specialLinearIndivisibleRestrictedRootBase r) (specialLinearSimpleRoot r '' J)

theorem specialLinearStandardParabolic_def (J : Set (Fin r)) :
    specialLinearStandardParabolic r J =
      standardParabolic (specialLinearIndivisibleRestrictedRootBase r)
        (specialLinearSimpleRoot r '' J) :=
  (rfl)

/-- The conditions of the dynamical description of `𝔮_J`, read on the diagonal entries. -/
private theorem forall_root_apply_iff {J : Set (Fin r)} {H : specialLinearDiagonal r ℝ} :
    (∀ j : (specialLinearIndivisibleRestrictedRootBase r).support,
      0 ≤ (specialLinearRestrictedRootPairing r).indivisible.root j H ∧
        ((specialLinearRestrictedRootPairing r).indivisible.root j H = 0 ↔
          j ∈ specialLinearSimpleRoot r '' J)) ↔
      ∀ k : Fin r, 0 ≤ specialLinearRestrictedRoot r ℝ k.castSucc k.succ H ∧
        (specialLinearRestrictedRoot r ℝ k.castSucc k.succ H = 0 ↔ k ∈ J) := by
  simp only [specialLinearSimpleRoot_bijective.surjective.forall, root_specialLinearSimpleRoot,
    specialLinearSimpleRoot_bijective.injective.mem_set_image]

/-- **The dynamical description of `𝔮_J`** in `𝔰𝔩_{r+1}(ℝ)`: for a trace-zero diagonal matrix `H`
with weakly decreasing entries, such that `H k k = H (k+1) (k+1)` exactly when `k ∈ J`, `𝔮_J` is the
sum of the eigenspaces of `ad H` with nonnegative eigenvalue. -/
theorem toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces {J : Set (Fin r)}
    {H : specialLinearDiagonal r ℝ}
    (hH : ∀ k : Fin r, 0 ≤ specialLinearRestrictedRoot r ℝ k.castSucc k.succ H)
    (hJ : ∀ k : Fin r, specialLinearRestrictedRoot r ℝ k.castSucc k.succ H = 0 ↔ k ∈ J) :
    (specialLinearStandardParabolic r J).toSubmodule =
      (ad ℝ (sl (Fin (r + 1)) ℝ) (H : sl (Fin (r + 1)) ℝ)).nonnegEigenspaces := by
  have h := forall_root_apply_iff.mpr fun k ↦ ⟨hH k, hJ k⟩
  exact toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (h j).1) fun j ↦ (h j).2

/-- **The standard parabolic subalgebras of `𝔰𝔩_{r+1}(ℝ)` are block upper triangular.** The matrix
`X` lies in `𝔮_J` exactly when each of its nonzero entries `X i j` below the diagonal has every `k`
with `j ≤ k < i` in `J`, that is, when `i` and `j` lie in the same block of `J`. -/
theorem mem_specialLinearStandardParabolic_iff {J : Set (Fin r)} {X : sl (Fin (r + 1)) ℝ} :
    X ∈ specialLinearStandardParabolic r J ↔
      ∀ (i j : Fin (r + 1)) (k : Fin r), j ≤ k.castSucc → k.succ ≤ i → k ∉ J →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  obtain ⟨H, hH⟩ := exists_forall_root_apply_nonneg
    (specialLinearIndivisibleRestrictedRootBase r) (specialLinearSimpleRoot r '' J)
  replace hH := forall_root_apply_iff.mp hH
  rw [← LieSubalgebra.mem_toSubmodule,
    toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces (fun k ↦ (hH k).1)
      fun k ↦ (hH k).2, mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff]
  simp only [specialLinearRestrictedRoot_apply, sub_nonneg, sub_neg, sub_eq_zero] at hH ⊢
  set h : Fin (r + 1) → ℝ := fun i ↦
    ((H : sl (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i i
  have hanti : Antitone h := Fin.antitone_iff_succ_le.mpr fun k ↦ (hH k).1
  -- `h i < h j` exactly when some `k ∉ J` separates `j` from `i`.
  have key (i j : Fin (r + 1)) :
      h i < h j ↔ ∃ k : Fin r, j ≤ k.castSucc ∧ k.succ ≤ i ∧ k ∉ J := by
    refine ⟨fun hij ↦ ?_, fun ⟨k, hjk, hki, hk⟩ ↦ (hanti hki).trans_lt
      (((hH k).1.lt_of_ne fun h ↦ hk ((hH k).2.mp h.symm)).trans_le (hanti hjk))⟩
    by_contra! hJ
    have hconst (m : Fin (r + 1)) : j ≤ m → m ≤ i → h m = h j := by
      induction m using Fin.induction with
      | zero => exact fun hj _ ↦ congrArg h (Fin.le_zero_iff.mp hj).symm
      | succ k ih =>
        intro hjk hki
        rcases hjk.eq_or_lt with rfl | hlt
        · rfl
        have hjk' : j ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
        rw [← ih hjk' (Fin.castSucc_lt_succ.le.trans hki)]
        exact ((hH k).2.mpr (hJ k hjk' hki)).symm
    exact hij.ne (hconst i (hanti.reflect_lt hij).le le_rfl)
  exact ⟨fun hX i j k hjk hki hk ↦ hX i j ((key i j).mpr ⟨k, hjk, hki, hk⟩),
    fun hX i j hij ↦ let ⟨k, hjk, hki, hk⟩ := (key i j).mp hij; hX i j k hjk hki hk⟩

end TauCeti
