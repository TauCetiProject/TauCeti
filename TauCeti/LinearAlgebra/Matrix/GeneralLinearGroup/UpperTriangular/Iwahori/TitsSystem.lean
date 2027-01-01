/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.GroupTheory.TitsSystem.Coxeter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.WeylGroup
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The affine Tits system of `GL_n`

Let `K` be a field with a surjective valuation `v : K → ℤᵐ⁰`, and let `n` be a natural number. Let
`G₁` be the group of the matrices in `GL_(n+1)(K)` whose determinant has order zero. This is the
kernel of the Kottwitz homomorphism `Matrix.GeneralLinearGroup.kottwitzHom`. This file constructs
the affine Tits system of `GL_(n+1)`: a Tits system in `G₁` in which

* `B` is the Iwahori subgroup of the integral matrices that are invertible and upper triangular
  modulo the maximal ideal;
* `N` is the group of the monomial matrices in `G₁`;
* the Weyl group is the affine Weyl group of the diagonal root datum, and the simple reflections are
  its simple reflections. In coordinates these are the elements
  `TauCeti.GeneralLinear.affineSimpleReflection n s` of `ℤ^(n+1) ⋊ S_(n+1)`, for `n ≥ 1`.

No completeness or finiteness of the residue field is assumed.

The multiplication axiom is reduced to one relation in rank one. Let `m` be a monomial matrix with
the coordinates of a simple reflection whose affine root is at the position `(a, b)`. An element of
the Iwahori subgroup is a product `y x_{ab}(c)` with `m y m⁻¹` in the Iwahori subgroup. If
`x_{ab}(c)` does not pass to the other side of `m`, then `m x_{ab}(c)` is the product of an element
of the Iwahori subgroup and the opposite transvection `x_{ba}(c⁻¹)`. For every monomial matrix `w`,
one of the conjugates `w⁻¹ x_{ab}(c) w` and `w⁻¹ x_{ba}(c⁻¹) w` lies in the Iwahori subgroup. The
affine node needs no separate treatment.

Conjugation by a monomial matrix whose coordinates have length zero in the Iwahori–Weyl group
preserves `B` and `N`, and so it permutes the simple reflections, by
`TauCeti.TitsSystem.weylEquiv_mem_simple_iff`.

## Main definitions

* `Valuation.iwahoriQuotientEquivResidueField`: for a monomial matrix `m` with the coordinates of a
  simple reflection, the bijection of `I ⧸ (I ∩ m⁻¹ I m)` with the residue field.
* `Valuation.glAffineTitsSystem`: the affine Tits system of `GL_(n+1)`.
* `Valuation.glAffineTitsSystemWeylGroupMulEquiv`: its Weyl group is the affine Weyl group.
* `Valuation.glAffineTitsSystemLift`: the lift of an element of the affine Weyl group to `N`.

## Main results

* `Valuation.closure_map_iwahori_union_monomialGL_eq_top`: the Iwahori subgroup and the
  monomial matrices in `G₁` generate `G₁`.
* `Valuation.doubleCoset_mul_doubleCoset_subset_of_eq_affineSimpleReflection`: the
  multiplication law
  `(I m I) (I w I) ⊆ I m w I ∪ I w I` for a monomial matrix `m` with the coordinates of a simple
  reflection and a monomial matrix `w`, which may have any determinant.
* `Valuation.relIndex_toConjAct_inv_smul_map_iwahori_of_eq_affineSimpleReflection`: for such an `m`
  the index of `I ∩ m⁻¹ I m` in `I` is the order of the residue field, or `0` if it is infinite.
* `Valuation.mk_mem_glAffineTitsSystem_simple_iff`: the simple reflections in coordinates.
* `Valuation.wordLength_glAffineTitsSystem_mk`: the length in the Tits system is the Iwahori–Weyl
  length `RootPairing.Base.iwahoriWeylLength` of the coordinates.
* `Valuation.map_conjNormal_glAffineTitsSystem_subgroupB` and
  `Valuation.map_conjNormal_glAffineTitsSystem_subgroupN`: conjugation by a monomial matrix of
  length zero preserves `B` and `N`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), 5–48, §2.
* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local: I. Données radicielles valuées*,
  Publ. Math. IHÉS 41 (1972), 5–251, §6.5.
* T. Haines and M. Rapoport, *On parahoric subgroups*, Adv. Math. 219 (2008), 188–198.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. IV, §2.
-/

public section

open Equiv Matrix TauCeti TauCeti.GeneralLinear
open WithZero (exp)
open scoped WithZero Pointwise

namespace Valuation

universe u

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {n : ℕ}

local notation "I[" v ", " n "]" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori (Fin n) (Valuation.valuationSubring v))

/-! ### The multiplication law for a simple reflection -/

/-- At every position `(a, b)` off the diagonal, an element of the Iwahori subgroup is the product
of an element of the Iwahori subgroup whose entry at `(a, b)` is zero and a transvection
`x_{ab}(c)`. -/
private theorem exists_eq_mul_transvectionUnit_of_mem_map_iwahori {a b : Fin n} (hab : a ≠ b)
    {g : GL (Fin n) K} (hg : g ∈ I[v, n]) :
    ∃ y ∈ I[v, n], y a b = 0 ∧ ∃ c, g = y * transvectionUnit hab c := by
  obtain ⟨g, hg, rfl⟩ := hg
  obtain ⟨y, hy, hy0, c, rfl⟩ :=
    exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge hab hg
  exact ⟨_, Subgroup.mem_map_of_mem _ hy, by simp [hy0], _, by rw [map_mul, map_transvectionUnit]⟩

section Multiplication

variable {m : monomialGL K (n + 1)} {s : Option (Fin n)}
  (hm : monomialToIwahoriWeyl v m = affineSimpleReflection n s)

include hm

/-- **Conjugation by a simple reflection.** Let `m` be a monomial matrix with the coordinates of the
simple reflection with affine root at the position `(a, b)`. If `g` lies in the Iwahori subgroup and
the valuation of its entry at `(a, b)` is not the largest one allowed there, then `m g m⁻¹` lies in
the Iwahori subgroup. -/
theorem conj_mem_map_iwahori_of_eq_affineSimpleReflection {g : GL (Fin (n + 1)) K}
    (hg : g ∈ I[v, n + 1])
    (h : v (g (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2) <
      exp (if (affineSimpleRootIndex n s).2 < (affineSimpleRootIndex n s).1 then -1 else 0 : ℤ)) :
    m * g * (m : GL (Fin (n + 1)) K)⁻¹ ∈ I[v, n + 1] := by
  rw [mem_map_iwahori_iff_le_exp] at hg
  refine v.conj_mem_map_iwahori_iff.2 ⟨fun i j ↦ ?_, hg.2⟩
  rw [hm]
  have hs := toAdd_affineSimpleReflection_left_sub s i j
  have hr := affineSimpleReflection_right s
  have hle := hg.1
  set w := affineSimpleReflection n s
  set p := affineSimpleRootIndex n s
  obtain rfl | hij := eq_or_ne i j
  · simpa using hle (w.right.symm i) (w.right.symm i)
  have key : v (g (w.right.symm i) (w.right.symm j)) ≤ exp ((if w.right.symm j < w.right.symm i
      then -1 else 0) - if (i, j) = p.swap then 1 else 0 : ℤ) := by
    by_cases hp : (i, j) = p.swap
    · rw [ite_eq_left hp]
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      simp only [Prod.fst_swap, Prod.snd_swap, hr, symm_swap, swap_apply_left, swap_apply_right]
      rwa [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add, sub_add_cancel]
    · simpa [hp] using hle (w.right.symm i) (w.right.symm j)
  refine key.trans (WithZero.exp_le_exp.2 ?_)
  have := lt_or_gt_of_ne (w.right.symm.injective.ne hij)
  have := lt_or_gt_of_ne hij
  split_ifs at hs ⊢ <;> omega

/-- **Conjugation by a simple reflection, as an equivalence.** Let `n ≥ 1`, let `m` be a monomial
matrix with the coordinates of the simple reflection with affine root at the position `(a, b)`, and
let `g` lie in the Iwahori subgroup. Then `m g m⁻¹` lies in the Iwahori subgroup if and only if the
valuation of the entry of `g` at `(a, b)` is not the largest one allowed there. -/
theorem conj_mem_map_iwahori_iff_of_eq_affineSimpleReflection (hn : n ≠ 0)
    {g : GL (Fin (n + 1)) K} (hg : g ∈ I[v, n + 1]) :
    m * g * (m : GL (Fin (n + 1)) K)⁻¹ ∈ I[v, n + 1] ↔
      v (g (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2) <
        exp (if (affineSimpleRootIndex n s).2 < (affineSimpleRootIndex n s).1
          then -1 else 0 : ℤ) := by
  refine ⟨fun h ↦ ?_, v.conj_mem_map_iwahori_of_eq_affineSimpleReflection hm hg⟩
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  have h := (v.conj_mem_map_iwahori_iff.1 h).1 (affineSimpleRootIndex n s).2
    (affineSimpleRootIndex n s).1
  rw [hm, affineSimpleReflection_right, symm_swap, swap_apply_left,
    swap_apply_right, toAdd_affineSimpleReflection_left,
    toAdd_affineSimpleReflection_left] at h
  refine h.trans_lt (WithZero.exp_lt_exp.2 ?_)
  have := lt_or_gt_of_ne hab
  simp only [hab, hab.symm, ite_true, ite_false]
  split_ifs <;> omega

/-- A monomial matrix with the coordinates of a simple reflection is a diagonal matrix, whose
entries have the valuations given by the translation part, times the permutation matrix of a
transposition. -/
private theorem exists_eq_diagonal_mul_permutationGL_swap :
    ∃ d : Fin (n + 1) → Kˣ, m.val = GeneralLinearGroup.diagonal d * permutationGL (k := K)
        (swap (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2) ∧
      ∀ i, v (d i) = exp ((affineSimpleReflection n s).left i).toAdd := by
  obtain ⟨m, hm'⟩ := m
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.1 hm'
  rw [monomialToIwahoriWeyl_apply] at hm
  refine ⟨d, ?_, fun i ↦ ?_⟩
  · rw [← affineSimpleReflection_right, ← hm]
  · rw [← hm, toAdd_ofAdd]
    exact v.valuation_eq_exp_neg_ord (by simp)

/-- Let `m` be a monomial matrix with the coordinates of the simple reflection with affine root at
the position `(a, b)`. The entry of `m` at `(a, b)` has the largest valuation which the Iwahori
subgroup allows there. -/
theorem valuation_apply_affineSimpleRootIndex_of_eq_affineSimpleReflection :
    v ((m : GL (Fin (n + 1)) K) (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2) =
      exp (if (affineSimpleRootIndex n s).2 < (affineSimpleRootIndex n s).1
        then -1 else 0 : ℤ) := by
  obtain ⟨d, hmd, hd⟩ := exists_eq_diagonal_mul_permutationGL_swap v hm
  have hm' : (m : GL (Fin (n + 1)) K) (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2 =
      d (affineSimpleRootIndex n s).1 := by
    simp [hmd]
  rw [hm', hd, toAdd_affineSimpleReflection_left]
  by_cases hab : (affineSimpleRootIndex n s).1 = (affineSimpleRootIndex n s).2 <;> simp [hab]

/-- **The rank one relation.** Let `m` be a monomial matrix with the coordinates of the simple
reflection with affine root at the position `(a, b)`, where `a ≠ b`. If `v c` is the largest
valuation which the Iwahori subgroup allows at `(a, b)`, then `m x_{ab}(c)` is the product of an
element of the Iwahori subgroup and `x_{ba}(c⁻¹)`. -/
private theorem exists_mul_transvectionUnit_eq
    (hab : (affineSimpleRootIndex n s).1 ≠ (affineSimpleRootIndex n s).2) {c : K} (hc : v c = exp
      (if (affineSimpleRootIndex n s).2 < (affineSimpleRootIndex n s).1 then -1 else 0 : ℤ)) :
    ∃ z ∈ I[v, n + 1], m * transvectionUnit hab c = z * transvectionUnit hab.symm c⁻¹ := by
  have hc0 : c ≠ 0 := v.ne_zero_iff.1 (by simp [hc])
  obtain ⟨t, hmt, hvt⟩ := exists_eq_diagonal_mul_permutationGL_swap v hm
  have hdiag := diagGL_mul_transvectionUnit_mul_inv hab t c⁻¹
  rw [mul_inv_eq_iff_eq_mul] at hdiag
  have hswap := permutationGL_swap_mul_transvectionUnit hab (Units.mk0 c hc0)
  rw [Units.val_inv_eq_inv_val, Units.val_mk0] at hswap
  refine ⟨transvectionUnit hab
      (t (affineSimpleRootIndex n s).1 * c⁻¹ * (t (affineSimpleRootIndex n s).2)⁻¹ : K) *
    GeneralLinearGroup.diagonal (t *
      (Pi.mulSingle (affineSimpleRootIndex n s).1 (-(Units.mk0 c hc0)⁻¹) *
        Pi.mulSingle (affineSimpleRootIndex n s).2 (Units.mk0 c hc0))), mul_mem ?_ ?_, ?_⟩
  · refine (v.transvectionUnit_mem_map_iwahori_iff_le_exp hab).2 ?_
    simp only [Units.val_inv_eq_inv_val, map_mul, map_inv₀, hvt, hc,
      toAdd_affineSimpleReflection_left, hab, hab.symm, ite_true, ite_false, ← WithZero.exp_neg,
      ← WithZero.exp_add, WithZero.exp_le_exp]
    split_ifs <;> simp
  · rw [← mul_one (GeneralLinearGroup.diagonal _), ← map_one permutationGL,
      diagGL_mul_permutationGL_mem_map_iwahori_iff]
    refine ⟨rfl, fun i ↦ (v.mem_unitGroup_iff_ord_eq_zero _).2 ?_⟩
    rw [v.ord_eq_iff_valuation_eq_exp_neg (by simp)]
    simp only [Pi.mul_apply, Pi.mulSingle_apply, Units.val_mul, map_mul, hvt,
      toAdd_affineSimpleReflection_left]
    split_ifs <;> simp_all [← WithZero.exp_add]
  · rw [hmt, mul_assoc, hswap, ← mul_assoc, ← mul_assoc, hdiag,
      map_mul GeneralLinearGroup.diagonal t]
    simp only [mul_assoc]

/-- Let `m` be a monomial matrix with the coordinates of a simple reflection. For every element `g`
of the Iwahori subgroup `I` and every monomial matrix `w`, the product `m g w` lies in `I m w I` or
in `I w I`. -/
private theorem mul_mul_mem_doubleCoset_union {g : GL (Fin (n + 1)) K} (hg : g ∈ I[v, n + 1])
    {w : GL (Fin (n + 1)) K} (hw : w ∈ monomialGL K (n + 1)) :
    m * g * w ∈
      DoubleCoset.doubleCoset (m * w) I[v, n + 1] I[v, n + 1] ∪
        DoubleCoset.doubleCoset w I[v, n + 1] I[v, n + 1] := by
  simp only [DoubleCoset.mem_doubleCoset, Set.mem_union]
  obtain rfl | hn := eq_or_ne n 0
  · -- For `GL_1` the matrix `m` lies in the Iwahori subgroup.
    have hm1 : m.val ∈ I[v, 0 + 1] := by
      rw [← Subgroup.mem_subgroupOf, ← ker_monomialToIwahoriWeyl, MonoidHom.mem_ker, hm,
        affineSimpleReflection_zero]
    exact .inr ⟨_, mul_mem hm1 hg, 1, one_mem _, by simp⟩
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  obtain ⟨y, hy, hy0, c, rfl⟩ := exists_eq_mul_transvectionUnit_of_mem_map_iwahori v hab hg
  have hyr := v.conj_mem_map_iwahori_of_eq_affineSimpleReflection hm hy (by simp [hy0])
  have hx := (mul_mem_cancel_left hy).1 hg
  rcases ((v.transvectionUnit_mem_map_iwahori_iff_le_exp hab).1 hx).lt_or_eq with hlt | heq
  · -- The transvection moves to the left past `m`.
    have hx := v.conj_mem_map_iwahori_of_eq_affineSimpleReflection hm hx (by simpa using hlt)
    exact .inl ⟨_, mul_mem hyr hx, 1, one_mem _, by group⟩
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.1 hw
  have hle := Subgroup.map_mono (f := GeneralLinearGroup.map (algebraMap v.valuationSubring K))
    (iwahoriOne_le_iwahori (m := Fin (n + 1)))
  rcases conj_transvectionUnit_mem_map_iwahoriOne_or (A := v.valuationSubring) d σ hab c with h | h
  · -- The transvection moves to the right past `w`.
    exact .inl ⟨_, hyr, _, hle h, by group⟩
  · -- The opposite transvection moves to the right past `w`.
    obtain ⟨z, hz, hfac⟩ := exists_mul_transvectionUnit_eq v hm hab heq
    refine .inr ⟨_, mul_mem hyr hz, _, hle h, ?_⟩
    set w := GeneralLinearGroup.diagonal d * permutationGL (k := K) σ
    calc m.val * (y * transvectionUnit hab c) * w =
          m * y * m.val⁻¹ * (m * transvectionUnit hab c) * w := by group
      _ = _ := by rw [hfac]; group

/-- **The multiplication law for a simple reflection.** Let `m` be a monomial matrix with the
coordinates of a simple reflection of the affine Weyl group of `GL_(n+1)`. Then
`(I m I) (I w I) ⊆ I m w I ∪ I w I` for the Iwahori subgroup `I` and every monomial matrix `w`. -/
theorem doubleCoset_mul_doubleCoset_subset_of_eq_affineSimpleReflection
    {w : GL (Fin (n + 1)) K} (hw : w ∈ monomialGL K (n + 1)) :
    DoubleCoset.doubleCoset (m : GL (Fin (n + 1)) K) I[v, n + 1] I[v, n + 1] *
        DoubleCoset.doubleCoset w I[v, n + 1] I[v, n + 1] ⊆
      DoubleCoset.doubleCoset (m * w) I[v, n + 1] I[v, n + 1] ∪
        DoubleCoset.doubleCoset w I[v, n + 1] I[v, n + 1] := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
  obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hy
  have hprod : b₁ * m * b₂ * (b₃ * w * b₄) = b₁ * (m * (b₂ * b₃) * w) * b₄ := by
    simp only [mul_assoc]
  beta_reduce
  rw [hprod]
  exact (mul_mul_mem_doubleCoset_union v hm (mul_mem hb₂ hb₃) hw).imp
    (DoubleCoset.mul_mul_mem_doubleCoset hb₁ · hb₄)
    (DoubleCoset.mul_mul_mem_doubleCoset hb₁ · hb₄)

/-- For `n ≥ 1`, conjugation by a monomial matrix with the coordinates of a simple reflection does
not preserve the Iwahori subgroup of `GL_(n+1)`. -/
theorem exists_conj_notMem_map_iwahori_of_eq_affineSimpleReflection (hn : n ≠ 0) :
    ∃ g ∈ I[v, n + 1], m * g * (m : GL (Fin (n + 1)) K)⁻¹ ∉ I[v, n + 1] := by
  have hc := v.valuation_apply_affineSimpleRootIndex_of_eq_affineSimpleReflection hm
  have hmem := (v.transvectionUnit_mem_map_iwahori_iff_le_exp
    (affineSimpleRootIndex_fst_ne_snd hn s)).2 hc.le
  refine ⟨_, hmem, fun h ↦ ?_⟩
  rw [v.conj_mem_map_iwahori_iff_of_eq_affineSimpleReflection hm hn hmem,
    coe_transvectionUnit_apply_same, hc] at h
  exact h.false

/-- Let `m` be a monomial matrix with the coordinates of the simple reflection with affine root at
the position `(a, b)`, where `a ≠ b`. Modulo the elements that conjugation by `m` keeps in the
Iwahori subgroup, every element of the Iwahori subgroup is a transvection `x_{ab}(c)`. -/
private theorem exists_conj_transvectionUnit_inv_mul_mem
    (hab : (affineSimpleRootIndex n s).1 ≠ (affineSimpleRootIndex n s).2)
    {g : GL (Fin (n + 1)) K} (hg : g ∈ I[v, n + 1]) :
    ∃ c, transvectionUnit hab c ∈ I[v, n + 1] ∧
      m * ((transvectionUnit hab c)⁻¹ * g) * (m : GL (Fin (n + 1)) K)⁻¹ ∈ I[v, n + 1] := by
  -- Write `g⁻¹ = y x_{ab}(d)`, where `y` is in the Iwahori subgroup and `y_{ab} = 0`.
  obtain ⟨y, hy, hy0, d, hd⟩ := exists_eq_mul_transvectionUnit_of_mem_map_iwahori v hab (inv_mem hg)
  obtain rfl : g = transvectionUnit hab (-d) * y⁻¹ := by
    rw [← inv_inv g, hd, _root_.mul_inv_rev, transvectionUnit_inv]
  refine ⟨-d, (mul_mem_cancel_right (inv_mem hy)).1 hg, ?_⟩
  rw [inv_mul_cancel_left]
  simpa [mul_assoc] using
    inv_mem (v.conj_mem_map_iwahori_of_eq_affineSimpleReflection hm hy (by simp [hy0]))

/-- Let `n ≥ 1` and let `m` be a monomial matrix with the coordinates of the simple reflection with
affine root at the position `(a, b)`. The transvections `x_{ab}(m_{ab} r)` with `r` integral lie in
the Iwahori subgroup. -/
theorem transvectionUnit_apply_mul_mem_map_iwahori_of_eq_affineSimpleReflection (hn : n ≠ 0)
    (r : v.valuationSubring) :
    transvectionUnit (affineSimpleRootIndex_fst_ne_snd hn s)
      ((m : GL (Fin (n + 1)) K) (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2 * r) ∈
        I[v, n + 1] := by
  rw [v.transvectionUnit_mem_map_iwahori_iff_le_exp, map_mul,
    v.valuation_apply_affineSimpleRootIndex_of_eq_affineSimpleReflection hm]
  exact mul_le_of_le_one_right' ((v.mem_valuationSubring_iff _).1 r.property)

/-- The class of the transvection `x_{ab}(m_{ab} r)` in the quotient of the Iwahori subgroup `I` by
`I ∩ m⁻¹ I m`. -/
private def transvectionClass (hn : n ≠ 0) (r : v.valuationSubring) : I[v, n + 1] ⧸
    ((ConjAct.toConjAct (m : GL (Fin (n + 1)) K))⁻¹ • I[v, n + 1]).subgroupOf I[v, n + 1] :=
  QuotientGroup.mk
    ⟨_, v.transvectionUnit_apply_mul_mem_map_iwahori_of_eq_affineSimpleReflection hm hn r⟩

private theorem transvectionClass_surjective (hn : n ≠ 0) :
    Function.Surjective (transvectionClass v hm hn) := by
  intro q
  obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
  have hc := v.valuation_apply_affineSimpleRootIndex_of_eq_affineSimpleReflection hm
  have hc0 := v.ne_zero_iff.1 (hc.trans_ne WithZero.exp_ne_zero)
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  obtain ⟨d, hd, hdg⟩ := exists_conj_transvectionUnit_inv_mul_mem v hm hab hg
  refine ⟨⟨d / (m : GL (Fin (n + 1)) K) (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2,
    (v.mem_valuationSubring_iff _).2 ?_⟩, QuotientGroup.eq.2 ?_⟩
  · rw [map_div₀, hc]
    exact div_le_one_of_le₀ ((v.transvectionUnit_mem_map_iwahori_iff_le_exp hab).1 hd) zero_le
  · rw [Subgroup.mem_subgroupOf, ← ConjAct.toConjAct_inv, Subgroup.mem_conjAct_smul_iff, inv_inv]
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_div_cancel₀ _ hc0] using hdg

private theorem ker_transvectionClass (hn : n ≠ 0) :
    Setoid.ker (transvectionClass v hm hn) =
      Setoid.ker (IsLocalRing.residue v.valuationSubring) := by
  have hmem := v.transvectionUnit_apply_mul_mem_map_iwahori_of_eq_affineSimpleReflection hm hn
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  ext r r'
  have hxx (c : K) : (transvectionUnit hab (c * r))⁻¹ * transvectionUnit hab (c * r') =
      transvectionUnit hab (c * (r' - r)) := by
    rw [transvectionUnit_inv, ← transvectionUnit_add, mul_sub, neg_add_eq_sub]
  rw [Setoid.ker_def, Setoid.ker_def, eq_comm (a := IsLocalRing.residue _ r),
    residue_eq_residue_iff_sub_lt_one, transvectionClass, transvectionClass, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, ← ConjAct.toConjAct_inv, Subgroup.mem_conjAct_smul_iff, inv_inv]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hxx]
  rw [v.conj_mem_map_iwahori_iff_of_eq_affineSimpleReflection hm hn
    (hxx _ ▸ mul_mem (inv_mem (hmem r)) (hmem r')), coe_transvectionUnit_apply_same, map_mul,
    v.valuation_apply_affineSimpleRootIndex_of_eq_affineSimpleReflection hm]
  exact mul_lt_iff_lt_one_right WithZero.exp_pos

/-- **The residue field parametrizes the double coset of a simple reflection.** Let `n ≥ 1`, let `I`
be the Iwahori subgroup and let `m` be a monomial matrix with the coordinates of a simple
reflection, with affine root at the position `(a, b)`. Then the quotient of `I` by `I ∩ m⁻¹ I m` is
in bijection with the residue field. The class of the transvection `x_{ab}(m_{ab} r)`, for `r`
integral, corresponds to the residue of `r`
(`Valuation.iwahoriQuotientEquivResidueField_mk_transvectionUnit`). -/
noncomputable def iwahoriQuotientEquivResidueField (hn : n ≠ 0) :
    I[v, n + 1] ⧸
        ((ConjAct.toConjAct (m : GL (Fin (n + 1)) K))⁻¹ • I[v, n + 1]).subgroupOf I[v, n + 1] ≃
      IsLocalRing.ResidueField v.valuationSubring :=
  -- Both sides are quotients of the valuation ring, by the same equivalence relation.
  (Setoid.surjectiveKerEqEquiv _ ⟨_, transvectionClass_surjective v hm hn, rfl⟩).symm.trans
    (Setoid.surjectiveKerEqEquiv _
      ⟨_, IsLocalRing.residue_surjective, (ker_transvectionClass v hm hn).symm⟩)

/-- The class of the transvection `x_{ab}(m_{ab} r)` corresponds to the residue of `r`. -/
@[simp]
theorem iwahoriQuotientEquivResidueField_mk_transvectionUnit (hn : n ≠ 0) (r : v.valuationSubring) :
    v.iwahoriQuotientEquivResidueField hm hn (QuotientGroup.mk
      ⟨_, v.transvectionUnit_apply_mul_mem_map_iwahori_of_eq_affineSimpleReflection hm hn r⟩) =
        IsLocalRing.residue _ r := by
  have h : Setoid.surjectiveKerEqEquiv _ ⟨_, transvectionClass_surjective v hm hn, rfl⟩
      (Quotient.mk _ r) = transvectionClass v hm hn r :=
    Setoid.surjectiveKerEqEquiv_apply_mk _ _ r
  rw [transvectionClass] at h
  rw [iwahoriQuotientEquivResidueField, Equiv.trans_apply, ← h, Equiv.symm_apply_apply,
    Setoid.surjectiveKerEqEquiv_apply_mk]

/-- The residue of `r` corresponds to the class of the transvection `x_{ab}(m_{ab} r)`. -/
@[simp]
theorem iwahoriQuotientEquivResidueField_symm_residue (hn : n ≠ 0) (r : v.valuationSubring) :
    (v.iwahoriQuotientEquivResidueField hm hn).symm (IsLocalRing.residue _ r) = QuotientGroup.mk
      ⟨_, v.transvectionUnit_apply_mul_mem_map_iwahori_of_eq_affineSimpleReflection hm hn r⟩ := by
  rw [Equiv.symm_apply_eq, iwahoriQuotientEquivResidueField_mk_transvectionUnit]

/-- **The index for a simple reflection.** Let `n ≥ 1`, let `I` be the Iwahori subgroup and let `m`
be a monomial matrix with the coordinates of a simple reflection. Then `I ∩ m⁻¹ I m` has index `q`
in `I`, where `q` is the order of the residue field. If the residue field is infinite, both sides
are `0`. -/
theorem relIndex_toConjAct_inv_smul_map_iwahori_of_eq_affineSimpleReflection (hn : n ≠ 0) :
    ((ConjAct.toConjAct (m : GL (Fin (n + 1)) K))⁻¹ • I[v, n + 1]).relIndex I[v, n + 1] =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  exact Nat.card_congr (v.iwahoriQuotientEquivResidueField hm hn)

end Multiplication

/-! ### The Tits system -/

local notation "G₁[" v ", " n "]" => MonoidHom.ker (GeneralLinearGroup.kottwitzHom (ι := Fin n) v)

/-- The Iwahori–Weyl coordinates of the monomial matrices with determinant of order zero. They lie
in the affine Weyl group. -/
private noncomputable def monomialToAffineWeyl (n : ℕ) :
    (monomialGL K n).subgroupOf G₁[v, n] →* (diagonalRootDatum.{u} n).affineWeylGroup :=
  (((diagonalRootDatum.{u} n).extendedAffineWeylGroup.subtype.comp
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} n).toMonoidHom).comp
      ((monomialToIwahoriWeyl v).comp
        (G₁[v, n].subtype.subgroupComap (monomialGL K n)))).codRestrict _ fun g ↦ by
      exact (coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff _).2
        (v.coe_monomialGL_mem_ker_kottwitzHom_iff.1 g.val.property)

private theorem coe_monomialToAffineWeyl (g : (monomialGL K n).subgroupOf G₁[v, n]) :
    (monomialToAffineWeyl.{u} v n g).val =
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} n
        (monomialToIwahoriWeyl v ⟨g.val.val, Subgroup.mem_subgroupOf.1 g.property⟩)).val :=
  -- This evaluates the composite which defines `monomialToAffineWeyl`.
  rfl

private theorem ker_monomialToAffineWeyl (n : ℕ) :
    (monomialToAffineWeyl.{u} v n).ker =
      (I[v, n].subgroupOf G₁[v, n]).subgroupOf ((monomialGL K n).subgroupOf G₁[v, n]) := by
  ext g
  rw [MonoidHom.mem_ker, ← OneMemClass.coe_eq_one, coe_monomialToAffineWeyl, OneMemClass.coe_eq_one,
    EmbeddingLike.map_eq_one_iff, ← MonoidHom.mem_ker, ker_monomialToIwahoriWeyl]
  simp only [Subgroup.mem_subgroupOf]

private theorem monomialToAffineWeyl_surjective (hv : Function.Surjective v) (n : ℕ) :
    Function.Surjective (monomialToAffineWeyl.{u} v n) := fun w ↦ by
  obtain ⟨w', hw'⟩ := (diagonalExtendedAffineWeylGroupMulEquiv.{u} n).surjective
    ⟨w, (diagonalRootDatum.{u} n).affineWeylGroup_le_extendedAffineWeylGroup w.property⟩
  obtain ⟨g, rfl⟩ := v.monomialToIwahoriWeyl_surjective hv w'
  have hg := v.coe_monomialGL_mem_ker_kottwitzHom_iff.2
    ((coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff.{u} _).1
      (by rw [hw']; exact w.property))
  exact ⟨⟨⟨g, hg⟩, Subgroup.mem_subgroupOf.2 g.property⟩,
    Subtype.ext ((coe_monomialToAffineWeyl v _).trans (congrArg Subtype.val hw'))⟩

private instance (n : ℕ) :
    ((I[v, n].subgroupOf G₁[v, n]).subgroupOf ((monomialGL K n).subgroupOf G₁[v, n])).Normal :=
  ker_monomialToAffineWeyl.{0} v n ▸ MonoidHom.normal_ker _

/-- The quotient of the monomial matrices with determinant of order zero by those in the Iwahori
subgroup is the affine Weyl group. -/
private noncomputable def quotientMulEquivAffineWeyl (hv : Function.Surjective v) (n : ℕ) :
    (monomialGL K n).subgroupOf G₁[v, n] ⧸
        (I[v, n].subgroupOf G₁[v, n]).subgroupOf ((monomialGL K n).subgroupOf G₁[v, n]) ≃*
      (diagonalRootDatum.{u} n).affineWeylGroup :=
  QuotientGroup.liftEquiv _ (monomialToAffineWeyl_surjective.{u} v hv n)
    (ker_monomialToAffineWeyl.{u} v n).symm

private theorem coe_quotientMulEquivAffineWeyl_mk (hv : Function.Surjective v)
    (g : (monomialGL K n).subgroupOf G₁[v, n]) :
    (quotientMulEquivAffineWeyl.{u} v hv n (QuotientGroup.mk g)).val =
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} n
        (monomialToIwahoriWeyl v ⟨g.val.val, Subgroup.mem_subgroupOf.1 g.property⟩)).val := by
  rw [quotientMulEquivAffineWeyl, QuotientGroup.liftEquiv_mk, coe_monomialToAffineWeyl]

/-- A class corresponds to an element with coordinates `w` if and only if its representatives have
the coordinates `w`. -/
private theorem coe_quotientMulEquivAffineWeyl_mk_eq_iff (hv : Function.Surjective v)
    {g : (monomialGL K n).subgroupOf G₁[v, n]}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)} :
    (quotientMulEquivAffineWeyl.{u} v hv n (QuotientGroup.mk g)).val =
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} n w).val ↔
      monomialToIwahoriWeyl v ⟨g.val.val, Subgroup.mem_subgroupOf.1 g.property⟩ = w := by
  rw [coe_quotientMulEquivAffineWeyl_mk, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq]

/-- **Generation by the Iwahori subgroup and monomial matrices.** For every valuation `v : K → ℤᵐ⁰`,
the Iwahori subgroup of `GL_n(K)` and the monomial matrices with determinant of order zero generate
the kernel of the Kottwitz homomorphism. -/
theorem closure_map_iwahori_union_monomialGL_eq_top (n : ℕ) :
    Subgroup.closure ((I[v, n].subgroupOf G₁[v, n] : Set G₁[v, n]) ∪
      (monomialGL K n).subgroupOf G₁[v, n]) = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  have hle := (Subgroup.map_mono (f := GeneralLinearGroup.map (algebraMap v.valuationSubring K))
    (iwahoriOne_le_iwahori (m := Fin n)))
  obtain ⟨a, ha, d, σ, b, hb, hg⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne v.valuationSubring g.val
  let a' : G₁[v, n] := ⟨a, v.map_iwahori_le_ker_kottwitzHom n (hle ha)⟩
  let b' : G₁[v, n] := ⟨b, v.map_iwahori_le_ker_kottwitzHom n (hle hb)⟩
  have hm : (a'⁻¹ * g * b'⁻¹).val = GeneralLinearGroup.diagonal d * permutationGL σ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, a', b', hg]
    group
  have hg : g = a' * (a'⁻¹ * g * b'⁻¹) * b' := by group
  rw [hg]
  have hmem : (a'⁻¹ * g * b'⁻¹).val ∈ monomialGL K n := by
    rw [hm]
    exact diagGL_mul_permutationGL_mem_monomialGL d σ
  exact mul_mem (mul_mem
    (Subgroup.subset_closure (.inl (Subgroup.mem_subgroupOf.2 (hle ha))))
    (Subgroup.subset_closure (.inr (Subgroup.mem_subgroupOf.2 hmem))))
    (Subgroup.subset_closure (.inl (Subgroup.mem_subgroupOf.2 (hle hb))))

/-- The classes with the coordinates of a simple reflection generate the Weyl group. -/
private theorem closure_simple (hv : Function.Surjective v) (n : ℕ) :
    Subgroup.closure {q | n ≠ 0 ∧ ∃ s, (quotientMulEquivAffineWeyl.{0} v hv (n + 1) q).val =
      (diagonalExtendedAffineWeylGroupMulEquiv.{0} _ (affineSimpleReflection n s)).val} = ⊤ := by
  classical
  set e := quotientMulEquivAffineWeyl.{0} v hv (n + 1)
  let cs := (diagonalRootBase.{0} n).componentAffineWeylCoxeterSystem
  have h : {q | n ≠ 0 ∧ ∃ s, (e q).val = (diagonalExtendedAffineWeylGroupMulEquiv.{0} _
      (affineSimpleReflection n s)).val} = e.symm.toMonoidHom '' Set.range cs.simple := by
    ext q
    obtain ⟨w, rfl⟩ := e.symm.surjective q
    simp only [Set.mem_ofPred_eq, MulEquiv.apply_symm_apply, eq_comm (a := w.val)]
    rw [← mem_range_componentAffineWeylCoxeterSystem_simple_iff]
    exact (e.symm.injective.mem_set_image).symm
  rw [h, ← MonoidHom.map_closure, cs.subgroupClosure_range_simple,
    Subgroup.map_top_of_surjective _ e.symm.surjective]

/-- **The affine Tits system of `GL_(n+1)`** over a field `K` with a surjective valuation `v : K →
ℤᵐ⁰`, in the group of the matrices whose determinant has order zero. The subgroup `B` is the Iwahori
subgroup, the subgroup `N` consists of the monomial matrices, and the simple reflections are the
classes with coordinates `TauCeti.GeneralLinear.affineSimpleReflection n s`. For `n = 0` there are
no simple reflections. -/
noncomputable def glAffineTitsSystem (hv : Function.Surjective v) (n : ℕ) :
    TitsSystem G₁[v, n + 1] where
  subgroupB := I[v, n + 1].subgroupOf G₁[v, n + 1]
  subgroupN := (monomialGL K (n + 1)).subgroupOf G₁[v, n + 1]
  closure_subgroupB_union_subgroupN := v.closure_map_iwahori_union_monomialGL_eq_top (n + 1)
  intersection_normal := inferInstance
  simple := {q | n ≠ 0 ∧ ∃ s, (quotientMulEquivAffineWeyl.{0} v hv (n + 1) q).val =
    (diagonalExtendedAffineWeylGroupMulEquiv.{0} _ (affineSimpleReflection n s)).val}
  closure_simple := v.closure_simple hv n
  exists_simpleRep_mul_self_mem q hq := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨-, s, hs⟩ := hq
    have hs := (coe_quotientMulEquivAffineWeyl_mk_eq_iff v hv).1 hs
    refine ⟨g, rfl, ?_⟩
    let m : monomialGL K (n + 1) := ⟨g.val.val, Subgroup.mem_subgroupOf.1 g.property⟩
    have h : m * m ∈ (monomialToIwahoriWeyl v).ker := by
      rw [MonoidHom.mem_ker, map_mul, hs, affineSimpleReflection_mul_self]
    rw [ker_monomialToIwahoriWeyl, Subgroup.mem_subgroupOf, Subgroup.coe_mul] at h
    rwa [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul]
  mul_doubleCoset_subset q hq := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨-, s, hs⟩ := hq
    have hs := (coe_quotientMulEquivAffineWeyl_mk_eq_iff v hv).1 hs
    refine ⟨g, rfl, fun w ↦ ?_⟩
    have hle := v.map_iwahori_le_ker_kottwitzHom (n + 1)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    beta_reduce
    rw [Set.mem_union, Subgroup.mem_doubleCoset_subgroupOf_iff hle,
      Subgroup.mem_doubleCoset_subgroupOf_iff hle]
    simp only [Subgroup.coe_mul]
    exact v.doubleCoset_mul_doubleCoset_subset_of_eq_affineSimpleReflection hs
      (Subgroup.mem_subgroupOf.1 w.property)
      (Set.mul_mem_mul ((Subgroup.mem_doubleCoset_subgroupOf_iff hle).1 hx)
        ((Subgroup.mem_doubleCoset_subgroupOf_iff hle).1 hy))
  exists_conj_not_mem q hq := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨hn, s, hs⟩ := hq
    have hs := (coe_quotientMulEquivAffineWeyl_mk_eq_iff v hv).1 hs
    obtain ⟨x, hx, h⟩ := v.exists_conj_notMem_map_iwahori_of_eq_affineSimpleReflection hs hn
    refine ⟨g, rfl, ⟨⟨x, v.map_iwahori_le_ker_kottwitzHom _ hx⟩, Subgroup.mem_subgroupOf.2 hx⟩, ?_⟩
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]

/-! ### The Weyl group and the simple reflections -/

section API

variable (hv : Function.Surjective v) (n : ℕ)

/-- The `B` subgroup of the affine Tits system is the Iwahori subgroup. -/
@[simp]
theorem glAffineTitsSystem_subgroupB :
    (v.glAffineTitsSystem hv n).subgroupB = I[v, n + 1].subgroupOf G₁[v, n + 1] := by
  rw [glAffineTitsSystem]

/-- The `N` subgroup of the affine Tits system consists of the monomial matrices with determinant of
order zero. -/
@[simp]
theorem glAffineTitsSystem_subgroupN :
    (v.glAffineTitsSystem hv n).subgroupN = (monomialGL K (n + 1)).subgroupOf G₁[v, n + 1] := by
  rw [glAffineTitsSystem]

variable {n}

/-- An element of the `N` subgroup of the affine Tits system is a monomial matrix. -/
theorem coe_mem_monomialGL_of_mem_glAffineTitsSystem_subgroupN
    (g : (v.glAffineTitsSystem hv n).subgroupN) :
    (g.val.val : GL (Fin (n + 1)) K) ∈ monomialGL K (n + 1) :=
  Subgroup.mem_subgroupOf.1 ((v.glAffineTitsSystem_subgroupN hv n).le g.property)

variable (n)

/-- **The Weyl group of the affine Tits system of `GL_(n+1)`** is the affine Weyl group of the
diagonal root datum. -/
noncomputable def glAffineTitsSystemWeylGroupMulEquiv :
    (v.glAffineTitsSystem hv n).WeylGroup ≃* (diagonalRootDatum.{u} (n + 1)).affineWeylGroup :=
  -- The Weyl group is `N ⧸ (B ∩ N)` by definition.
  quotientMulEquivAffineWeyl.{u} v hv (n + 1)

variable {n}

/-- The class of a monomial matrix corresponds to its Iwahori–Weyl coordinates. -/
@[simp]
theorem coe_glAffineTitsSystemWeylGroupMulEquiv_mk (g : (v.glAffineTitsSystem hv n).subgroupN) :
    (v.glAffineTitsSystemWeylGroupMulEquiv.{u} hv n (QuotientGroup.mk g)).val =
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
        (monomialToIwahoriWeyl v
          ⟨g, v.coe_mem_monomialGL_of_mem_glAffineTitsSystem_subgroupN hv g⟩)).val :=
  -- The Weyl group of the Tits system is by definition the quotient on which the private
  -- equivalence is defined.
  coe_quotientMulEquivAffineWeyl_mk v hv _

/-- **The simple reflections of the affine Tits system**: the class of a monomial matrix is a simple
reflection if and only if `n ≥ 1` and its Iwahori–Weyl coordinates are one of the simple reflections
`TauCeti.GeneralLinear.affineSimpleReflection`. -/
theorem mk_mem_glAffineTitsSystem_simple_iff {g : (v.glAffineTitsSystem hv n).subgroupN} :
    QuotientGroup.mk g ∈ (v.glAffineTitsSystem hv n).simple ↔ n ≠ 0 ∧ ∃ s,
      monomialToIwahoriWeyl v ⟨g, v.coe_mem_monomialGL_of_mem_glAffineTitsSystem_subgroupN hv g⟩ =
        affineSimpleReflection n s := by
  simp only [← coe_quotientMulEquivAffineWeyl_mk_eq_iff.{0} v hv (g := g)]
  exact Iff.rfl -- this is the definition of the simple reflections

/-- The lift of an element of `ℤ^(n+1) ⋊ S_(n+1)` whose translation part has sum zero, as an element
of the `N` subgroup of the affine Tits system. It depends on the choice of a unit `u` of `K`.
If `u` is a uniformizer, that is, has order one, then its class in the Weyl group is the element
with the given coordinates
(`Valuation.coe_glAffineTitsSystemWeylGroupMulEquiv_mk_glAffineTitsSystemLift`). -/
def glAffineTitsSystemLift (u : Kˣ)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (hw : ∑ i, (w.left i).toAdd = 0) : (v.glAffineTitsSystem hv n).subgroupN :=
  ⟨⟨iwahoriWeylLift u w, GeneralLinearGroup.mem_ker_kottwitzHom_iff.2 <| by
      rw [ord_det_iwahoriWeylLift, hw, neg_zero, zero_mul]⟩,
    (v.glAffineTitsSystem_subgroupN hv n).ge
      (Subgroup.mem_subgroupOf.2 (u.iwahoriWeylLift_mem_monomialGL w))⟩

/-- The underlying matrix of the lift is `TauCeti.GeneralLinear.iwahoriWeylLift u w`. -/
@[simp]
theorem coe_glAffineTitsSystemLift (u : Kˣ)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (hw : ∑ i, (w.left i).toAdd = 0) :
    ((v.glAffineTitsSystemLift hv u w hw).val.val : GL (Fin (n + 1)) K) = iwahoriWeylLift u w :=
  (rfl)

/-- **The class of the lift of `w`** for a uniformizer `u` is the element of the affine Weyl group
with coordinates `w`. In particular it does not depend on `u`. -/
theorem coe_glAffineTitsSystemWeylGroupMulEquiv_mk_glAffineTitsSystemLift {u : Kˣ}
    (hu : v.ord (u : K) = 1)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (hw : ∑ i, (w.left i).toAdd = 0) :
    (v.glAffineTitsSystemWeylGroupMulEquiv.{u} hv n
        (QuotientGroup.mk (v.glAffineTitsSystemLift hv u w hw))).val =
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w).val := by
  rw [coe_glAffineTitsSystemWeylGroupMulEquiv_mk]
  simp only [coe_glAffineTitsSystemLift, monomialToIwahoriWeyl_iwahoriWeylLift v u hu]

/-- The class of the lift of `w` is a simple reflection if and only if `n ≥ 1` and `w` is one of the
simple reflections `TauCeti.GeneralLinear.affineSimpleReflection`. -/
theorem mk_glAffineTitsSystemLift_mem_simple_iff {u : Kˣ} (hu : v.ord (u : K) = 1)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : ∑ i, (w.left i).toAdd = 0) :
    QuotientGroup.mk (v.glAffineTitsSystemLift hv u w hw) ∈ (v.glAffineTitsSystem hv n).simple ↔
      n ≠ 0 ∧ ∃ s, w = affineSimpleReflection n s := by
  rw [mk_mem_glAffineTitsSystem_simple_iff]
  simp only [coe_glAffineTitsSystemLift, monomialToIwahoriWeyl_iwahoriWeylLift v u hu]

section Length

variable [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]

/-- The isomorphism of Weyl groups preserves and reflects simple reflections. -/
theorem glAffineTitsSystemWeylGroupMulEquiv_mem_range_simple_iff
    {q : (v.glAffineTitsSystem hv n).WeylGroup} :
    v.glAffineTitsSystemWeylGroupMulEquiv.{u} hv n q ∈
        Set.range (diagonalRootBase.{u} n).componentAffineWeylCoxeterSystem.simple ↔
      q ∈ (v.glAffineTitsSystem hv n).simple := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [mem_range_componentAffineWeylCoxeterSystem_simple_iff, mk_mem_glAffineTitsSystem_simple_iff,
    coe_glAffineTitsSystemWeylGroupMulEquiv_mk]
  simp only [Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, eq_comm]

/-- The isomorphism of Weyl groups preserves the length. -/
@[simp]
theorem length_glAffineTitsSystemWeylGroupMulEquiv (q : (v.glAffineTitsSystem hv n).WeylGroup) :
    (diagonalRootBase.{u} n).componentAffineWeylCoxeterSystem.length
        (v.glAffineTitsSystemWeylGroupMulEquiv.{u} hv n q) =
      (v.glAffineTitsSystem hv n).simpleGenerators.wordLength q := by
  rw [← TitsSystem.coxeterSystem_length]
  refine CoxeterSystem.length_apply_of_mem_range_simple_iff _ _ _ (fun q ↦ ?_) q
  rw [glAffineTitsSystemWeylGroupMulEquiv_mem_range_simple_iff]
  simp

/-- **The length in the affine Tits system** of the class of a monomial matrix is the Iwahori–Weyl
length of its coordinates. -/
theorem wordLength_glAffineTitsSystem_mk (g : (v.glAffineTitsSystem hv n).subgroupN) :
    (v.glAffineTitsSystem hv n).simpleGenerators.wordLength (QuotientGroup.mk g) =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
        (monomialToIwahoriWeyl v
          ⟨g, v.coe_mem_monomialGL_of_mem_glAffineTitsSystem_subgroupN hv g⟩)) := by
  rw [← length_glAffineTitsSystemWeylGroupMulEquiv.{u},
    ← RootPairing.Base.iwahoriWeylLength_inclusion_affineWeylGroup]
  exact congrArg _ (Subtype.ext (coe_glAffineTitsSystemWeylGroupMulEquiv_mk v hv g))

/-- The length in the affine Tits system of the class of the lift of `w` is the Iwahori–Weyl length
of `w`. -/
theorem wordLength_glAffineTitsSystem_mk_glAffineTitsSystemLift {u : Kˣ} (hu : v.ord (u : K) = 1)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (hw : ∑ i, (w.left i).toAdd = 0) :
    (v.glAffineTitsSystem hv n).simpleGenerators.wordLength
        (QuotientGroup.mk (v.glAffineTitsSystemLift hv u w hw)) =
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) := by
  rw [← length_glAffineTitsSystemWeylGroupMulEquiv.{u},
    ← RootPairing.Base.iwahoriWeylLength_inclusion_affineWeylGroup]
  exact congrArg _ (Subtype.ext
    (v.coe_glAffineTitsSystemWeylGroupMulEquiv_mk_glAffineTitsSystemLift hv hu w hw))

end Length

/-! ### Elements of length zero -/

variable (n)

/-- Conjugation by a monomial matrix of any determinant preserves the `N` subgroup of the affine
Tits system. -/
theorem map_conjNormal_glAffineTitsSystem_subgroupN (g : monomialGL K (n + 1)) :
    (v.glAffineTitsSystem hv n).subgroupN.map
        ((MulAut.conjNormal (g : GL (Fin (n + 1)) K) : G₁[v, n + 1] ≃* G₁[v, n + 1]) :
          G₁[v, n + 1] →* G₁[v, n + 1]) =
      (v.glAffineTitsSystem hv n).subgroupN := by
  rw [glAffineTitsSystem_subgroupN]
  exact Subgroup.map_conjNormal_subgroupOf (Subgroup.le_normalizer g.property)

variable {n}

/-- **Elements of length zero act on the affine Tits system.** Conjugation by a monomial matrix
whose coordinates have length zero in the Iwahori–Weyl group preserves the `B` subgroup. It
preserves the `N` subgroup as well (`Valuation.map_conjNormal_glAffineTitsSystem_subgroupN`), so it
permutes the simple reflections. -/
theorem map_conjNormal_glAffineTitsSystem_subgroupB
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    {g : monomialGL K (n + 1)} (hg : (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v g)) = 0) :
    (v.glAffineTitsSystem hv n).subgroupB.map
        ((MulAut.conjNormal (g : GL (Fin (n + 1)) K) : G₁[v, n + 1] ≃* G₁[v, n + 1]) :
          G₁[v, n + 1] →* G₁[v, n + 1]) =
      (v.glAffineTitsSystem hv n).subgroupB := by
  rw [glAffineTitsSystem_subgroupB]
  exact Subgroup.map_conjNormal_subgroupOf
    (v.mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero hg)

end API

end Valuation
