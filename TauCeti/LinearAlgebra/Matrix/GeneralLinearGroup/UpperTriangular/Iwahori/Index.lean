/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.TitsSystem
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.DoubleCoset.Index
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The Iwahori–Matsumoto index formula for `GL_n`

Let `K` be a field with a surjective valuation `v : K → ℤᵐ⁰`, and let `I` be the Iwahori subgroup of
`GL_(n+1)(K)`. Let `q` be the order of the residue field, or `0` if the residue field is infinite.
This file proves that `I ∩ m I m⁻¹` has index `q ^ ℓ(m)` in `I` for every monomial matrix `m`, where
`ℓ` is the length on the Iwahori–Weyl group. Indices are natural numbers, and an infinite index is
`0`. So if the residue field is finite, the double coset `I m I` consists of `q ^ ℓ(m)` left cosets
of `I`.

Let `G₁` be the group of the matrices whose determinant has order zero, and let
`Valuation.glAffineTitsSystem` be the affine Tits system in `G₁`, whose Weyl group is the affine
Weyl group. The index for a simple reflection is `q`, by the parametrization
`Valuation.iwahoriQuotientEquivResidueField`, and the numbers `TauCeti.TitsSystem.cellIndex`
multiply where lengths add. This proves the formula for the monomial matrices in `G₁`. Every other
monomial matrix is the product of a matrix in `G₁` and a monomial matrix of length zero, which
normalizes `I`.

Completeness of `K` is not assumed. For dominant diagonal matrices, a formula in terms of the
exponents is in `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Degree`.

## Main definitions

* `Valuation.iwahoriQuotientEquivResidueField`: for a monomial matrix `m` with the coordinates of a
  simple reflection, the bijection of `I ⧸ (I ∩ m⁻¹ I m)` with the residue field.

## Main results

* `Valuation.relIndex_toConjAct_inv_smul_map_iwahori_of_eq_affineSimpleReflection`: for such an `m`
  the index of `I ∩ m⁻¹ I m` in `I` is `q`.
* `Valuation.cellIndex_glAffineTitsSystem_of_mem_simple`: the index `q_s` of a simple reflection `s`
  is `q`.
* `Valuation.isHeckeTriple_glAffineTitsSystem`: if the residue field is finite, `G₁` commensurates
  `I`.
* `Valuation.cellIndex_glAffineTitsSystem`: the index `q_w` of an element `w` of the affine Weyl
  group is `q ^ ℓ w`.
* `Valuation.relIndex_toConjAct_smul_map_iwahori`: `[I : I ∩ m I m⁻¹] = q ^ ℓ(m)` for every monomial
  matrix `m`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §§2--3.
-/

public section

open Matrix TauCeti TauCeti.GeneralLinear
open scoped WithZero Pointwise

namespace Valuation

universe u

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {n : ℕ}

local notation "I[" v ", " n "]" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori (Fin n) (Valuation.valuationSubring v))

/-! ### The index for a simple reflection -/

section SimpleReflection

variable {m : monomialGL K (n + 1)} {s : Option (Fin n)}
  (hm : monomialToIwahoriWeyl v m = affineSimpleReflection n s)

include hm

/-- Let `m` be a monomial matrix with the coordinates of the simple reflection with affine root at
the position `(a, b)`, where `a ≠ b`. Modulo the elements that conjugation by `m` keeps in the
Iwahori subgroup, every element of the Iwahori subgroup is a transvection `x_{ab}(c)`. -/
private theorem exists_conj_transvectionUnit_inv_mul_mem
    (hab : (affineSimpleRootIndex n s).1 ≠ (affineSimpleRootIndex n s).2)
    {g : GL (Fin (n + 1)) K} (hg : g ∈ I[v, n + 1]) :
    ∃ c, transvectionUnit hab c ∈ I[v, n + 1] ∧
      m * ((transvectionUnit hab c)⁻¹ * g) * (m : GL (Fin (n + 1)) K)⁻¹ ∈ I[v, n + 1] := by
  -- Write `g⁻¹ = y x_{ab}(d)`, where `y` is in the Iwahori subgroup and `y_{ab} = 0`.
  obtain ⟨y, hy, hy0, d, hd⟩ := exists_eq_mul_transvectionUnit_of_mem_map_iwahori hab (inv_mem hg)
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
    (v.mem_valuationSubring_iff _).2 ?_⟩, QuotientGroup.eq_conjAct_smul_subgroupOf.2 ?_⟩
  · rw [map_div₀, hc]
    exact div_le_one_of_le₀ ((v.transvectionUnit_mem_map_iwahori_iff_le_exp hab).1 hd) zero_le
  · simpa only [inv_inv, ConjAct.toConjAct_smul, mul_div_cancel₀ _ hc0] using hdg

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
    residue_eq_residue_iff_sub_lt_one, transvectionClass, transvectionClass,
    QuotientGroup.eq_conjAct_smul_subgroupOf, inv_inv, ConjAct.toConjAct_smul, hxx,
    v.conj_mem_map_iwahori_iff_of_eq_affineSimpleReflection hm hn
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

end SimpleReflection

/-! ### The index formula -/

local notation "G₁[" v ", " n "]" => MonoidHom.ker (GeneralLinearGroup.kottwitzHom (ι := Fin n) v)

variable (hv : Function.Surjective v)

/-- The index `q_w` of the cell of `g ∈ G₁` is the index of `I ∩ g I g⁻¹` in the Iwahori subgroup
`I`, computed in `GL_(n+1)(K)`. -/
theorem cellIndex_glAffineTitsSystem_eq_relIndex {w : (v.glAffineTitsSystem hv n).WeylGroup}
    {g : G₁[v, n + 1]} (hg : g ∈ (v.glAffineTitsSystem hv n).bruhatCell w) :
    (v.glAffineTitsSystem hv n).cellIndex w =
      (ConjAct.toConjAct (g : GL (Fin (n + 1)) K) • I[v, n + 1]).relIndex I[v, n + 1] := by
  have hle := v.map_iwahori_le_ker_kottwitzHom (n + 1)
  rw [TitsSystem.cellIndex_eq_relIndex _ hg, glAffineTitsSystem_subgroupB,
    Subgroup.toConjAct_smul_eq_mulAut_conj_smul, Subgroup.conj_smul_subgroupOf hle,
    Subgroup.relIndex_subgroupOf hle, Subgroup.toConjAct_smul_eq_mulAut_conj_smul]

/-- **The parameters of the affine Tits system of `GL_(n+1)`**: the index `q_s` of every simple
reflection `s` is the order of the residue field, or `0` if the residue field is infinite. -/
theorem cellIndex_glAffineTitsSystem_of_mem_simple {s : (v.glAffineTitsSystem hv n).WeylGroup}
    (hs : s ∈ (v.glAffineTitsSystem hv n).simple) :
    (v.glAffineTitsSystem hv n).cellIndex s =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) := by
  rw [← (v.glAffineTitsSystem hv n).inv_simple hs]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
  obtain ⟨hn, i, hi⟩ := (v.mk_mem_glAffineTitsSystem_simple_iff hv).1 hs
  rw [← v.relIndex_toConjAct_inv_smul_map_iwahori_of_eq_affineSimpleReflection hi hn,
    ← QuotientGroup.mk_inv,
    v.cellIndex_glAffineTitsSystem_eq_relIndex hv (TitsSystem.coe_mem_bruhatCell_mk _ _)]
  simp only [Subgroup.coe_inv, ConjAct.toConjAct_inv]

/-- If the residue field is finite, the matrices whose determinant has order zero commensurate the
Iwahori subgroup. -/
instance isHeckeTriple_glAffineTitsSystem [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    IsHeckeTriple (⊤ : Submonoid G₁[v, n + 1]) (v.glAffineTitsSystem hv n).subgroupB
      (v.glAffineTitsSystem hv n).subgroupB :=
  TitsSystem.isHeckeTriple_of_cellIndex_ne_zero _ fun _ hs ↦ by
    rw [v.cellIndex_glAffineTitsSystem_of_mem_simple hv hs]
    exact Nat.card_pos.ne'

/-- **The index formula for the affine Weyl group**: `q_w = q ^ ℓ w`, where `q` is the order of the
residue field, or `0` if the residue field is infinite. -/
theorem cellIndex_glAffineTitsSystem (w : (v.glAffineTitsSystem hv n).WeylGroup) :
    (v.glAffineTitsSystem hv n).cellIndex w =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) ^
        (v.glAffineTitsSystem hv n).simpleGenerators.wordLength w :=
  TitsSystem.cellIndex_eq_pow _ (fun _ hs ↦ v.cellIndex_glAffineTitsSystem_of_mem_simple hv hs) w

include hv in
/-- **The Iwahori–Matsumoto index formula for `GL_(n+1)`.** Let `I` be the Iwahori subgroup and let
`m` be a monomial matrix, of any determinant, over a field with normalized discrete valuation. Then
`[I : I ∩ m I m⁻¹] = q ^ ℓ(m)`, where `q` is the order of the residue field, or `0` if it is
infinite, and `ℓ(m)` is the length of the coordinates of `m` in the Iwahori–Weyl group. If the
residue field is finite, this is the number of left cosets of `I` in `I m I`. -/
theorem relIndex_toConjAct_smul_map_iwahori
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (m : monomialGL K (n + 1)) :
    (ConjAct.toConjAct (m : GL (Fin (n + 1)) K) • I[v, n + 1]).relIndex I[v, n + 1] =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) ^
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v m)) := by
  obtain ⟨h, hh, hmem⟩ :=
    v.exists_iwahoriWeylLength_eq_zero_and_mul_mem_ker_kottwitzHom.{u} hv m
  let g : (v.glAffineTitsSystem hv n).subgroupN := ⟨⟨_, hmem⟩,
    (v.glAffineTitsSystem_subgroupN hv n).ge (Subgroup.mem_subgroupOf.2 (m * h).property)⟩
  have hconj : ConjAct.toConjAct (m : GL (Fin (n + 1)) K) • I[v, n + 1] =
      ConjAct.toConjAct (g.val.val : GL (Fin (n + 1)) K) • I[v, n + 1] := by
    rw [show (g.val.val : GL (Fin (n + 1)) K) = m * h from rfl, -- by the definition of `g`
      map_mul, mul_smul,
      Subgroup.conjAct_pointwise_smul_eq_self
        (v.mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero hh)]
  rw [hconj, ← v.cellIndex_glAffineTitsSystem_eq_relIndex hv
      (TitsSystem.coe_mem_bruhatCell_mk _ g), cellIndex_glAffineTitsSystem,
    wordLength_glAffineTitsSystem_mk.{u}]
  rw [← RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v m)) hh, ← map_mul,
    ← map_mul]

end Valuation
