/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.TitsSystem
import TauCeti.Algebra.Group.Subgroup.Conjugates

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

## Main results

* `Valuation.cellIndex_glAffineTitsSystem_of_mem_simple`: the index `q_s` of a simple reflection `s`
  is `q`.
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

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v) {n : ℕ}

local notation "I[" v ", " n "]" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori (Fin n) (Valuation.valuationSubring v))
local notation "G₁[" v ", " n "]" => MonoidHom.ker (GeneralLinearGroup.kottwitzHom (ι := Fin n) v)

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
