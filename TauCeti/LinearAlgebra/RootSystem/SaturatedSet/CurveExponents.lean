/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.StringLength
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The root and exponent pairs of the affine root curves

Let `λ` be a coweight of a reductive group in the saturated set of a dominant coweight `μ`. For a
root `α` with string length `k_α` and `1 ≤ j ≤ k_α`, the affine root curve `a ↦ t^λ x_α(t^{-j} a)`
in the Schubert variety of `μ` has tangent vector `t^{⟨λ, α⟩ - j} X_α` at `t^λ`. This file is about
the finite set of pairs `(α, ⟨λ, α⟩ - j)` which occur.

As everywhere in this directory, the statements are about weights `x` and `μ` of a root datum `P`.
So the pairs are `(α, ⟨x, α^∨⟩ - j)` with `1 ≤ j ≤ k_α = P.saturatedStringLength b μ x i`, where the
root `α` is written by its index `i`. For `x` in the saturated set of `μ`, the exponents attached to
`α` form the interval `-k_{-α} ≤ n < ⟨x, α^∨⟩`. The affine root curves of a group with root datum
`P` are obtained by applying the construction to `P.flip` and `b.flip`.

## Main definitions

* `RootPairing.affineRootCurveExponents P b μ x`: the pairs `(i, ⟨x, α_i^∨⟩ - j)` with
  `1 ≤ j ≤ k_{α_i}`.

## Main results

* `RootPairing.mem_affineRootCurveExponents_iff_exists`: membership in terms of the steps `j`.
* `RootPairing.mem_affineRootCurveExponents_iff`: the interval description.
* `RootPairing.finite_affineRootCurveExponents` and `RootPairing.ncard_affineRootCurveExponents`:
  the set is finite, with as many members as the sum of the string lengths.
* `RootPairing.ncard_affineRootCurveExponents_self`: for `x = μ` dominant the number of pairs is
  the sum of `⟨μ, α^∨⟩` over the positive roots `α`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.
-/

public section

open TauCeti

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y) (b : P.Base)

/-- The pairs of a root index `i` and an exponent `⟨x, α_i^∨⟩ - j` with `1 ≤ j ≤ k_{α_i}`, where
`k_{α_i}` is the length of the string of `α_i` through `x` in the saturated set of `μ`. -/
def affineRootCurveExponents (μ x : X) : Set (ι × ℤ) :=
  {p | ∃ j ∈ Finset.Icc 1 (P.saturatedStringLength b μ x p.1), p.2 = P.coroot' p.1 x - j}

variable {P b} {μ ν x : X} {i : ι} {n : ℤ}

/-- Membership in the exponent set: `n` is `⟨x, α_i^∨⟩ - j` for some `j` with `1 ≤ j ≤ k_{α_i}`. -/
theorem mem_affineRootCurveExponents_iff_exists :
    (i, n) ∈ P.affineRootCurveExponents b μ x ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ P.saturatedStringLength b μ x i ∧ n = P.coroot' i x - j := by
  simp only [affineRootCurveExponents, Set.mem_ofPred_eq, Finset.mem_Icc, and_assoc]

-- Not `@[simp]`: `simp` unfolds `P.coroot' i x` on the left-hand side, so `simpNF` rejects it.
/-- The pair attached to a step `j` of a string is a member exactly when `1 ≤ j ≤ k_{α_i}`. -/
theorem mk_coroot'_sub_mem_affineRootCurveExponents_iff {j : ℕ} :
    (i, P.coroot' i x - j) ∈ P.affineRootCurveExponents b μ x ↔
      1 ≤ j ∧ j ≤ P.saturatedStringLength b μ x i := by
  simp [mem_affineRootCurveExponents_iff_exists]

-- Not `@[simp]`: `simp` rewrites `P.weylGroupToPerm w i` to `(w : P.Aut).indexEquiv i` on the
-- left-hand side, so `simpNF` rejects it.
/-- The exponent set is equivariant under the Weyl group. -/
@[grind =]
theorem mk_weylGroupToPerm_mem_affineRootCurveExponents_smul_iff (w : P.weylGroup) :
    (P.weylGroupToPerm w i, n) ∈ P.affineRootCurveExponents b μ (w • x) ↔
      (i, n) ∈ P.affineRootCurveExponents b μ x := by
  simp only [mem_affineRootCurveExponents_iff_exists, saturatedStringLength_weylGroup_smul,
    coroot'_weylGroupToPerm_smul]

/-- **The exponents attached to a root form an interval**: for a member `x` of the saturated set of
`μ`, the pair `(α, n)` occurs exactly when `-k_{-α} ≤ n < ⟨x, α^∨⟩`. -/
theorem mem_affineRootCurveExponents_iff (hx : x ∈ P.saturatedSet b μ) :
    (i, n) ∈ P.affineRootCurveExponents b μ x ↔
      -(P.saturatedStringLength b μ x (P.reflectionPerm i i) : ℤ) ≤ n ∧ n < P.coroot' i x := by
  have h := saturatedStringLength_eq_add_reflectionPerm_self hx (i := i) (m := P.coroot' i x)
    (Int.cast_id).symm
  rw [mem_affineRootCurveExponents_iff_exists]
  constructor
  · rintro ⟨j, hj1, hj, rfl⟩
    omega
  · intro hn
    exact ⟨(P.coroot' i x - n).toNat, by omega, by omega, by omega⟩

/-- The exponent set grows with `μ`. -/
theorem affineRootCurveExponents_mono (h : P.rootLE b μ ν) :
    P.affineRootCurveExponents b μ x ⊆ P.affineRootCurveExponents b ν x := by
  rintro ⟨i, n⟩ hn
  obtain ⟨j, hj1, hj, hn⟩ := mem_affineRootCurveExponents_iff_exists.mp hn
  exact mem_affineRootCurveExponents_iff_exists.mpr
    ⟨j, hj1, hj.trans (saturatedStringLength_mono h), hn⟩

/-- The exponent set as the image of the finite set of pairs of a root and a step of its string. -/
private theorem affineRootCurveExponents_eq_image [Fintype ι] :
    P.affineRootCurveExponents b μ x =
      (fun p : Σ _ : ι, ℕ ↦ (p.1, P.coroot' p.1 x - p.2)) ''
        (Finset.univ.sigma fun i ↦ Finset.Icc 1 (P.saturatedStringLength b μ x i)) := by
  ext ⟨i, n⟩
  simp [mem_affineRootCurveExponents_iff_exists, eq_comm, and_assoc]

variable (P b) in
/-- **Only finitely many pairs of a root and an exponent occur.** -/
theorem finite_affineRootCurveExponents [Finite ι] (μ x : X) :
    (P.affineRootCurveExponents b μ x).Finite := by
  have := Fintype.ofFinite ι
  rw [affineRootCurveExponents_eq_image]
  exact (Finset.finite_toSet _).image _

variable (P b) in
/-- **The number of pairs is the sum of the string lengths.** -/
theorem ncard_affineRootCurveExponents [Fintype ι] (μ x : X) :
    (P.affineRootCurveExponents b μ x).ncard = ∑ i, P.saturatedStringLength b μ x i := by
  rw [affineRootCurveExponents_eq_image, Set.ncard_image_of_injective, Set.ncard_coe_finset,
    Finset.card_sigma]
  · simp
  · rintro ⟨i, m⟩ ⟨j, n⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    simpa using h

/-- **At a dominant `μ` the number of pairs is the sum of `⟨μ, α^∨⟩` over the positive roots**, that
is `⟨μ, 2ρ^∨⟩`. -/
theorem ncard_affineRootCurveExponents_self [Finite ι] [P.IsReduced]
    (hμ : ∀ i ∈ b.support, 0 ≤ P.coroot' i μ) :
    ((P.affineRootCurveExponents b μ μ).ncard : ℤ) =
      ∑ i ∈ posRootsFinset P b, P.coroot' i μ := by
  classical
  have := Fintype.ofFinite ι
  have := P.flip_isReduced
  have hμ' : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i μ = n := fun i hi ↦
    Int.eq_ofNat_of_zero_le (hμ i hi)
  rw [ncard_affineRootCurveExponents, Nat.cast_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  · rw [mem_posRootsFinset, not_mem_posRoots_iff_mem_negRoots] at hi
    rw [saturatedStringLength_self_of_mem_negRoots hi, Nat.cast_zero]
  · rw [mem_posRootsFinset] at hi
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (coroot'_nonneg_of_mem_posRoots P b ((mem_dominantChamber P b μ).mpr hμ) hi)
    rw [saturatedStringLength_self_of_mem_posRoots hμ' hi (by simpa using hn), hn]

end RootPairing
