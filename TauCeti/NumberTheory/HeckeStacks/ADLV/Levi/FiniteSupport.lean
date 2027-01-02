/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Slopes
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.Fundamental
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Emptiness of affine Deligne–Lusztig sets of `GL_n` for proper finite support

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
that are upper triangular modulo `π`, and let `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I w I}` be the affine
Deligne–Lusztig set of `b ∈ GL_n(L)` and an element `w` of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n`.

Write `w = x t^μ y` with `x, y ∈ S_n` and `μ` dominant, where `t^μ` is the diagonal matrix with
entries `π ^ μ i`, and such that `t^μ y` is the longest element of its coset `S_n t^μ y`. Every `w`
is of this form. The *finite part* of `w` is `y x`. Let `s` be the decreasing vector of Newton
slopes of `b`. This file proves that `X_w(b)` is empty if the finite part lies in a proper standard
parabolic subgroup of `S_n` and `s 0 + ⋯ + s i < μ 0 + ⋯ + μ i` for every `i < n - 1` such that the
simple reflection exchanging `i` and `i + 1` is not a generator of the parabolic subgroup. The
totals of `s` and `μ` need not agree. If they do, `μ - s` is a combination of the simple coroots,
and the condition says that the coefficients of `eᵢ - eᵢ₊₁` for these `i` are positive.

## The proof

Suppose that `y x` preserves the first `i + 1` indices. Then `w` is a `P`-alcove element for the
parabolic subgroup `P` whose first block consists of the images of these indices under `x`. So every
element of `I w I` is `σ`-conjugate to an element of `(M ∩ I) w`, where `M` is the Levi subgroup of
`P` (`TauCeti.ADLV.exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le`). The
determinant of the first block of such an element has the order `μ 0 + ⋯ + μ i`. If `b` is
`σ`-conjugate to it, this is the sum of `i + 1` of the Newton slopes of `b`, hence at most
`s 0 + ⋯ + s i`.

## Conventions

The condition on `t^μ y` says that `y⁻¹ j < y⁻¹ i` for all `i < j` with `μ i = μ j`. The literature
uses the Iwahori subgroup of the matrices which are *lower* triangular modulo `π`, for which the
normal form asks that `t^μ y` is the shortest element of its coset, or `y⁻¹ i < y⁻¹ j` for all
`i < j` with `μ i = μ j`. Conjugation by the longest element `w₀` of `S_n` exchanges the two Iwahori
subgroups and replaces `(x, μ, y)` by `(w₀ x, μ, y w₀)`. This does not change the finite part `y x`.

## Main results

* `TauCeti.ADLV.sum_neg_left_le_prefixSum_of_nonempty`: if `w` is a `P`-alcove element and `X_w(b)`
  is nonempty, then the Newton slopes of `b` dominate the orders of the determinants of the blocks.
* `TauCeti.ADLV.affineDeligneLusztigPoints_eq_empty_of_mem_parabolic_compl_singleton`: emptiness
  from one simple reflection which is missing in the finite part.
* `TauCeti.ADLV.affineDeligneLusztigPoints_eq_empty_of_mem_parabolic`: proper finite support forces
  emptiness.
* `TauCeti.ADLV.affineDeligneLusztigPoints_eq_empty_wittVector_of_mem_parabolic` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_eq_empty_breve_of_mem_parabolic`: the same over the
  fraction field of the Witt vectors of an algebraically closed field, and over the completion
  `Breve E` of the maximal unramified extension of a nonarchimedean local field `E`.
* `TauCeti.ADLV.eq_univ_of_affineDeligneLusztigPoints_nonempty_of_mem_parabolic`: the
  contrapositive of the emptiness criterion, for `x t_λ y` with `λ` nonincreasing.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §3.6 and Lemma 3.6.3.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.2.
* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, §9.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom TauCeti.GeneralLinear WithZero
open scoped Finset Isocrystal

namespace TauCeti.ADLV

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f n : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {b : GL (Fin n) L} {u : Lˣ} (hu : (u : L) = algebraMap O L π) {s : Fin n → ℚ}
  (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (u : L) s)
  (hs : Antitone s)

/-- The normalized valuation of `L`. -/
local notation "v" => IsDedekindDomain.HeightOneSpectrum.valuation L
  (IsDiscreteValuationRing.maximalIdeal O)

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin n) O)

include hσ hf hφ hπ hφπ hu hb hs

/-- **The Newton obstruction for `P`-alcove elements.** Let `ν` be a labelling of the indices which
is invariant under the permutation of `w`, and suppose that conjugation by the lift `m` of `w` maps
the part of `I` at the position `(i, j)` into `I`, for all `i` and `j` with `ν i < ν j`. Let
`s 0 ≥ s 1 ≥ ⋯` be the Newton slopes of `b`. If the affine Deligne–Lusztig set of `b` and `w` is
nonempty, then for every label `c` the order of the determinant of the block of `m` at the `r`
indices `i` with `ν i ≤ c`, which is the sum of the exponents of `π` in these rows of `m`, is at
most the sum of the `r` largest slopes. -/
theorem sum_neg_left_le_prefixSum_of_nonempty {α : Type*} [LinearOrder α] {ν : Fin n → α}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
    (hν : ∀ i, ν (w.right i) = ν i)
    (hc : ∀ i j, ν i < ν j → (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    (hX : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u w)).Nonempty) (c : α) :
    ((∑ i with ν i ≤ c, -(w.left i).toAdd : ℤ) : ℚ) ≤ prefixSum #{i | ν i ≤ c} s := by
  obtain ⟨_, hq⟩ := hX
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
  obtain ⟨g', -, a, ha, h⟩ := exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le hσ hf
    hφ hπ hφπ hu (fun i j ↦ by rw [hν, hν]) hc hg
  have hvπ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ)
  rw [← hu] at hvπ
  -- `b` is `σ`-conjugate to the block diagonal matrix `a * m`
  rw [← TwistedConjClasses.mk_inv_mul_mul (g * g') b, ← twistedConjugate_apply,
    ← twistedConjugate_twistedConjugate, h] at hb
  have hzero {g : GL (Fin n) L} (hg : g ∈ leviSubgroup ν L) (i j) (hij : ¬ (ν i ≤ c ↔ ν j ≤ c)) :
      g.val i j = 0 := (mem_leviSubgroup ν).1 hg i j fun h ↦ hij (h ▸ .rfl)
  have hle := hb.ord_det_toBlock_le_prefixSum hv hvπ hs (P := (ν · ≤ c))
    fun i j hj hi ↦ hzero (mul_mem ha.1 (iwahoriWeylLift_mem_leviSubgroup u hν)) i j (by tauto)
  -- the block of `a` is the image of an invertible matrix over `O`
  have hdet : v (a.val.toBlock (ν · ≤ c) (ν · ≤ c)).det = 1 := by
    obtain ⟨g, -, rfl⟩ := ha.2
    have hg : g.val.BlockTriangular ν := fun i j hij ↦ IsFractionRing.injective O L <| by
      simpa using (mem_leviSubgroup ν).1 ha.1 i j hij.ne'
    have hunit := hg.isUnit_det_toSquareBlockProp (p := (ν · ≤ c))
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit) fun _ _ h h' ↦ h.trans h'
    have hblock : (GeneralLinearGroup.map (algebraMap O L) g).val.toBlock (ν · ≤ c) (ν · ≤ c) =
        (algebraMap O L).mapMatrix (g.val.toBlock (ν · ≤ c) (ν · ≤ c)) := by
      ext
      simp
    rw [hblock, ← RingHom.map_det]
    exact (IsDiscreteValuationRing.integers_valuation_maximalIdeal
      L).isUnit_iff_valuation_eq_one.1 hunit
  have hmul : ((a * iwahoriWeylLift u w).val.toBlock (ν · ≤ c) (ν · ≤ c)).det =
      (a.val.toBlock (ν · ≤ c) (ν · ≤ c)).det *
        ((iwahoriWeylLift u w).val.toBlock (ν · ≤ c) (ν · ≤ c)).det := by
    rw [Units.val_mul, ← Matrix.det_mul, toBlock_mul_of_mul_eq_zero _ _ _ (ν · ≤ c)]
    intro i j k hi hj _
    rw [hzero ha.1 i j (by tauto), zero_mul]
  have hord : (v).ord ((a * iwahoriWeylLift u w).val.toBlock (ν · ≤ c) (ν · ≤ c)).det =
      ∑ i with ν i ≤ c, -(w.left i).toAdd := by
    have hlift := ord_det_toBlock_iwahoriWeylLift v u (g := w) (P := (ν · ≤ c)) fun i ↦ by rw [hν]
    rw [hmul]
    simpa [hdet, Valuation.ord_def, hvπ] using hlift
  rwa [hord, Fintype.card_subtype] at hle

/-- **Emptiness from one missing simple reflection.** Let `w = x t^μ y` with `μ` decreasing and
`y⁻¹ j < y⁻¹ i` for all `i < j` with `μ i = μ j`. Suppose that the finite part `y x` lies in the
standard parabolic subgroup of `S_n` generated by all simple reflections except the one that
exchanges `i` and `i + 1`. Let `s 0 ≥ s 1 ≥ ⋯` be the Newton slopes of `b`. If
`s 0 + ⋯ + s i < μ 0 + ⋯ + μ i`, then the affine Deligne–Lusztig set of `b` and `w` at Iwahori level
is empty. -/
theorem affineDeligneLusztigPoints_eq_empty_of_mem_parabolic_compl_singleton
    {x y : Perm (Fin n)} {μ : Fin n → ℤ} (hμ : Antitone μ)
    (hy : ∀ i j, i < j → μ i = μ j → y.symm j < y.symm i) {i : Fin (n - 1)}
    (hη : y * x ∈ (permCoxeterSystem n).parabolic {i}ᶜ)
    (hgap : prefixSum (i + 1) s < prefixSum (i + 1) μ) :
    affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u
      (.inr x * .inl (fun j ↦ .ofAdd (-μ j)) * .inr y)) = ∅ := by
  set w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) :=
    .inr x * .inl (fun j ↦ .ofAdd (-μ j)) * .inr y with hw
  have hright (j) : w.right j = x (y j) := by simp [hw]
  have hleft (j) : (w.left j).toAdd = -μ (x.symm j) := by simp [hw]
  have hsub : ({i}ᶜ : Set (Fin (n - 1))) ⊆ levelParabolicSet (twoBlockPartition n (i + 1)) :=
    fun k hk ↦ (mem_levelParabolicSet_twoBlockPartition _).2 fun h ↦ hk (Fin.ext (by omega))
  have hη (j) : twoBlockPartition n (i + 1) (y (x j)) = twoBlockPartition n (i + 1) j :=
    mem_fiberSubgroup.1 (parabolic_levelParabolicSet_le_fiberSubgroup _
      ((permCoxeterSystem n).parabolic_mono hsub hη)) j
  -- the parabolic subgroup is given by the block of the positions `j` with `x.symm j ≤ i`
  have hν (j) : twoBlockPartition n (i + 1) (x.symm (w.right j)) =
      twoBlockPartition n (i + 1) (x.symm j) := by
    simpa [hright] using hη (x.symm j)
  have hc (j k)
      (hjk : twoBlockPartition n (i + 1) (x.symm j) < twoBlockPartition n (i + 1) (x.symm k)) :
      (if w.right k < w.right j then 1 else 0) ≤
        (if k < j then 1 else 0) + (w.left (w.right k)).toAdd - (w.left (w.right j)).toAdd := by
    rw [← hν j, ← hν k, twoBlockPartition_lt_twoBlockPartition_iff] at hjk
    simp only [hright, symm_apply_apply] at hjk
    have hlt : y j < y k := Fin.lt_def.2 (hjk.1.trans_le hjk.2)
    have hle := hμ hlt.le
    have heq (h : μ (y j) = μ (y k)) : k < j := by simpa using hy _ _ hlt h
    simp only [hleft, hright, symm_apply_apply]
    split_ifs <;> omega
  refine Set.not_nonempty_iff_eq_empty.1 fun hX ↦ hgap.not_ge ?_
  have hle := sum_neg_left_le_prefixSum_of_nonempty hσ hf hφ hπ hφπ hu hb hs hν hc hX 0
  have hmem (j) : twoBlockPartition n (i + 1) (x.symm j) ≤ 0 ↔ (x.symm j).val < i + 1 := by
    rw [twoBlockPartition_apply]
    split_ifs with h <;> simpa using h
  have hcard : #{j | twoBlockPartition n (i + 1) (x.symm j) ≤ 0} = i + 1 := by
    rw [Finset.card_equiv x.symm (t := {j : Fin n | j.val < i + 1}) (by simp [hmem]),
      Fin.card_filter_val_lt]
    omega
  have hsum : ∑ j with twoBlockPartition n (i + 1) (x.symm j) ≤ 0, -(w.left j).toAdd =
      prefixSum (i + 1) μ := by
    rw [prefixSum_def]
    exact Finset.sum_equiv x.symm (by simp [hmem]) (by simp [hleft])
  rwa [hcard, hsum] at hle

/-- **Proper finite support forces emptiness.** Let `w = x t^μ y` with `μ` decreasing and
`y⁻¹ j < y⁻¹ i` for all `i < j` with `μ i = μ j`. Suppose that the finite part `y x` lies in the
standard parabolic subgroup of `S_n` for a proper subset `J` of the simple reflections. Let
`s 0 ≥ s 1 ≥ ⋯` be the Newton slopes of `b`, and suppose that `s 0 + ⋯ + s i < μ 0 + ⋯ + μ i` for
all `i < n - 1` which are not in `J`. Then the affine Deligne–Lusztig set of `b` and `w` at Iwahori
level is empty. -/
theorem affineDeligneLusztigPoints_eq_empty_of_mem_parabolic
    {x y : Perm (Fin n)} {μ : Fin n → ℤ} (hμ : Antitone μ)
    (hy : ∀ i j, i < j → μ i = μ j → y.symm j < y.symm i) {J : Set (Fin (n - 1))}
    (hJ : J ≠ Set.univ)
    (hη : y * x ∈ (permCoxeterSystem n).parabolic J)
    (hgap : ∀ i ∉ J, prefixSum (i + 1) s < prefixSum (i + 1) μ) :
    affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u
      (.inr x * .inl (fun j ↦ .ofAdd (-μ j)) * .inr y)) = ∅ := by
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem J).1 hJ
  exact affineDeligneLusztigPoints_eq_empty_of_mem_parabolic_compl_singleton hσ hf hφ hπ hφπ hu hb
    hs hμ hy ((permCoxeterSystem n).parabolic_mono
      (Set.subset_compl_singleton_iff.2 hi) hη) (hgap i hi)

/-- **Nonemptiness forces full support**, for elements `w = x t_λ y` with `λ` nonincreasing, where
`t_λ` lifts to the diagonal matrix with entries `π ^ (-λ i)`. Suppose that `λ` is not constant on
the inversions of `y⁻¹`. Let `J` be a set of simple reflections such that, for all `i < n - 1` which
are not in `J`, the sum of the `n - 1 - i` greatest Newton slopes of `b` is less than the sum of the
`n - 1 - i` greatest entries of `-λ`. If the affine Deligne–Lusztig set of `b` and `w` at Iwahori
level is nonempty and `y x` lies in the standard parabolic subgroup for `J`, then `J` contains all
simple reflections. The totals of the Newton slopes and of `-λ` need not agree. -/
theorem eq_univ_of_affineDeligneLusztigPoints_nonempty_of_mem_parabolic
    {x y : Perm (Fin n)} {lam : Fin n → ℤ} (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    {J : Set (Fin (n - 1))}
    (hlt : ∀ i ∉ J, prefixSum (n - 1 - i) s < prefixSum (n - 1 - i) fun i ↦ (-lam i.rev : ℚ))
    (hX : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u (.inr x * .inl (fun i ↦ .ofAdd (lam i)) * .inr y))).Nonempty)
    (hJ : y * x ∈ (permCoxeterSystem n).parabolic J) : J = Set.univ := by
  by_contra hJu
  -- rewrite `w` for the opposite dominant vector `μ`, by conjugation with the order reversal
  let μ (i : Fin n) : ℤ := -lam i.rev
  have hμ : Antitone μ := fun i j hij ↦ neg_le_neg (hlam (Fin.rev_le_rev.2 hij))
  have hw : (.inr x * .inl (fun i ↦ .ofAdd (lam i)) * .inr y :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) =
        .inr (x * Fin.revPerm) * .inl (fun i ↦ .ofAdd (-μ i)) * .inr (Fin.revPerm * y) := by
    ext i <;> simp [μ]
  rw [hw, affineDeligneLusztigPoints_eq_empty_of_mem_parabolic hσ hf hφ hπ hφπ hu hb hs hμ
    (J := Fin.rev ⁻¹' J) ?_ ?_ ?_ ?_] at hX
  · exact Set.not_nonempty_empty hX
  · intro i j hij h
    have hinv (k) : (Fin.revPerm * y).symm k = y⁻¹ k.rev := by
      rw [Equiv.symm_apply_eq]
      simp
    have hne : y⁻¹ j.rev ≠ y⁻¹ i.rev := by simpa using hij.ne'
    rw [hinv, hinv]
    exact hne.lt_of_le (not_lt.1 fun h' ↦
      hy j.rev i.rev (Fin.rev_lt_rev.2 hij) h' (neg_injective h).symm)
  · exact fun h ↦ hJu <| Set.preimage_injective.2 Fin.rev_surjective <|
      h.trans Set.preimage_univ.symm
  · rw [show Fin.revPerm * y * (x * Fin.revPerm) = Fin.revPerm * (y * x) * Fin.revPerm by group]
    exact revPerm_mul_mul_revPerm_mem_parabolic_iff.2 hJ
  · intro i hi
    have h := hlt i.rev hi
    rw [Fin.val_rev, show n - 1 - (n - 1 - (i + 1)) = (i : ℕ) + 1 by omega] at h
    simpa [μ, Int.cast_prefixSum] using h

end DiscreteValuationRing

section WittVector

variable {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {b : GL (Fin n) K(p, k)} {u : K(p, k)ˣ}

/-- **Proper finite support forces emptiness, over the Witt vectors** of an algebraically closed
field of characteristic `p`. Let `w = x t^μ y` with `μ` decreasing and `y⁻¹ j < y⁻¹ i` for all
`i < j` with `μ i = μ j`, lifted for the uniformizer `p`. Suppose that `y x` lies in the standard
parabolic subgroup of `S_n` for a proper subset `J` of the simple reflections, and that
`s 0 + ⋯ + s i < μ 0 + ⋯ + μ i` for all `i ∉ J`, where `s 0 ≥ s 1 ≥ ⋯` are the Newton slopes of
`b`. Then the affine Deligne–Lusztig set of `b` and `w` at Iwahori level is empty. -/
theorem affineDeligneLusztigPoints_eq_empty_wittVector_of_mem_parabolic (hu : (u : K(p, k)) = p)
    {s : Fin n → ℚ}
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b).HasNewtonSlopes
      (p : K(p, k)) s)
    (hs : Antitone s)
    {x y : Perm (Fin n)} {μ : Fin n → ℤ} (hμ : Antitone μ)
    (hy : ∀ i j, i < j → μ i = μ j → y.symm j < y.symm i) {J : Set (Fin (n - 1))}
    (hJ : J ≠ Set.univ)
    (hη : y * x ∈ (permCoxeterSystem n).parabolic J)
    (hgap : ∀ i ∉ J, prefixSum (i + 1) s < prefixSum (i + 1) μ) :
    affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      ((iwahori (Fin n) (_root_.WittVector p k)).map
        (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))) b
      (iwahoriWeylLift u (.inr x * .inl (fun j ↦ .ofAdd (-μ j)) * .inr y)) = ∅ :=
  affineDeligneLusztigPoints_eq_empty_of_mem_parabolic (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) (hu ▸ hb) hs hμ hy
    hJ hη hgap

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} {n : ℕ} {b : GL (Fin n) (Breve E)} {u : (Breve E)ˣ}

/-- The arithmetic Frobenius of `Breve E`, acting entrywise on `GL_n(Breve E)`. -/
local notation "Φ" => GeneralLinearGroup.map (n := Fin n) (frobenius E : Breve E →+* Breve E)

/-- **Proper finite support forces emptiness, over `Breve E`**, for the arithmetic Frobenius and a
uniformizer `π` of the nonarchimedean local field `E`. Let `w = x t^μ y` with `μ` decreasing and
`y⁻¹ j < y⁻¹ i` for all `i < j` with `μ i = μ j`, lifted for `π`. Suppose that `y x` lies in the
standard parabolic subgroup of `S_n` for a proper subset `J` of the simple reflections, and that
`s 0 + ⋯ + s i < μ 0 + ⋯ + μ i` for all `i ∉ J`, where `s 0 ≥ s 1 ≥ ⋯` are the Newton slopes of
`b`. Then the affine Deligne–Lusztig set of `b` and `w` at Iwahori level is empty. -/
theorem affineDeligneLusztigPoints_eq_empty_breve_of_mem_parabolic (hπ : Irreducible π)
    (hu : (u : Breve E) = algebraMap E (Breve E) π) {s : Fin n → ℚ}
    (hb : (TwistedConjClasses.mk Φ b).HasNewtonSlopes (algebraMap E (Breve E) π) s)
    (hs : Antitone s)
    {x y : Perm (Fin n)} {μ : Fin n → ℤ} (hμ : Antitone μ)
    (hy : ∀ i j, i < j → μ i = μ j → y.symm j < y.symm i) {J : Set (Fin (n - 1))}
    (hJ : J ≠ Set.univ)
    (hη : y * x ∈ (permCoxeterSystem n).parabolic J)
    (hgap : ∀ i ∉ J, prefixSum (i + 1) s < prefixSum (i + 1) μ) :
    affineDeligneLusztigPoints Φ
      ((iwahori (Fin n) 𝒪[Breve E]).map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E))))
      b (iwahoriWeylLift u (.inr x * .inl (fun j ↦ .ofAdd (-μ j)) * .inr y)) = ∅ := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, hϖ, hφϖ, hϖπ⟩ := h hπ
  exact affineDeligneLusztigPoints_eq_empty_of_mem_parabolic hσ hf hφ hϖ hφϖ (hu.trans hϖπ.symm)
    (hu ▸ hb) hs hμ hy hJ hη hgap

end LocalField

end TauCeti.ADLV
