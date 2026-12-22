/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.LinearAlgebra.Matrix.Colength
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DivisorConstant
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Pairing.Map
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Restriction
import TauCeti.LinearAlgebra.Matrix.ApproximateInverseGenerators
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Pi
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Colength
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Determinant

/-!
# Elementary-divisor colength bounds for edge pairings

Let `B` be an integral edge pairing with clearing scalar `c` for a Frobenius cycle `T`, with
pairing map `B.pairingMap u Q'` and near inverse `B.nearInverse u Av R'`. Suppose that `Av` lands
in a submodule `C` containing `allEdgesForms`, that it satisfies the averaging congruence modulo
`w ^ s` on `allEdgesForms`, and that every form `h` with `w ^ (s - 1) • h ∈ C` reduces into a
residue subspace `S` of small dimension. Then few generators beyond the image of
`B.pairingMap u Q' * Q` are needed to cover `c ^ 2 • ⊤`. With the determinant bound for origin
functions this bounds the colength of the composite edge restriction by
`3 * divisorConstant + θ * m` for each coordinate.

## Main results

* `TauCeti.FrobeniusCycle.EdgePairing.exists_finset_smul_top_le_range_pairingMap_mul_sup_span`:
  bounds the extra generators needed to cover `c ^ 2 • ⊤` over `(B.pairingMap u Q' * Q).range`.
* `TauCeti.FrobeniusCycle.EdgePairing.exists_colengthDvd_range_pairingMap_mul_edgeRestriction`:
  the elementary-divisor colength bound for `B.pairingMap u (edgeRestriction') * edgeRestriction`.

## Provenance

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`
(`New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span`,
`New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction`).
-/

public section

open IsLocalRing Matrix Module Submodule TauCeti.GeneralLinear
open scoped Kronecker Pointwise

namespace TauCeti.FrobeniusCycle

namespace EdgePairing

/-- Functions on `X × ι` whose slices all lie in `S` form a space of dimension
`card X * finrank S`. -/
private theorem finrank_iInf_comap_funLeft_prodMk {K X ι : Type*} [Field K] [Fintype X]
    [Finite ι] (S : Submodule K (ι → K)) :
    finrank K ↥(⨅ x : X, S.comap (LinearMap.funLeft K K (Prod.mk x))) =
      Fintype.card X * finrank K S := by
  have h : (⨅ x : X, S.comap (LinearMap.funLeft K K (Prod.mk x))) =
      (Submodule.pi Set.univ fun _ : X ↦ S).comap (LinearEquiv.curry K K X ι).toLinearMap := by
    ext f
    have hf (x : X) : LinearMap.funLeft K K (Prod.mk x) f = LinearEquiv.curry K K X ι f x := by
      ext; simp [LinearMap.funLeft_apply]
    simp [Submodule.mem_pi, hf]
  rw [h, ((LinearEquiv.curry K K X ι).ofSubmodule' _).finrank_eq, Submodule.finrank_pi_univ]
  simp

section ColengthBound

variable {W R H Ed V : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [IsDomain R]
  [ValuationRing R] [Fintype H] [DecidableEq H] [Fintype Ed] [DecidableEq Ed]
  [Fintype V] [DecidableEq V] {N k n : ℕ} {T : FrobeniusCycle W R N} {c : R}
  (B : EdgePairing T k n c)

/-- Under an edge-condition submodule `C`, residue subspace `S`, and averaging matrix `Av`,
`c ^ 2 • ⊤` lies in `(B.pairingMap u Q' * Q).range` together with at most `θ * |V| * |Exp|`
extra generators. -/
theorem exists_finset_smul_top_le_range_pairingMap_mul_sup_span {r s : ℕ} {θ : ℝ}
    (hw : ¬IsUnit T.w) (hprec : c ^ 2 * T.w ∣ T.w ^ (s - 1))
    {C : Submodule R (Exponent N k n → R)}
    {S : Submodule (ResidueField R) (Exponent N k n → ResidueField R)}
    {Av : Matrix (Exponent N k n) (Exponent N k n) R}
    (hAll : T.allEdgesForms k n r ≤ C) (hAv_mem : ∀ x, Av *ᵥ x ∈ C)
    (hAv_pair : ∀ (x y : Exponent N k n → R), y ∈ T.allEdgesForms k n r →
      T.w ^ s ∣ y ⬝ᵥ (diagonal B.weight *ᵥ (Av *ᵥ x)) - c * (y ⬝ᵥ (diagonal B.weight *ᵥ x)))
    (hS : ∀ h : Exponent N k n → R, T.w ^ (s - 1) • h ∈ C →
      (fun β ↦ residue R (h β)) ∈ S)
    (hdim : ((parahoricSubgroup (twoBlockLabel (k := k) r) (maximalIdeal W)).index : ℝ) *
      finrank (ResidueField R) S ≤ (1 + θ) * Fintype.card (Exponent N k n))
    (u : Ed → GL H R)
    {Q Q' : Matrix ((H × Ed) × Exponent N k n) (V × Exponent N k n) R}
    {L L' : Matrix (V × Exponent N k n) ((H × Ed) × Exponent N k n) R}
    (hL : L * Q = 1) (hL' : L' * Q' = 1)
    (hQ : ∀ (v : V × Exponent N k n → R) (x : H × Ed),
      (fun β ↦ (Q *ᵥ v) (x, β)) ∈ T.allEdgesForms k n r)
    (hQ' : ∀ (i : V × Exponent N k n) (x : H × Ed),
      (fun β ↦ Q' (x, β) i) ∈ T.allEdgesForms k n r)
    (hcard : Fintype.card (H × Ed) =
      Fintype.card V * (parahoricSubgroup (twoBlockLabel (k := k) r) (maximalIdeal W)).index) :
    ∃ t : Finset (V × Exponent N k n → R),
      (t.card : ℝ) ≤ θ * (Fintype.card V * Fintype.card (Exponent N k n)) ∧
      c ^ 2 • (⊤ : Submodule R (V × Exponent N k n → R)) ≤
        (B.pairingMap u Q' * Q).mulVecLin.range ⊔ span R (t : Set (V × Exponent N k n → R)) := by
  classical
  let C_all : Submodule R ((H × Ed) × Exponent N k n → R) :=
    ⨅ x : H × Ed, C.comap (LinearMap.funLeft R R (Prod.mk x))
  let S_all : Submodule (ResidueField R) ((H × Ed) × Exponent N k n → ResidueField R) :=
    ⨅ x : H × Ed, S.comap (LinearMap.funLeft (ResidueField R) (ResidueField R) (Prod.mk x))
  have hu : ∃ z ∈ maximalIdeal R, T.w ^ (s - 1) = c ^ 2 * z := by
    obtain ⟨d, hd⟩ := hprec
    exact ⟨T.w * d, Ideal.mul_mem_right d _ ((mem_maximalIdeal _).mpr hw), by rw [hd, mul_assoc]⟩
  have hAB (i j : V × Exponent N k n) :
      T.w ^ (s - 1) ∣ (B.pairingMap u Q' * B.nearInverse u Av L' -
        c ^ 2 • (1 : Matrix (V × Exponent N k n) (V × Exponent N k n) R)) i j :=
    (pow_dvd_pow T.w (Nat.sub_le s 1)).trans
      (B.pow_dvd_pairingMap_mul_nearInverse_sub u hL' hQ' hAv_pair i j)
  have hQ_le : Q.mulVecLin.range ≤ C_all := by
    rintro _ ⟨v, rfl⟩
    exact (Submodule.mem_iInf _).mpr fun x ↦ hAll (hQ v x)
  have hB_le : (B.nearInverse u Av L').mulVecLin.range ≤ C_all := by
    rintro _ ⟨v, rfl⟩
    refine (Submodule.mem_iInf _).mpr fun x ↦ ?_
    have hslice : LinearMap.funLeft R R (Prod.mk x) ((B.nearInverse u Av L').mulVecLin v) =
        fun β ↦ (B.nearInverse u Av L' *ᵥ v) (x, β) := by
      ext; simp [LinearMap.funLeft_apply]
    rw [Submodule.mem_comap, hslice, B.nearInverse_def, ← mulVec_mulVec,
      Matrix.blockDiagonal_kronecker_mulVec, ← mulVec_mulVec]
    exact hAv_mem _
  have hS_all (v : (H × Ed) × Exponent N k n → R) (hv : T.w ^ (s - 1) • v ∈ C_all) :
      (fun p ↦ residue R (v p)) ∈ S_all :=
    (Submodule.mem_iInf _).mpr fun x ↦ hS (fun β ↦ v (x, β)) (((Submodule.mem_iInf _).mp hv) x)
  -- Apply `exists_finset_card_add_card_le_finrank_and_smul_top_le_sup_span` and bound `#t`.
  obtain ⟨t, ht_card, ht_span⟩ :=
    (B.pairingMap u Q').exists_finset_card_add_card_le_finrank_and_smul_top_le_sup_span
      hL hu hAB hQ_le hB_le hS_all
  refine ⟨t, ?_, ht_span⟩
  have hcount : (Fintype.card V * Fintype.card (Exponent N k n) + t.card : ℝ) ≤
      Fintype.card V * ((parahoricSubgroup (twoBlockLabel (k := k) r) (maximalIdeal W)).index *
        finrank (ResidueField R) S) := by
    rw [finrank_iInf_comap_funLeft_prodMk, hcard, Fintype.card_prod, mul_assoc] at ht_card
    exact_mod_cast ht_card
  linarith [mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg (Fintype.card V))]

/-- **Elementary-divisor colength bound for the composite edge restriction.** Given a covering
pair of edge restrictions and edge-condition data `(C, S, Av)` whose pairing clearing exponent
`c₀` satisfies `c₀ ≤ divisorConstant k n r`, the image of `pairingMap * edgeRestriction` modulo
`p ^ m` has colength dividing `p ^ l` with `l ≤ (3 * divisorConstant + θ * m) * |V| * |Exp|`. -/
theorem exists_colengthDvd_range_pairingMap_mul_edgeRestriction {r s c₀ : ℕ} {θ : ℝ}
    (B : EdgePairing T k n ((T.p : R) ^ c₀)) (hk : 2 * r ≤ k)
    (hw_reg : IsLeftRegular T.w) (hw_nu : ¬IsUnit T.w)
    (hprec : ((T.p : R) ^ c₀) ^ 2 * T.w ∣ T.w ^ (s - 1))
    (hc₀ : (c₀ : ℝ) ≤ T.divisorConstant k n r)
    {C : Submodule R (Exponent N k n → R)}
    {S : Submodule (ResidueField R) (Exponent N k n → ResidueField R)}
    {Av : Matrix (Exponent N k n) (Exponent N k n) R}
    (hAll : T.allEdgesForms k n r ≤ C) (hAv_mem : ∀ x, Av *ᵥ x ∈ C)
    (hAv_pair : ∀ (x y : Exponent N k n → R), y ∈ T.allEdgesForms k n r →
      T.w ^ s ∣ y ⬝ᵥ (diagonal B.weight *ᵥ (Av *ᵥ x)) -
        (T.p : R) ^ c₀ * (y ⬝ᵥ (diagonal B.weight *ᵥ x)))
    (hS : ∀ h : Exponent N k n → R, T.w ^ (s - 1) • h ∈ C →
      (fun β ↦ residue R (h β)) ∈ S)
    (hdim : ((parahoricSubgroup (twoBlockLabel (k := k) r) (maximalIdeal W)).index : ℝ) *
      finrank (ResidueField R) S ≤ (1 + θ) * Fintype.card (Exponent N k n))
    {src src' : H × Ed → V} {g g' : H × Ed → GL (Fin k) W} (u : Ed → GL H R)
    (hcover : ∀ (v : V) (a : GL (Fin k) W), ∃ e, src e = v ∧
      a * (g e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    (hcover' : ∀ (v : V) (a : GL (Fin k) W), ∃ e, src' e = v ∧
      a * (g' e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    (hcard : Fintype.card (H × Ed) =
      Fintype.card V * (parahoricSubgroup (twoBlockLabel (k := k) r) (maximalIdeal W)).index)
    (m : ℕ) :
    ∃ l : ℕ,
      (l : ℝ) ≤ (3 * T.divisorConstant k n r + θ * m) *
        (Fintype.card V * Fintype.card (Exponent N k n)) ∧
      (⊤ : Submodule R (V × Exponent N k n → R)).ColengthDvd
        ((B.pairingMap u (T.edgeRestriction n r src' g') *
          T.edgeRestriction n r src g).mulVecLin.range ⊔ (T.p : R) ^ m • ⊤) ((T.p : R) ^ l) := by
  classical
  -- Factor both edge restrictions through split inclusions onto the origin functions.
  obtain ⟨Q, L, D, hL, hQD, hrange, hdet⟩ :=
    T.exists_originFunctions_factorization_det_dvd_pow_divisorConstant n r src g hk hw_reg hcover
  obtain ⟨Q', L', D', hL', hQD', hrange', hdet'⟩ :=
    T.exists_originFunctions_factorization_det_dvd_pow_divisorConstant n r src' g' hk hw_reg hcover'
  have hQ_all (v : V × Exponent N k n → R) (x : H × Ed) :
      (fun β ↦ (Q *ᵥ v) (x, β)) ∈ T.allEdgesForms k n r :=
    T.apply_mem_allEdgesForms_of_mem_originFunctions n r src g hcover
      (hrange ▸ LinearMap.mem_range_self Q.mulVecLin v) x
  have hQ'_all (i : V × Exponent N k n) (x : H × Ed) :
      (fun β ↦ Q' (x, β) i) ∈ T.allEdgesForms k n r := by
    have hcol : Q'.col i ∈ T.originFunctions n r src' g' :=
      hrange' ▸ Q'.col_mem_range_mulVecLin i
    exact T.apply_mem_allEdgesForms_of_mem_originFunctions n r src' g' hcover' hcol x
  -- Obtain the extra generators `t` for the split inclusions `Q` and `Q'`.
  obtain ⟨t, ht_card, ht_span⟩ :=
    B.exists_finset_smul_top_le_range_pairingMap_mul_sup_span hw_nu hprec hAll hAv_mem hAv_pair
      hS hdim u hL hL' hQ_all hQ'_all hcard
  have hfac : B.pairingMap u (T.edgeRestriction n r src' g') * T.edgeRestriction n r src g =
      D'ᵀ * (B.pairingMap u Q' * Q) * D := by
    rw [hQD, hQD', B.pairingMap_def, B.pairingMap_def, transpose_mul]
    simp only [Matrix.mul_assoc]
  set d := Fintype.card V * ⌊T.divisorConstant k n r * Fintype.card (Exponent N k n)⌋₊
  have hdet_mul : D'.det * D.det ∣ T.w ^ (2 * d) := by
    rw [two_mul, pow_add]; exact mul_dvd_mul hdet' hdet
  have hd_le : (d : ℝ) ≤ T.divisorConstant k n r * Fintype.card (V × Exponent N k n) := by
    rw [Fintype.card_prod]; push_cast [d]
    have hfl := Nat.floor_le (mul_nonneg (T.divisorConstant_nonneg k n r)
      (Nat.cast_nonneg (Fintype.card (Exponent N k n))))
    calc (Fintype.card V : ℝ) * ⌊T.divisorConstant k n r * Fintype.card (Exponent N k n)⌋₊
        ≤ Fintype.card V * (T.divisorConstant k n r * Fintype.card (Exponent N k n)) := by gcongr
      _ = _ := by ring
  have hspan' : (T.p : R) ^ (2 * c₀) • (⊤ : Submodule R (V × Exponent N k n → R)) ≤
      (B.pairingMap u Q' * Q).mulVecLin.range ⊔ span R (t : Set (V × Exponent N k n → R)) := by
    simpa only [pow_mul'] using ht_span
  rw [hfac]
  simpa only [Fintype.card_prod, Nat.cast_mul] using
    T.exists_colengthDvd_edge_mul_of_le_sup_span (B.pairingMap u Q' * Q) D D' m
      hdet_mul hspan' hd_le (by push_cast; linarith) (by simpa [Fintype.card_prod] using ht_card)

end ColengthBound

end EdgePairing

end TauCeti.FrobeniusCycle
