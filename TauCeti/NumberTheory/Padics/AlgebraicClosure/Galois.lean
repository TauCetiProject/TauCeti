/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup

import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity

/-!
# Frobenius elements in `Gal(PadicAlgCl p / K)` over finite `p`-adic fields

For a finite local-field extension `K / ℚ_[p]` embedded in `PadicAlgCl p` with residue degree
`f = inertiaDegree ℚ_[p] K`, lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` yields a
Frobenius element `g ∈ Gal(PadicAlgCl p / K)` for `p ^ f` on `𝒪[PadicAlgCl p]`
(`TauCeti.PadicAlgCl.exists_isFrob_inertiaDegree`).
-/

public section

open ValuativeRel

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Frobenius element for `p ^ f` in `G_K`.** There exists `g ∈ Gal(PadicAlgCl p / K)` that
is a Frobenius element for `p ^ inertiaDegree ℚ_[p] K` on `𝒪[PadicAlgCl p]`. -/
theorem exists_isFrob_inertiaDegree :
    ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K) g := by
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  let g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  refine ⟨g, ValuationSubring.IsFrob.intro
    (A := PadicAlgCl.integerValuationSubring p) (Γ := PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (by
      rw [ValuationSubring.mem_decompositionGroup_iff]
      ext x; simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]) fun x hx ↦ ?_⟩
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K :=
    Padic.natCard_residueField_eq_pow_inertiaDegree
  have hx_le : ‖x‖ ≤ 1 := PadicAlgCl.mem_integerValuationSubring.mp hx
  rw [PadicAlgCl.mem_nonunits_integerValuationSubring]
  by_cases hx_lt : ‖x‖ < 1
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (by simpa only [IsIsometricSMul.norm_smul] using hx_lt)
      (by
        rw [norm_neg, norm_pow]
        exact pow_lt_one₀ (norm_nonneg x) hx_lt (pow_ne_zero _ hp.out.ne_zero)))
  · have hf : inertiaDegree ℚ_[p] K ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
    obtain ⟨m, ζ, hm, hζ_one, hsub_lt⟩ :=
      exists_rootOfUnity_norm_sub_lt_one hf (hx_le.antisymm (not_lt.mp hx_lt))
    have hζ_one' : ζ ^ (Nat.card 𝓀[K] ^ m - 1) = 1 := by rwa [hq]
    have hgζ : g • ζ = ζ ^ Nat.card 𝓀[K] :=
      liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one hm hζ_one'
    have hne0 : (p ^ inertiaDegree ℚ_[p] K) ^ m - 1 ≠ 0 := by
      rw [← pow_mul]; exact hp.out.pow_sub_one_ne_zero (mul_ne_zero hf hm)
    have hζ_le : ‖ζ‖ ≤ 1 :=
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hne0, hζ_one⟩).norm_eq_one.le
    have hgx_sub : ‖g • x - g • ζ‖ < 1 := by
      rw [AlgEquiv.smul_def, AlgEquiv.smul_def, ← map_sub, ← AlgEquiv.smul_def]
      simpa only [IsIsometricSMul.norm_smul] using hsub_lt
    have hpow_sub : ‖ζ ^ Nat.card 𝓀[K] - x ^ Nat.card 𝓀[K]‖ < 1 :=
      (TauCeti.norm_pow_sub_pow_le_norm_sub hζ_le hx_le _).trans_lt (by rwa [norm_sub_rev])
    have htri : g • x - x ^ Nat.card 𝓀[K] =
        (g • x - g • ζ) + (ζ ^ Nat.card 𝓀[K] - x ^ Nat.card 𝓀[K]) := by rw [hgζ]; ring
    rw [← hq, htri]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hgx_sub hpow_sub)

end TauCeti.PadicAlgCl
