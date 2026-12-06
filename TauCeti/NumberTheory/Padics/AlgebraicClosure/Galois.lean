/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup

import TauCeti.Analysis.Normed.Field.RootsOfUnity
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity

/-!
# Galois and Frobenius properties of `PadicAlgCl p` over finite `p`-adic fields

For a finite local-field extension `K / ℚ_[p]` embedded in `PadicAlgCl p`, with ramification index
`e = ramificationIndex ℚ_[p] K` and residue degree `f = inertiaDegree ℚ_[p] K`, this file records
the Galois-theoretic properties of `G_K = Gal(PadicAlgCl p / K)` inside
`G_p = Gal(PadicAlgCl p / ℚ_[p])`:

* **Unramified fixed points**: any `g ∈ G_p` fixing all `(p ^ f - 1)`-th roots of unity in
  `PadicAlgCl p` fixes `unramifiedExtension ℚ_[p] (PadicAlgCl p) f` pointwise
  (`fixes_unramifiedExtension_of_fixes_roots`).
* **Index identity**: `e * f = (TauCeti.embeddingSubgroup ℚ_[p] K (PadicAlgCl p)).index`
  (`ramificationIndex_mul_inertiaDegree_eq_index`).
* **Frobenius element**: lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` gives a Frobenius
  element `g ∈ G_K` for `p ^ f` on `𝒪[PadicAlgCl p]` (`exists_isFrob_inertiaDegree`).

## Main results

* `TauCeti.PadicAlgCl.fixes_unramifiedExtension_of_fixes_roots`: `g ∈ G_p` fixing all
  `(p ^ f - 1)`-th roots of unity fixes `unramifiedExtension ℚ_[p] (PadicAlgCl p) f` pointwise.
* `TauCeti.PadicAlgCl.ramificationIndex_mul_inertiaDegree_eq_index`:
  `e * f = (TauCeti.embeddingSubgroup ℚ_[p] K (PadicAlgCl p)).index`.
* `TauCeti.PadicAlgCl.exists_isFrob_inertiaDegree`: existence of `g ∈ G_K` with
  `(PadicAlgCl.integerValuationSubring p).IsFrob _ (p ^ inertiaDegree ℚ_[p] K) g`.
-/

public section

open ValuativeRel

namespace TauCeti.PadicAlgCl

section Unramified

variable {p : ℕ} [Fact p.Prime]

/-- An automorphism `g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixing all `(p ^ f - 1)`-th roots of unity in
`PadicAlgCl p` fixes `unramifiedExtension ℚ_[p] (PadicAlgCl p) f` pointwise. -/
theorem fixes_unramifiedExtension_of_fixes_roots {f : ℕ} (hf : f ≠ 0)
    {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hζ : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ)
    {y : PadicAlgCl p} (hy : y ∈ unramifiedExtension ℚ_[p] (PadicAlgCl p) f) : g y = y := by
  have hsub : unramifiedExtension ℚ_[p] (PadicAlgCl p) f ≤
      IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [unramifiedExtension_eq_adjoin_setOf_pow_eq_one hf, Padic.natCard_residueField,
      IntermediateField.adjoin_le_iff]
    intro ζ hζ'
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    exact fun σ hσ ↦
      Subgroup.zpowers_le (H := MulAction.stabilizer (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ζ) |>.mpr
        (hζ ζ hζ') hσ
  exact (IntermediateField.mem_fixedField_iff (Subgroup.zpowers g) _).mp (hsub hy) g
    (Subgroup.mem_zpowers g)

end Unramified

section LocalField

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Index identity `e * f = [G_p : G_K]`.** The product of the ramification index and residue
degree of `K / ℚ_[p]` equals the index of `embeddingSubgroup ℚ_[p] K (PadicAlgCl p)` in `G_p`. -/
theorem ramificationIndex_mul_inertiaDegree_eq_index :
    ramificationIndex ℚ_[p] K * inertiaDegree ℚ_[p] K =
      (TauCeti.embeddingSubgroup ℚ_[p] K (PadicAlgCl p)).index := by
  rw [ramificationIndex_mul_inertiaDegree, TauCeti.index_embeddingSubgroup]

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
    have hne0 : (p ^ inertiaDegree ℚ_[p] K) ^ m - 1 ≠ 0 := fun h0 ↦
      hp.out.not_dvd_pow_sub_one (mul_ne_zero hf hm) (by rw [pow_mul, h0]; exact dvd_zero p)
    have hζ_le : ‖ζ‖ ≤ 1 := (TauCeti.norm_eq_one_of_pow_eq_one hne0 hζ_one).le
    have hgx_sub : ‖g • x - g • ζ‖ < 1 := by
      rw [AlgEquiv.smul_def, AlgEquiv.smul_def, ← map_sub, ← AlgEquiv.smul_def]
      simpa only [IsIsometricSMul.norm_smul] using hsub_lt
    have hpow_sub : ‖ζ ^ Nat.card 𝓀[K] - x ^ Nat.card 𝓀[K]‖ < 1 :=
      (TauCeti.norm_pow_sub_pow_le_norm_sub hζ_le hx_le _).trans_lt (by rwa [norm_sub_rev])
    have htri : g • x - x ^ Nat.card 𝓀[K] =
        (g • x - g • ζ) + (ζ ^ Nat.card 𝓀[K] - x ^ Nat.card 𝓀[K]) := by rw [hgζ]; ring
    rw [← hq, htri]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hgx_sub hpow_sub)

end LocalField

end TauCeti.PadicAlgCl
