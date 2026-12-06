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
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup

import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Galois, Frobenius, and Teichmüller properties of `PadicAlgCl p` over finite `p`-adic fields

For a finite local-field extension `K / ℚ_[p]` embedded in `PadicAlgCl p`, with ramification index
`e = ramificationIndex ℚ_[p] K` and residue degree `f = inertiaDegree ℚ_[p] K`, this file records
the Galois-theoretic and Teichmüller properties of `G_K = Gal(PadicAlgCl p / K)` inside
`G_p = Gal(PadicAlgCl p / ℚ_[p])`:

* **Teichmüller approximation**: every element of `PadicAlgCl p` of norm `1` lies within distance
  `< 1` of a `((p ^ f) ^ m - 1)`-th root of unity for some `m ≠ 0`
  (`exists_rootOfUnity_norm_sub_lt_one`).
* **Unramified fixed points and index**: an automorphism in `G_p` fixing all `(p ^ f - 1)`-th
  roots of unity fixes `unramifiedExtension ℚ_[p] (PadicAlgCl p) f` pointwise
  (`fixes_unramifiedExtension_of_fixes_roots`), and the index of `G_K` in `G_p` equals `e * f`
  (`ramificationIndex_mul_inertiaDegree_eq_index`).
* **Frobenius element in `G_K`**: extending `maximalUnramifiedFrobenius K (PadicAlgCl p)` to
  `PadicAlgCl p` yields a Frobenius element for `p ^ f` on `𝒪[PadicAlgCl p]`
  (`liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one`, `exists_isFrob_inertiaDegree`).
* **Transitivity on `m`-th roots of a uniformizer**: for any field `K` with a discrete valuation
  ring `𝒪[K]` of integers, a uniformizer `π` of `𝒪[K]`, any `m ≠ 0`, and any normal extension
  `Ω / K`, `Gal(Ω / K)` acts transitively on the `m`-th roots of `π` in `Ω`
  (`exists_algEquiv_apply_eq_of_pow_eq_uniformizer`).

## Main results

* `TauCeti.PadicAlgCl.not_dvd_pow_pow_sub_one`: `p ∤ (p ^ f) ^ m - 1` when `f ≠ 0` and `m ≠ 0`.
* `TauCeti.PadicAlgCl.norm_le_one_of_pow_eq_one`: any `n`-th root of unity (`n ≠ 0`) in
  `PadicAlgCl p` has norm at most `1`.
* `TauCeti.PadicAlgCl.exists_rootOfUnity_norm_sub_lt_one`: Teichmüller approximation of elements
  of `PadicAlgCl p` of norm `1` by `((p ^ f) ^ m - 1)`-th roots of unity.
* `TauCeti.PadicAlgCl.fixes_unramifiedExtension_of_fixes_roots`: `g ∈ G_p` fixing all
  `(p ^ f - 1)`-th roots of unity fixes `unramifiedExtension ℚ_[p] (PadicAlgCl p) f` pointwise.
* `TauCeti.PadicAlgCl.isAlgebraic_of_tower`, `TauCeti.PadicAlgCl.normal_of_tower`: algebraicity
  and normality of `PadicAlgCl p` over any intermediate `ℚ_[p]`-algebra `K`.
* `TauCeti.PadicAlgCl.natCard_residueField_eq_pow`: `Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K`.
* `TauCeti.PadicAlgCl.ramificationIndex_mul_inertiaDegree_eq_index`:
  `e * f = (embeddingSubgroup ℚ_[p] K (PadicAlgCl p)).index`.
* `TauCeti.PadicAlgCl.liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one`: a lift of
  `maximalUnramifiedFrobenius K (PadicAlgCl p)` raises every `(q ^ m - 1)`-th root of unity to
  the `q`-th power.
* `TauCeti.PadicAlgCl.exists_isFrob_inertiaDegree`: existence of a Frobenius for `p ^ f` in `G_K`.
* `TauCeti.PadicAlgCl.exists_algEquiv_apply_eq_of_pow_eq_uniformizer`: transitivity of
  `Gal(Ω / K)` on `m`-th roots of a uniformizer of `𝒪[K]` in a normal extension `Ω / K`.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994), §2.
* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §§1–2.
-/

public section

open Ideal IsLocalRing Polynomial ValuativeRel
open scoped IntermediateField _root_.NormedField Valued

namespace TauCeti.PadicAlgCl

section Teichmuller

variable {p : ℕ} [hp : Fact p.Prime]

/-- A prime `p` does not divide `(p ^ f) ^ m - 1` when `f ≠ 0` and `m ≠ 0`. -/
theorem not_dvd_pow_pow_sub_one {f m : ℕ} (hf : f ≠ 0) (hm : m ≠ 0) :
    ¬p ∣ ((p ^ f) ^ m - 1) := fun hdvd ↦
  hp.out.not_dvd_one <| (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ (pow_pos hp.out.pos f))
    (by rw [← pow_mul]; exact dvd_pow_self p (mul_ne_zero hf hm))).mp hdvd

/-- Any `n`-th root of unity (`n ≠ 0`) in `PadicAlgCl p` has norm at most `1`. -/
theorem norm_le_one_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) {ζ : PadicAlgCl p} (hζ : ζ ^ n = 1) :
    ‖ζ‖ ≤ 1 :=
  ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn).mp (by rw [← norm_pow, hζ, norm_one])).le

/-- **Teichmüller approximation in `𝒪[PadicAlgCl p]`.** Given `f ≠ 0` and `x : PadicAlgCl p` with
`‖x‖ = 1`, there exist `m ≠ 0` and a `((p ^ f) ^ m - 1)`-th root of unity `ζ : PadicAlgCl p` with
`‖x - ζ‖ < 1`. -/
theorem exists_rootOfUnity_norm_sub_lt_one {f : ℕ} (hf : f ≠ 0) {x : PadicAlgCl p} (hx : ‖x‖ = 1) :
    ∃ (m : ℕ) (ζ : PadicAlgCl p),
      m ≠ 0 ∧ ζ ^ ((p ^ f) ^ m - 1) = 1 ∧ ‖x - ζ‖ < 1 := by
  let x₀ : Valued.integer (PadicAlgCl p) := ⟨x, by
    rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe]; exact hx.le⟩
  let y : ResidueField (Valued.integer (PadicAlgCl p)) := residue _ x₀
  have hy : y ≠ 0 := fun hy0 ↦ hx.not_lt <| NNReal.coe_lt_coe.mpr <|
    (Valuation.mem_maximalIdeal_iff (PadicAlgCl p) (NormedField.valuation (K := PadicAlgCl p))).mp
      ((IsLocalRing.residue_eq_zero_iff x₀).mp hy0)
  obtain ⟨m, hm, hy_root⟩ :=
    TauCeti.FiniteField.exists_pow_sub_one_eq_one_of_isAlgebraic (p := p) f hy
  have hdiv : ¬p ∣ ((p ^ f) ^ m - 1) := not_dvd_pow_pow_sub_one hf hm
  let ζu : rootsOfUnity ((p ^ f) ^ m - 1) (ResidueField (Valued.integer (PadicAlgCl p))) :=
    ⟨Units.mk0 y hy, by ext; simpa using hy_root⟩
  let ζ : PadicAlgCl p :=
    (((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).symm ζu : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  have hζ_one : ζ ^ ((p ^ f) ^ m - 1) = 1 := by
    have hmem := ((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).symm ζu).property
    rw [mem_rootsOfUnity] at hmem
    simpa only [ζ, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : (PadicAlgCl p)ˣ ↦ (u : PadicAlgCl p)) hmem
  have hζ_le : ‖ζ‖ ≤ 1 :=
    norm_le_one_of_pow_eq_one (n := (p ^ f) ^ m - 1) (fun h0 ↦ hdiv (h0 ▸ dvd_zero p)) hζ_one
  let ζ₀ : Valued.integer (PadicAlgCl p) := ⟨ζ, by
    rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe]; exact hζ_le⟩
  have hres_eq : residue _ ζ₀ = y := by
    have : NeZero ((p ^ f) ^ m - 1) := ⟨fun h0 ↦ hdiv (h0 ▸ dvd_zero p)⟩
    have hval := congrArg (fun u : rootsOfUnity ((p ^ f) ^ m - 1)
      (ResidueField (Valued.integer (PadicAlgCl p))) ↦
        ((u : (ResidueField (Valued.integer (PadicAlgCl p)))ˣ) :
          ResidueField (Valued.integer (PadicAlgCl p))))
      ((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).apply_symm_apply ζu)
    exact (Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq
      (IsLocalRing.isUnit_natCast_iff_not_dvd.mpr
        (by rwa [ringChar.eq (ResidueField (Valued.integer (PadicAlgCl p))) p]))
      ((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).symm ζu) (x := ζ₀) rfl).symm.trans hval
  have hmem : x₀ - ζ₀ ∈ maximalIdeal (Valued.integer (PadicAlgCl p)) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres_eq, sub_self]
  exact ⟨m, ζ, hm, hζ_one, NNReal.coe_lt_coe.mpr
    ((Valuation.mem_maximalIdeal_iff (PadicAlgCl p)
      (NormedField.valuation (K := PadicAlgCl p))).mp hmem)⟩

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

end Teichmuller

section Tower

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- `PadicAlgCl p` is algebraic over any intermediate field `K / ℚ_[p]`. -/
theorem isAlgebraic_of_tower : Algebra.IsAlgebraic K (PadicAlgCl p) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := K) (A := PadicAlgCl p)

/-- `PadicAlgCl p` is normal over any intermediate field `K / ℚ_[p]`. -/
theorem normal_of_tower : Normal K (PadicAlgCl p) :=
  Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)

end Tower

section LocalField

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]

/-- The residue field of a finite local-field extension `K / ℚ_[p]` has cardinality
`p ^ inertiaDegree ℚ_[p] K`. -/
theorem natCard_residueField_eq_pow :
    Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
  rw [natCard_residueField ℚ_[p] K, Padic.natCard_residueField]

variable [Algebra K (PadicAlgCl p)]

/-- A lift of `maximalUnramifiedFrobenius K (PadicAlgCl p)` to `Gal(PadicAlgCl p / K)` raises
every `(Nat.card 𝓀[K] ^ m - 1)`-th root of unity (`m ≠ 0`) to the `Nat.card 𝓀[K]`-th power. -/
theorem liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one
    [Normal K (PadicAlgCl p)]
    {m : ℕ} (hm : m ≠ 0) {ζ : PadicAlgCl p} (hζ : ζ ^ (Nat.card 𝓀[K] ^ m - 1) = 1) :
    ((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)) • ζ =
      ζ ^ Nat.card 𝓀[K] := by
  have : Module.Finite ℚ_[p] K := finite_of_valuativeExtension ℚ_[p] K
  let _ : FinitePadicExtension K p := FinitePadicExtension.ofInstances K p
  have hchar : ringChar 𝓀[K] = p :=
    @ringChar.eq 𝓀[K] _ p (TauCeti.charP_residueField (K := K) (p := p))
  have hdiv : ¬ringChar 𝓀[K] ∣ (Nat.card 𝓀[K] ^ m - 1) := by
    rw [hchar, natCard_residueField_eq_pow (p := p)]
    exact not_dvd_pow_pow_sub_one (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' hm
  have hζ_mem : ζ ∈ maximalUnramifiedExtension K (PadicAlgCl p) :=
    mem_maximalUnramifiedExtension_of_pow_eq_one (K := K) hdiv hζ
  have hζ_pow : (⟨ζ, hζ_mem⟩ : maximalUnramifiedExtension K (PadicAlgCl p)) ^ Nat.card 𝓀[K] ^ m =
      ⟨ζ, hζ_mem⟩ := Subtype.ext <| by
    rw [IntermediateField.coe_pow, ← Nat.sub_add_cancel (Nat.one_le_pow _ _ Nat.card_pos),
      pow_succ, hζ, one_mul]
  have hlift_eq :
      ((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)) ζ =
        ((maximalUnramifiedFrobenius K (PadicAlgCl p)) ⟨ζ, hζ_mem⟩ : PadicAlgCl p) :=
    AlgEquiv.liftNormal_commutes
      (maximalUnramifiedFrobenius K (PadicAlgCl p)) (PadicAlgCl p) ⟨ζ, hζ_mem⟩
  rw [AlgEquiv.smul_def, hlift_eq]
  exact congrArg Subtype.val (maximalUnramifiedFrobenius_apply_of_pow_natCard_pow_eq_self
    (K := K) (Ω := PadicAlgCl p) hm hζ_pow)

variable [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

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
  have := isAlgebraic_of_tower (p := p) K
  have := normal_of_tower (p := p) K
  let g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  refine ⟨g, ValuationSubring.IsFrob.intro
    (A := PadicAlgCl.integerValuationSubring p) (Γ := PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (by
      rw [ValuationSubring.mem_decompositionGroup_iff]
      ext x; simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]) fun x hx ↦ ?_⟩
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := natCard_residueField_eq_pow
  have hx_le : ‖x‖ ≤ 1 := PadicAlgCl.mem_integerValuationSubring.mp hx
  rw [PadicAlgCl.mem_nonunits_integerValuationSubring]
  by_cases hx_lt : ‖x‖ < 1
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (by simpa only [IsIsometricSMul.norm_smul] using hx_lt)
      (by
        rw [norm_neg, norm_pow]
        exact pow_lt_one₀ (norm_nonneg x) hx_lt (pow_ne_zero _ hp.out.ne_zero)))
  · obtain ⟨m, ζ, hm, hζ_one, hsub_lt⟩ := exists_rootOfUnity_norm_sub_lt_one
      (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' (hx_le.antisymm (not_lt.mp hx_lt))
    have hζ_one' : ζ ^ (Nat.card 𝓀[K] ^ m - 1) = 1 := by rwa [hq]
    have hgζ : g • ζ = ζ ^ Nat.card 𝓀[K] :=
      liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one hm hζ_one'
    have hζ_le : ‖ζ‖ ≤ 1 := norm_le_one_of_pow_eq_one
      (fun h0 ↦ not_dvd_pow_pow_sub_one (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' hm
        (h0 ▸ dvd_zero p)) hζ_one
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

section Transitivity

/-- **Transitivity on `m`-th roots of a uniformizer.** For a field `K` with discrete valuation
ring of integers `𝒪[K]`, a uniformizer `π` of `𝒪[K]`, any `m ≠ 0`, and any normal extension
`Ω / K`, `Gal(Ω / K)` acts transitively on the `m`-th roots of `π` in `Ω`. -/
theorem exists_algEquiv_apply_eq_of_pow_eq_uniformizer {K Ω : Type*} [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {π : 𝒪[K]} (hπ : Irreducible π) {m : ℕ} (hm : m ≠ 0)
    {x y : Ω} (hx : x ^ m = algebraMap K Ω (π : K)) (hy : y ^ m = algebraMap K Ω (π : K)) :
    ∃ g : Ω ≃ₐ[K] Ω, g x = y := by
  have hirr : Irreducible (X ^ m - C (π : K) : K[X]) :=
    TauCeti.X_pow_sub_C_irreducible_of_irreducible hπ hm
  have hmon : (X ^ m - C (π : K) : K[X]).Monic := Polynomial.monic_X_pow_sub_C (π : K) hm
  have hmin : minpoly K x = minpoly K y := by
    rw [← minpoly.eq_of_irreducible_of_monic hirr
        (by simp only [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self]) hmon,
      ← minpoly.eq_of_irreducible_of_monic hirr
        (by simp only [map_sub, map_pow, aeval_X, aeval_C, hy, sub_self]) hmon]
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) Ω).mp hmin.symm
  exact ⟨g, hg⟩

end Transitivity

end TauCeti.PadicAlgCl
