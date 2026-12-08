/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.ArtinSchreier.Lang

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Perfectoid.PreTilt.FrobeniusResidue

/-!
# Unramified period units for continuous `ℚ̄_p`-valued characters

Let `Γ` be a topological group equipped with an open embedding `j : Γ →* Gal(ℚ̄_p / ℚ_p)` and let
`ν : Γ →* ℚ̄_pˣ` be a continuous character that is trivial on inertia near `1`. Using Lang's
equation over `A_inf = W(PreTilt 𝓞_ℂ_[p] p)` (`TauCeti.WittVector.exists_unramified_period`), we
construct a coefficient ring `O : PadicAlgCl.CoeffRing p` (the ring of integers of a finite Galois
extension of `ℚ_p` in `ℚ̄_p`) and a unit `y ∈ (A_inf ⊗[ℤ_p] O)ˣ` such that:

* every Weil pair `(s, k)` (meaning `s⁻¹` is a Frobenius for `p ^ k` on `𝒪[ℚ̄_p]`) satisfies
  `φ ^ k (s • y) = y`, and
* for `g` near `1` in `Γ`, `j g` multiplies `y` by `1 ⊗ ν g⁻¹`.

## Main results

* `TauCeti.PadicAlgCl.exists_root_norm_sub_lt_one`: every `b ∈ ℚ̄_p` with `‖1 - b‖ < 1` has an
  `f`-th root `a ∈ ℚ̄_p` with `‖1 - a‖ < 1` for any `f ≠ 0`.
* `TauCeti.PadicAlgCl.CoeffRing.exists_dvd_pow_sub_of_norm_lt_one`: in a coefficient ring `O`,
  `‖1 - a₀‖ < 1` implies `p ∣ (1 - a₀) ^ e` for some `e`.
* `TauCeti.PadicAlgCl.mem_inertiaGroup_of_fixes_maximalUnramified`: an element of
  `Gal(ℚ̄_p / K)` fixing `K^{ur}` pointwise lies in the inertia group of `𝒪[ℚ̄_p]`.
* `TauCeti.PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius`: lifting
  `maximalUnramifiedFrobenius K (PadicAlgCl p)` gives a Frobenius for `p ^ inertiaDegree ℚ_p K`.
* `TauCeti.PadicAlgCl.exists_nat_pow_inv_mul_mem_of_dense_zpowers`: in a group with an open normal
  finite-index subgroup `U`, any element in the closure of `zpowers a` equals `a ^ k` modulo `U`
  for some `k : ℕ`.
* `TauCeti.PadicAlgCl.exists_nat_pow_mul_fixes_maximalUnramified_of_isOpen`: matching an element of
  `Gal(ℚ̄_p / K)` modulo an open normal subgroup by `φK ^ k * iK` with `iK` fixing `K^{ur}`.
* `TauCeti.PadicAlgCl.exists_finiteNormal_intermediateField_sup`: embeds any finite `L / ℚ_p` into
  a finite normal `MK / K` inside `ℚ̄_p`.
* `TauCeti.PadicAlgCl.exists_isFrob_and_dense_fixingSubgroup`: for a finite extension `K / ℚ_p`
  in `ℚ̄_p`, there is a Frobenius `φ ∈ K.fixingSubgroup` for `p ^ inertiaDegree ℚ_p K` such that
  `{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ I}` is dense in `K.fixingSubgroup`.
* `TauCeti.PadicAlgCl.exists_fixingSubgroup_of_isOpenEmbedding`: shrinks the domain of a continuous
  character trivial on inertia near `1` to `K.fixingSubgroup` for a finite extension `K / ℚ_p`.
* `TauCeti.PadicAlgCl.isFrob_pow`: natural powers of a Frobenius for `q` are Frobenius for `q ^ k`.
* `TauCeti.PadicComplexInt.galoisPreTiltAction`: the `MulSemiringAction` of `Gal(ℚ̄_p / ℚ_p)` on
  `PreTilt 𝓞_ℂ_[p] p`.
* `TauCeti.PadicComplexInt.exists_unramified_period_coeffRing`: specialization of Lang's equation
  to `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_p] O`.
* `TauCeti.PadicComplexInt.exists_thetaTensor_mapTensor`: the specialization map
  `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_p] O →+* ℂ_p` and its Galois action formula.
* `TauCeti.PadicComplexInt.exists_period_of_character`: existence of the coefficient ring `O` and
  unit period `y ∈ A_inf ⊗[ℤ_p] O` for a continuous character `ν : Γ →* ℚ̄_pˣ` trivial on inertia
  near `1`.

## Provenance

Adapted from `New.Period.exists_root_near_one`, `New.Period.exists_isFrob_and_dense`, and
`New.Period.exists_period_of_character` in `src/Lib/PadicHodge/Characters.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.
-/

public section

open Filter Polynomial Topology TensorProduct ValuativeRel
open scoped TensorProduct WittVector

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `‖1 - b‖ < 1` and `f ≠ 0`, then `b ∈ PadicAlgCl p` has an `f`-th root `a` with
`‖1 - a‖ < 1`. -/
theorem exists_root_norm_sub_lt_one {b : PadicAlgCl p} {f : ℕ} (hf : f ≠ 0) (hb : ‖1 - b‖ < 1) :
    ∃ a : PadicAlgCl p, a ^ f = b ∧ ‖1 - a‖ < 1 := by
  by_contra! hfar
  set P : (PadicAlgCl p)[X] := X ^ f - C b
  have hmonic : P.Monic := monic_X_pow_sub_C b hf
  have hprod : P = (P.roots.map fun r ↦ X - C r).prod := by
    simpa [hmonic.leadingCoeff] using
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
  have heval : 1 - b = (P.roots.map fun r ↦ 1 - r).prod := by
    have h1 := congrArg (Polynomial.eval 1) hprod
    simpa [P, Polynomial.eval_multiset_prod, Multiset.map_map] using h1
  have hnorm_ge : ∀ s : Multiset (PadicAlgCl p), (∀ r ∈ s, 1 ≤ ‖1 - r‖) →
      1 ≤ ‖(s.map fun r ↦ 1 - r).prod‖ := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (hs a (Multiset.mem_cons_self a s))
        (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
  have hnorm : 1 ≤ ‖1 - b‖ := by
    rw [heval]
    exact hnorm_ge P.roots fun r hr ↦
      hfar r (sub_eq_zero.mp (by simpa [P] using (mem_roots hmonic.ne_zero).mp hr))
  exact hb.not_ge hnorm

/-- In a coefficient ring `O`, any element `a₀` with `‖1 - a₀‖ < 1` satisfies `p ∣ (1 - a₀) ^ e`
for some `e : ℕ`. -/
theorem CoeffRing.exists_dvd_pow_sub_of_norm_lt_one {O : CoeffRing p} {a₀ : O.val}
    (h : ‖1 - (a₀ : PadicAlgCl p)‖ < 1) : ∃ e : ℕ, (p : O.val) ∣ (1 - a₀) ^ e := by
  have hnotu : ¬IsUnit (1 - a₀) := fun hu ↦
    h.ne (by simpa using CoeffRing.isUnit_iff_norm_eq_one.mp hu)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O.val
  obtain ⟨n, u, hpu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (NeZero.ne (p : O.val)) hϖ
  have hϖ_dvd : ϖ ∣ 1 - a₀ := by
    by_cases h0 : 1 - a₀ = 0
    · simp [h0]
    · obtain ⟨k, u', hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
      cases k with
      | zero => exact absurd (hk ▸ by simp) hnotu
      | succ m => rw [hk, pow_succ]; exact ⟨(u' : O.val) * ϖ ^ m, by ring⟩
  exact ⟨n, by rw [hpu]; exact u.isUnit.mul_left_dvd.mpr (pow_dvd_pow_of_dvd hϖ_dvd n)⟩

/-- An element of `Gal(PadicAlgCl p / K)` that fixes `maximalUnramifiedExtension K (PadicAlgCl p)`
pointwise lies in the inertia group of `𝒪[PadicAlgCl p]`. -/
theorem mem_inertiaGroup_of_fixes_maximalUnramified {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) σ = 1) :
    σ.restrictScalars ℚ_[p] ∈
      (PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  rw [ValuationSubring.mem_inertiaGroup_iff]
  refine ValuationSubring.IsFrob.intro
    (A := PadicAlgCl.integerValuationSubring p) (Γ := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (by
      rw [ValuationSubring.mem_decompositionGroup_iff]
      ext x; simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]) fun x hx ↦ ?_
  have hx_le : ‖x‖ ≤ 1 := PadicAlgCl.mem_integerValuationSubring.mp hx
  rw [PadicAlgCl.mem_nonunits_integerValuationSubring, pow_one]
  by_cases hx_lt : ‖x‖ < 1
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (by simpa only [IsIsometricSMul.norm_smul] using hx_lt) (by rwa [norm_neg]))
  · have hf : inertiaDegree ℚ_[p] K ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
    have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
      rw [TauCeti.natCard_residueField ℚ_[p] K, Padic.natCard_residueField]
    obtain ⟨m, ζ, hm, hζ_one, _, hsub_lt⟩ :=
      exists_rootOfUnity_norm_sub_lt_one hf (hx_le.antisymm (not_lt.mp hx_lt))
    have hζ_mem : ζ ∈ maximalUnramifiedExtension K (PadicAlgCl p) := by
      refine mem_maximalUnramifiedExtension_of_pow_eq_one (K := K) (Ω := PadicAlgCl p)
        (n := Nat.card 𝓀[K] ^ m - 1) ?_ (by rw [hq]; exact hζ_one)
      have hcard_pos : 1 ≤ Nat.card 𝓀[K] ^ m :=
        one_le_pow₀ (by rw [hq]; exact one_le_pow₀ hp.out.one_le)
      have hprime_rc : Nat.Prime (ringChar 𝓀[K]) :=
        (CharP.char_is_prime_or_zero 𝓀[K] (ringChar 𝓀[K])).resolve_right
          (CharP.ringChar_ne_zero_of_finite 𝓀[K])
      have hrc_dvd : ringChar 𝓀[K] ∣ Nat.card 𝓀[K] ^ m := by
        let _ := Fintype.ofFinite 𝓀[K]
        obtain ⟨n, -, hcard⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
        rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
        exact dvd_pow_self _ (mul_ne_zero n.ne_zero hm)
      exact fun hdvd ↦ hprime_rc.not_dvd_one ((Nat.dvd_sub_iff_right hcard_pos hrc_dvd).mp hdvd)
    have hσζ : σ ζ = ζ := by
      simpa [hσ] using (AlgEquiv.restrictNormalHom_apply
        (maximalUnramifiedExtension K (PadicAlgCl p)) σ ⟨ζ, hζ_mem⟩).symm
    have h1 : ‖σ.restrictScalars ℚ_[p] • x - ζ‖ < 1 := by
      have hsub : σ.restrictScalars ℚ_[p] • x - ζ = σ.restrictScalars ℚ_[p] • (x - ζ) := by
        simp [AlgEquiv.smul_def, hσζ]
      rw [hsub, IsIsometricSMul.norm_smul]; exact hsub_lt
    have htri : σ.restrictScalars ℚ_[p] • x - x =
        (σ.restrictScalars ℚ_[p] • x - ζ) + (ζ - x) := by ring
    rw [htri]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rwa [norm_sub_rev]))

/-- Lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` to `Gal(PadicAlgCl p / K)` yields a
Frobenius element for `p ^ inertiaDegree ℚ_[p] K` on `𝒪[PadicAlgCl p]`. -/
theorem isFrob_liftNormal_maximalUnramifiedFrobenius {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] :
    have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
    have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
    (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K)
      (((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)).restrictScalars
        ℚ_[p]) := by
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  set f : ℕ := inertiaDegree ℚ_[p] K
  set φK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  set φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := φK.restrictScalars ℚ_[p]
  have hq : Nat.card 𝓀[K] = p ^ f := by
    rw [TauCeti.natCard_residueField ℚ_[p] K, Padic.natCard_residueField]
  refine ValuationSubring.IsFrob.intro
    (A := PadicAlgCl.integerValuationSubring p) (Γ := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (by
      rw [ValuationSubring.mem_decompositionGroup_iff]
      ext x; simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]) fun x hx ↦ ?_
  have hx_le : ‖x‖ ≤ 1 := PadicAlgCl.mem_integerValuationSubring.mp hx
  rw [PadicAlgCl.mem_nonunits_integerValuationSubring]
  by_cases hx_lt : ‖x‖ < 1
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (by simpa only [IsIsometricSMul.norm_smul] using hx_lt) ?_)
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx_lt (pow_ne_zero _ hp.out.ne_zero)
  · have hf : f ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
    obtain ⟨m, ζ, hm, hζ_one, hζ_norm, hsub_lt⟩ :=
      exists_rootOfUnity_norm_sub_lt_one hf (hx_le.antisymm (not_lt.mp hx_lt))
    have hφζ : φ • ζ = ζ ^ Nat.card 𝓀[K] := by
      simpa [φ, φK, hq] using
        liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one (K := K) (Ω := PadicAlgCl p)
          hm (by rw [hq]; exact hζ_one)
    have h1 : ‖φ • x - φ • ζ‖ < 1 := by
      rw [AlgEquiv.smul_def, AlgEquiv.smul_def, ← map_sub, ← AlgEquiv.smul_def]
      simpa only [IsIsometricSMul.norm_smul] using hsub_lt
    have h2 : ‖ζ ^ Nat.card 𝓀[K] - x ^ Nat.card 𝓀[K]‖ < 1 :=
      (TauCeti.norm_pow_sub_pow_le_norm_sub hζ_norm.le hx_le _).trans_lt (by rwa [norm_sub_rev])
    have htri : φ • x - x ^ p ^ f =
        (φ • x - φ • ζ) + (ζ ^ Nat.card 𝓀[K] - x ^ Nat.card 𝓀[K]) := by rw [← hq, hφζ]; ring
    rw [htri]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

/-- If `U` is an open normal finite-index subgroup of a topological group `G` and
`g ∈ closure (Subgroup.zpowers a)`, then `(a ^ k)⁻¹ * g ∈ U` for some `k : ℕ`. -/
theorem exists_nat_pow_inv_mul_mem_of_dense_zpowers {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {a g : G} {U : Subgroup G} [U.Normal] [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (hg : g ∈ closure (Subgroup.zpowers a : Set G)) :
    ∃ k : ℕ, (a ^ k)⁻¹ * g ∈ U := by
  obtain ⟨_, ⟨u, hu, rfl⟩, ⟨m, hm⟩⟩ := (mem_closure_iff.mp hg) _
    ((Homeomorph.mulLeft g).isOpenMap _ hU) ⟨1, U.one_mem, mul_one _⟩
  set d : ℕ := U.index
  have hd : 0 < d := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  set k : ℕ := (m % (d : ℤ)).toNat
  have : Finite (G ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (G ⧸ U)
  have hd_pow : (QuotientGroup.mk (s := U) a) ^ d = 1 := by
    rw [(by rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] : d = Fintype.card (G ⧸ U))]
    exact pow_card_eq_one
  have hdiv : m = (d : ℤ) * (m / (d : ℤ)) + (k : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]; exact (Int.mul_ediv_add_emod m _).symm
  dsimp only at hm
  have hpow : (QuotientGroup.mk (s := U) a) ^ k = QuotientGroup.mk (s := U) g := by
    rw [← zpow_natCast, (by conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hd_pow,
      one_zpow, one_mul] : (QuotientGroup.mk (s := U) a) ^ (k : ℤ) =
        (QuotientGroup.mk (s := U) a) ^ m), ← QuotientGroup.mk_zpow, hm, QuotientGroup.eq]
    simpa [mul_inv_rev] using U.inv_mem hu
  exact ⟨k, (QuotientGroup.eq (s := U)).mp hpow⟩

/-- Given an element `φK` lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)`, any `gK` in
`Gal(PadicAlgCl p / K)` and any open normal subgroup `H ≤ Gal(PadicAlgCl p / K)` can be matched
modulo `H` by `φK ^ k * iK` with `k : ℕ` and `iK` fixing `K^{ur}` pointwise. -/
theorem exists_nat_pow_mul_fixes_maximalUnramified_of_isOpen {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    {φK gK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hπφ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) φK =
      maximalUnramifiedFrobenius K (PadicAlgCl p))
    (H : Subgroup (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) [H.Normal]
    (hH_open : IsOpen (H : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) :
    ∃ (k : ℕ) (iK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p),
      AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) iK = 1 ∧
      gK⁻¹ * (φK ^ k * iK) ∈ H := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  have : IsGalois K (PadicAlgCl p) := ⟨⟩
  set Kur := maximalUnramifiedExtension K (PadicAlgCl p)
  let π : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Kur ≃ₐ[K] Kur) := AlgEquiv.restrictNormalHom Kur
  have hπ_surj : Function.Surjective π := fun e ↦
    ⟨AlgEquiv.liftNormal (E := PadicAlgCl p) e, by
      ext ⟨x, hx⟩; rw [AlgEquiv.restrictNormalHom_apply]
      exact AlgEquiv.liftNormal_commutes e (PadicAlgCl p) ⟨x, hx⟩⟩
  have : H.FiniteIndex :=
    have := Subgroup.quotient_finite_of_isOpen H hH_open
    Subgroup.finiteIndex_of_finite_quotient
  set Uur : Subgroup (Kur ≃ₐ[K] Kur) := H.map π
  have : Uur.Normal := ⟨fun _ ⟨h, hh, hEq⟩ g ↦ by
    obtain ⟨x, rfl⟩ := hπ_surj g; exact ⟨x * h * x⁻¹, ‹H.Normal›.conj_mem h hh x, by simp [hEq]⟩⟩
  have : Uur.FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (H.index_map_dvd hπ_surj)⟩
  have hUur_open : IsOpen (Uur : Set (Kur ≃ₐ[K] Kur)) := Uur.isOpen_of_isClosed_of_finiteIndex
    (((H.isClosed_of_isOpen hH_open).isCompact.image
      (InfiniteGalois.restrictNormalHom_continuous Kur)).isClosed)
  have hmem_clos : π gK ∈ closure (Subgroup.zpowers (π φK) : Set (Kur ≃ₐ[K] Kur)) := by
    have hdense : (Subgroup.zpowers (π φK)).topologicalClosure = ⊤ := by
      rw [hπφ]; exact topologicalClosure_zpowers_maximalUnramifiedFrobenius
    exact (by rw [hdense]; trivial : π gK ∈ (Subgroup.zpowers (π φK)).topologicalClosure)
  obtain ⟨k, h, hh, hπh⟩ := exists_nat_pow_inv_mul_mem_of_dense_zpowers hUur_open hmem_clos
  refine ⟨k, (φK ^ k)⁻¹ * gK * h⁻¹,
    (by rw [map_mul, map_mul, map_inv, map_inv, map_pow, hπh, mul_inv_cancel] :
      π ((φK ^ k)⁻¹ * gK * h⁻¹) = 1), by simpa [mul_assoc] using H.inv_mem hh⟩

/-- Given finite intermediate fields `K, L` of `PadicAlgCl p / ℚ_[p]`, there exists a finite normal
intermediate field `MK` of `PadicAlgCl p / K` containing `L`. -/
theorem exists_finiteNormal_intermediateField_sup
    (K L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    ∃ MK : IntermediateField K (PadicAlgCl p),
      FiniteDimensional K MK ∧ MK.fixingSubgroup.Normal ∧ ∀ x : L, (x : PadicAlgCl p) ∈ MK := by
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  let b := Module.finBasis ℚ_[p] L
  set S : Set (PadicAlgCl p) := Set.range fun i ↦ (b i : PadicAlgCl p)
  have : Finite S := Set.finite_range _
  let LK : IntermediateField K (PadicAlgCl p) := IntermediateField.adjoin K S
  have : FiniteDimensional K LK := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  refine ⟨IntermediateField.normalClosure K LK (PadicAlgCl p), inferInstance, inferInstance,
    fun x ↦ ?_⟩
  have hx : (x : PadicAlgCl p) = ∑ i, (b.repr x i) • (b i : PadicAlgCl p) := by
    simpa only [map_sum, LinearMap.map_smul, AlgHom.toLinearMap_apply,
      IntermediateField.coe_val] using congrArg L.val.toLinearMap (b.sum_repr x).symm
  rw [hx]
  refine (IntermediateField.normalClosure K LK (PadicAlgCl p)).sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact (IntermediateField.normalClosure K LK (PadicAlgCl p)).mul_mem
    ((IntermediateField.normalClosure K LK (PadicAlgCl p)).algebraMap_mem
      (algebraMap ℚ_[p] K (b.repr x i)))
    (IntermediateField.le_normalClosure LK (IntermediateField.subset_adjoin K S ⟨i, rfl⟩))

/-- For a finite extension `K / ℚ_[p]` inside `PadicAlgCl p`, there is a Frobenius element
`φ ∈ K.fixingSubgroup` for `p ^ inertiaDegree ℚ_[p] K` such that
`{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ inertia}` is dense in `K.fixingSubgroup`. -/
theorem exists_isFrob_and_dense_fixingSubgroup
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    ∃ (f : ℕ) (φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      f ≠ 0 ∧ φ ∈ K.fixingSubgroup ∧
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ f) φ ∧
      (K.fixingSubgroup : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ⊆
        closure {g | ∃ (k : ℕ) (i : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
          i ∈ K.fixingSubgroup ∧
          i ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
            (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ∧
          g = φ ^ k * i} := by
  let _ := algebraicExtensionValuativeRel ℚ_[p] K
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := algebraicExtension_valuativeExtension ℚ_[p] K
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  set φK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  set φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := φK.restrictScalars ℚ_[p]
  have hπφ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) φK =
      maximalUnramifiedFrobenius K (PadicAlgCl p) := by
    ext ⟨x, hx⟩; rw [AlgEquiv.restrictNormalHom_apply]
    exact AlgEquiv.liftNormal_commutes (maximalUnramifiedFrobenius K (PadicAlgCl p)) _ ⟨x, hx⟩
  refine ⟨inertiaDegree ℚ_[p] K, φ, (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne',
    fun x ↦ φK.commutes x, isFrob_liftNormal_maximalUnramifiedFrobenius (K := K), fun g hg ↦ ?_⟩
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨L, hLfin, hLt⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp
    (by simpa [mul_one] using (continuous_const_mul g).continuousAt.preimage_mem_nhds ht)
  have : FiniteDimensional ℚ_[p] L := hLfin
  obtain ⟨MK, hMKfin, hMKnorm, hLMK⟩ := exists_finiteNormal_intermediateField_sup K L
  have : FiniteDimensional K MK := hMKfin
  have : MK.fixingSubgroup.Normal := hMKnorm
  let gK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := (IntermediateField.fixingSubgroupEquiv K) ⟨g, hg⟩
  obtain ⟨k, iK, hiK_ker, hmemH⟩ := exists_nat_pow_mul_fixes_maximalUnramified_of_isOpen
    hπφ MK.fixingSubgroup (IntermediateField.fixingSubgroup_isOpen MK)
  refine ⟨φ ^ k * iK.restrictScalars ℚ_[p], ?_, ⟨k, iK.restrictScalars ℚ_[p], fun x ↦ iK.commutes x,
    mem_inertiaGroup_of_fixes_maximalUnramified hiK_ker, rfl⟩⟩
  have hpow : ∀ n : ℕ, ((φK ^ n).restrictScalars ℚ_[p] : PadicAlgCl p → PadicAlgCl p) =
      (φ ^ n : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n _ => ext y; simp [pow_succ, AlgEquiv.mul_apply, φ]
  have hprod_eq :
      φ ^ k * iK.restrictScalars ℚ_[p] = g * (gK⁻¹ * (φK ^ k * iK)).restrictScalars ℚ_[p] := by
    ext x
    calc (φ ^ k * iK.restrictScalars ℚ_[p]) x
        = (φK ^ k * iK) x := by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hpow k]; rfl
      _ = (gK * (gK⁻¹ * (φK ^ k * iK))) x := by simp
      _ = (g * (gK⁻¹ * (φK ^ k * iK)).restrictScalars ℚ_[p]) x := rfl
  rw [hprod_eq]
  exact hLt (fun x ↦ hmemH ⟨x.val, hLMK x⟩)

/-- For an open embedding `j : Γ →* Gal(ℚ̄_p / ℚ_p)` and a continuous character `ν : Γ →* ℚ̄_pˣ`
trivial on inertia near `1`, there is a finite extension `K / ℚ_p` in `ℚ̄_p` whose fixing subgroup
lies in `Set.range j` and on which `ν` is trivial on inertia and satisfies `‖1 - ν g‖ < 1`. -/
theorem exists_fixingSubgroup_of_isOpenEmbedding
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) :
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      ∀ s ∈ K.fixingSubgroup, s ∈ Set.range j ∧ ∀ g : Γ, j g = s →
        ((PadicAlgCl.integerValuationSubring p).IsFrob
            (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) ∧
          ‖1 - (ν g : PadicAlgCl p)‖ < 1 := by
  have hclose : ∀ᶠ g : Γ in 𝓝 1, ‖1 - (ν g : PadicAlgCl p)‖ < 1 := by
    simpa [dist_eq_norm'] using Metric.continuous_iff'.mp (Units.continuous_val.comp hν) 1 1 one_pos
  have hnhds : Filter.comap j (𝓝 1) = 𝓝 (1 : Γ) := by
    simpa [map_one] using (hj.nhds_eq_comap 1).symm
  have h2 : {g : Γ | ((PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) ∧
      ‖1 - (ν g : PadicAlgCl p)‖ < 1} ∈ Filter.comap j (𝓝 1) := by
    rw [hnhds]; exact hν_inertia.and hclose
  rcases Filter.mem_comap.mp h2 with ⟨V, hV, hVj⟩
  have hmem : {s | s ∈ Set.range j ∧ ∀ g : Γ, j g = s →
      ((PadicAlgCl.integerValuationSubring p).IsFrob
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) ∧
        ‖1 - (ν g : PadicAlgCl p)‖ < 1} ∈ 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
    refine Filter.mem_of_superset (Filter.inter_mem (hj.isOpen_range.mem_nhds ⟨1, map_one j⟩) hV) ?_
    rintro s ⟨hs_range, hsV⟩
    exact ⟨hs_range, fun g hgs ↦ hVj (by simpa [hgs] using hsV)⟩
  obtain ⟨K, hKfin, hKsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp hmem
  exact ⟨K, hKfin, fun s hs ↦ hKsub hs⟩

/-- Natural powers of a Frobenius element for `q` are Frobenius elements for `q ^ k`. -/
theorem isFrob_pow {q : ℕ} {φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hφ : (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) q φ) (k : ℕ) :
    (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (q ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ← ValuationSubring.mem_inertiaGroup_iff]
    exact Subgroup.one_mem _
  | succ k ih => rw [pow_succ, pow_succ]; exact ValuationSubring.IsFrob.mul _ _ ih hφ

end TauCeti.PadicAlgCl

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Galois action of `Gal(PadicAlgCl p / ℚ_[p])` on `PreTilt 𝓞_ℂ_[p] p` via `PreTilt.map`. -/
@[instance_reducible]
noncomputable def galoisPreTiltAction :
    MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (PreTilt 𝓞_ℂ_[p] p) where
  smul s x := PreTilt.map p (galoisEquiv s).toRingHom x
  one_smul x := by
    have h1 : PreTilt.map p
        (galoisEquiv (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).toRingHom x = x := by
      rw [galoisEquiv_one]
      exact DFunLike.congr_fun (PreTilt.map_id p (A := 𝓞_ℂ_[p])) x
    exact h1
  mul_smul s t x := by
    have h2 : PreTilt.map p (galoisEquiv (s * t)).toRingHom x =
        PreTilt.map p (galoisEquiv s).toRingHom (PreTilt.map p (galoisEquiv t).toRingHom x) := by
      rw [galoisEquiv_mul_toRingHom, PreTilt.map_comp]; rfl
    exact h2
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y
  smul_one _ := map_one _
  smul_mul _ x y := map_mul _ x y

/-- Specialization of `TauCeti.WittVector.exists_unramified_period` to
`A_inf = W(PreTilt 𝓞_ℂ_[p] p)` and a coefficient ring `O : PadicAlgCl.CoeffRing p`. -/
theorem exists_unramified_period_coeffRing
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {O : PadicAlgCl.CoeffRing p} (a₀ : O.val) (hnilp : ∃ e : ℕ, (p : O.val) ∣ (1 - a₀) ^ e) :
    ∃ y : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val,
      IsUnit y ∧
      (∀ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ o : O.val,
        TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y =
          (1 ⊗ₜ[ℤ_[p]] o) * y) ∧
      (∀ (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (k : ℕ),
        (PadicAlgCl.integerValuationSubring p).IsFrob
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) s⁻¹ →
        (TauCeti.WittVector.frobeniusTensor p (PreTilt 𝓞_ℂ_[p] p) O.val ^ k)
          (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y) = y ∧
        TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y =
          (1 ⊗ₜ[ℤ_[p]] (a₀ ^ k)) * y) := by
  let _ := galoisPreTiltAction (p := p)
  obtain ⟨y, hy, -, hline, hweil⟩ := TauCeti.WittVector.exists_unramified_period
    (p := p) (k := PreTilt 𝓞_ℂ_[p] p) (T := O.val) a₀ hnilp
    (G := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (PreTilt.residue 𝓞_ℂ_[p] p)
  have htoHom : ∀ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (PreTilt 𝓞_ℂ_[p] p) s =
        PreTilt.map p (galoisEquiv s).toRingHom := fun _ ↦ rfl
  have hint_eq : PadicAlgCl.integerValuationSubring p =
      (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := by
    ext x
    simp only [PadicAlgCl.mem_integerValuationSubring, Valuation.mem_valuationSubring_iff,
      NormedField.valuation_apply]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  refine ⟨y, hy, fun s ↦ ?_, fun s k hs ↦ ?_⟩
  · obtain ⟨o, ho⟩ := hline 0 s
    exact ⟨o, by simpa only [pow_zero, AlgHom.one_apply, htoHom] using ho⟩
  · have hs' : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) s⁻¹ := hint_eq ▸ hs
    simpa only [htoHom] using hweil s k fun x ↦ PreTilt.residue_map_pow_prime_pow (fun b ↦ by
      simpa only [RingEquiv.symm_apply_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe] using galoisEquiv_symm_sub_pow_mem_maximalIdeal hs' (galoisEquiv s b)) x

/-- The ring homomorphism `Θ : W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* ℂ_[p]` induced by Fontaine's
map `θ` and the inclusion `O ⊆ PadicAlgCl p ↪ ℂ_[p]`, together with its Galois action formula. -/
theorem exists_thetaTensor_mapTensor
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) :
    ∃ Θ : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val →+* ℂ_[p],
      (∀ o : O.val, Θ (1 ⊗ₜ[ℤ_[p]] o) = algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p)) ∧
      ∀ (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
        (z : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val),
        Θ (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) z) =
          ∑ x ∈ z.exists_finset.choose,
            s • ((WittVector.fontaineTheta 𝓞_ℂ_[p] p x.fst : 𝓞_ℂ_[p]) : ℂ_[p]) *
              algebraMap (PadicAlgCl p) ℂ_[p] x.snd := by
  let _ : Algebra ℤ_[p] ℂ_[p] :=
    ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let θ_hom : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] ℂ_[p] :=
    { (𝓞_ℂ_[p].subtype.comp (WittVector.fontaineTheta 𝓞_ℂ_[p] p)) with
      commutes' := fun r ↦ by
        have h1 := DFunLike.congr_fun
          (PadicInt.ringHom_eq_of_isHausdorff
            ((WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp
              (algebraMap ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))))
            (PadicComplex.integralCoefficientMap p)) r
        exact (congrArg (fun a : 𝓞_ℂ_[p] ↦ (a : ℂ_[p])) h1).trans
          (PadicComplex.integralCoefficientMap_coe p r) }
  let ιO : O.val →ₐ[ℤ_[p]] ℂ_[p] :=
    { ((algebraMap (PadicAlgCl p) ℂ_[p]).comp O.val.val.toRingHom) with
      commutes' := fun r ↦ by
        simp [RingHom.algebraMap_toAlgebra,
          IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
          ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]] }
  let Θ : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val →ₐ[ℤ_[p]] ℂ_[p] :=
    Algebra.TensorProduct.lift θ_hom ιO (fun _ _ ↦ mul_comm _ _)
  have hθ_apply : ∀ w : WittVector p (PreTilt 𝓞_ℂ_[p] p),
      θ_hom w = (WittVector.fontaineTheta 𝓞_ℂ_[p] p w : ℂ_[p]) := fun _ ↦ rfl
  refine ⟨Θ.toRingHom, fun o ↦ by simp [Θ, ιO], fun s z ↦ ?_⟩
  conv_lhs => rw [z.exists_finset.choose_spec]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [TauCeti.WittVector.mapTensor_tmul]
  have htmul : Θ.toRingHom
      (WittVector.map (PreTilt.map p (galoisEquiv s).toRingHom) x.fst ⊗ₜ[ℤ_[p]] x.snd) =
      θ_hom (WittVector.map (PreTilt.map p (galoisEquiv s).toRingHom) x.fst) * ιO x.snd :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  rw [htmul, hθ_apply, WittVector.theta_natural]
  exact congrArg (· * algebraMap (PadicAlgCl p) ℂ_[p] x.snd)
    (galoisEquiv_apply_coe s (WittVector.fontaineTheta 𝓞_ℂ_[p] p x.fst))

/-- **Existence of an unramified period unit for a continuous character trivial on inertia near
`1`.** Let `Γ` be a topological group with an open embedding `j : Γ →* Gal(ℚ̄_p / ℚ_p)`, and let
`ν : Γ →* ℚ̄_pˣ` be a continuous character such that `ν g = 1` for `g` near `1` with `(j g)⁻¹` in
inertia. Then there exist a coefficient ring `O : PadicAlgCl.CoeffRing p` and a unit
`y : W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O` such that every Weil pair `(s, k)` satisfies
`φ ^ k (s • y) = y`, and for `g` near `1` in `Γ`, `j g` multiplies `y` by `1 ⊗ ν g⁻¹`. -/
theorem exists_period_of_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) :
    ∃ (O : PadicAlgCl.CoeffRing p) (y : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val),
      IsUnit y ∧
      (∀ (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (k : ℕ),
        (PadicAlgCl.integerValuationSubring p).IsFrob
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) s⁻¹ →
        (TauCeti.WittVector.frobeniusTensor p (PreTilt 𝓞_ℂ_[p] p) O.val ^ k)
          (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y) = y) ∧
      ∀ᶠ g : Γ in Filter.comap j (𝓝 1), ∃ o : O.val,
        TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv (j g)).toRingHom) y =
          (1 ⊗ₜ[ℤ_[p]] o) * y ∧ (o : PadicAlgCl p) = (ν g⁻¹ : PadicAlgCl p) := by
  obtain ⟨K, hKfin, hKsub⟩ := PadicAlgCl.exists_fixingSubgroup_of_isOpenEmbedding hj hν hν_inertia
  have : FiniteDimensional ℚ_[p] K := hKfin
  obtain ⟨f, φ, hf, hφK, hφ_frob, hdense⟩ := PadicAlgCl.exists_isFrob_and_dense_fixingSubgroup K
  obtain ⟨γ, hγ⟩ := (hKsub φ hφK).left
  obtain ⟨a, ha_pow, ha_near⟩ :=
    PadicAlgCl.exists_root_norm_sub_lt_one hf ((hKsub φ hφK).right γ hγ).right
  obtain ⟨O, hO⟩ := (PadicAlgCl.CoeffRing.eventually_mem ha_near.le).exists
  let a₀ : O.val := 1 - ⟨1 - a, hO⟩
  have ha₀_coe : (a₀ : PadicAlgCl p) = a := by simp [a₀]
  obtain ⟨y, hy, hline, hweil⟩ := exists_unramified_period_coeffRing a₀
    (PadicAlgCl.CoeffRing.exists_dvd_pow_sub_of_norm_lt_one (by simpa [ha₀_coe] using ha_near))
  obtain ⟨Θ, hΘ_one, hΘ_map⟩ := exists_thetaTensor_mapTensor O
  refine ⟨O, y, hy, fun s k hs ↦ (hweil s k hs).left, Filter.mem_of_superset
    (Filter.preimage_mem_comap ((IntermediateField.fixingSubgroup_isOpen K).mem_nhds
      K.fixingSubgroup.one_mem)) fun g hg ↦ ?_⟩
  obtain ⟨o, ho⟩ := hline (j g); refine ⟨o, ho, ?_⟩
  let S : Set Γ := {u : Γ | Θ (TauCeti.WittVector.mapTensor p O.val
      (PreTilt.map p (galoisEquiv (j u⁻¹)).toRingHom) y) =
    algebraMap (PadicAlgCl p) ℂ_[p] (ν u : PadicAlgCl p) * Θ y}
  have hS_closed : IsClosed S := isClosed_eq
    (by rw [funext fun u : Γ ↦ hΘ_map (j u⁻¹) y]; have : Continuous j := hj.continuous; fun_prop)
    (((UniformSpace.Completion.continuous_coe (PadicAlgCl p)).comp
      (Units.continuous_val.comp hν)).mul continuous_const)
  have hS_frob : ∀ (k : ℕ) (i : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), i ∈ K.fixingSubgroup →
      i ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → φ ^ k * i ∈ j '' S := fun k i hiK hiI ↦ by
    obtain ⟨u, hu⟩ := (hKsub i hiK).left
    refine ⟨γ ^ k * u, ?_, by simp [hγ, hu]⟩
    have hpair : (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ (f * k)) (j (γ ^ k * u)⁻¹)⁻¹ := by
      rw [map_inv, inv_inv, map_mul, map_pow, hγ, hu, pow_mul]
      simpa only [mul_one] using (PadicAlgCl.isFrob_pow hφ_frob k).mul_iff.mpr
        ((ValuationSubring.mem_inertiaGroup_iff _ _).mp hiI)
    have hνu : ν u = 1 := ((hKsub i hiK).right u hu).left (by
      rw [hu, ← ValuationSubring.mem_inertiaGroup_iff]; exact Subgroup.inv_mem _ hiI)
    simp only [S, Set.mem_ofPred_eq, (hweil (j (γ ^ k * u)⁻¹) (f * k) hpair).right, map_mul, hΘ_one]
    simp [ha₀_coe, pow_mul, ha_pow, hνu]
  have happly := hj.isClosed_iff'.mp hS_closed g⁻¹ (closure_mono
    (by rintro _ ⟨k, i, hiK, hiI, rfl⟩; exact hS_frob k i hiK hiI)
    (hdense (by simpa [map_inv] using K.fixingSubgroup.inv_mem hg)))
  simp only [S, Set.mem_ofPred_eq, inv_inv, ho, map_mul, hΘ_one] at happly
  exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective (mul_right_cancel₀ (hy.map Θ).ne_zero happly)

end TauCeti.PadicComplexInt
