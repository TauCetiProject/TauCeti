/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.Henselian.Lifting
import TauCeti.RingTheory.Idempotents.Combination
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant

/-!
# Mayer–Vietoris descent and Kummer surjectivity for two charts of a line

For commutative rings `A → B, C → D` with `D = B[1 / t] = C[1 / s]`, `t * s = 1` in `D`, and `D`
integral over `A[t, s]`, together with an ideal `I` of `A` such that every element of an extension
`I.map ψ` is divisible by `ψ i` for some `i ∈ I` (and, for clopen descent, such that `A` surjects
onto the fibre product `B ×_D C`), this file proves the commutative algebra behind Mayer–Vietoris
exactness of locally constant `ZMod ℓ`-valued functions on spectra modulo `I`:

* `TauCeti.exists_eq_basicOpen_of_isClopen_of_preimage_eq`: when `A` surjects onto `B ×_D C`,
  `D` is integral over `A[t, s]` with `t * s = 1`, and `I` satisfies the extension-divisibility
  property, compatible clopens of `Spec (B / J)` and `Spec (C / L)` descend to a basic open of a
  single element of `A`.
* `TauCeti.exists_eq_locallyConstant_sub_of_lineChart`: when `A`, `D` are domains, `A`, `B`, `C`
  are absolutely integrally closed, `ℓ` is a prime invertible in `A`, `I` satisfies the
  extension-divisibility property, and either `A` is local or some `a : A` satisfies
  `a * (1 - t) = 1` in `B`, `(a - 1) * (s - 1) = 1` in `C`, `B = A[1/a]`, and either
  `a * (a - 1) ∈ I` or every `r ∈ I` admits `ε` with `ε + r * ε ^ 2 = 1`, every locally constant
  `ZMod ℓ`-valued function on `Spec (D / K)` is a difference of pullbacks from `Spec (B / J)` and
  `Spec (C / L)`.

## Provenance

Adapted from `New.Variety.exists_eq_basicOpen_of_isClopen_of_preimage_eq` and
`New.Variety.exists_eq_locConstSpec_map_sub_map` in
`src/Lib/Cohomology/ProperBaseChange/LineCharts.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `TauCeti.IsAbsolutelyIntegrallyClosed`, `TauCeti.HenselianLocalRing.exists_aeval_eq`, and
`PrimeSpectrum.fiberIdempotent`.
-/

public section

open scoped Pointwise
open Algebra Filter Ideal.Quotient IsLocalization _root_.IsLocalRing IsScalarTower MvPolynomial
  PrimeSpectrum Set Submodule

namespace TauCeti

section LineCharts

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
  [IsScalarTower A B D] [IsScalarTower A C D] (I : Ideal A) (t : B) (s : C)
  [IsLocalization.Away t D] [IsLocalization.Away s D]

private theorem eventually_mem_span_closure {κ : Type*} (f : κ → D) (z : D)
    (hz : z ∈ span A (range f)) :
    ∀ᶠ (T : Finset κ) (S : Finset A) in atTop,
      z ∈ span (Subring.closure (S : Set A)) (f '' T) := by
  classical
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  filter_upwards [mem_atTop a.support] with T hT
  filter_upwards [mem_atTop (a.support.image a)] with S hS
  refine sum_mem fun i hi ↦ ?_
  have h_coeff : a i ∈ Subring.closure (S : Set A) :=
    Subring.subset_closure (hS (Finset.mem_image_of_mem a hi))
  exact smul_mem _ (⟨a i, h_coeff⟩ : Subring.closure (S : Set A)) (subset_span ⟨i, hT hi, rfl⟩)

private theorem eventually_zpow_mul_mem_range (τ : Dˣ) (hτ : algebraMap B D t = τ) (x : D) :
    ∀ᶠ j : ℤ in atTop, IsLocalization.IsInteger B (((τ ^ j : Dˣ) : D) * x) := by
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : B), x * algebraMap B D t ^ n = algebraMap B D a :=
    IsLocalization.Away.surj t x
  filter_upwards [mem_atTop (n : ℤ)] with j hj
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (n : ℤ) + m = j := Int.le.dest hj
  refine ⟨a * t ^ m, ?_⟩
  simp only [map_mul, map_pow, hτ, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [← ha, hτ]
  ring

private theorem mem_span_range_zpowers_of_mem_adjoin (τ : Dˣ) {x : D}
    (hx : x ∈ Algebra.adjoin A {(τ : D), ((τ⁻¹ : Dˣ) : D)}) :
    x ∈ span A (range ((Units.coeHom D).comp (zpowersHom Dˣ τ))) := by
  let F : Multiplicative ℤ →* D := (Units.coeHom D).comp (zpowersHom Dˣ τ)
  have h_pair : {(τ : D), ((τ⁻¹ : Dˣ) : D)} ⊆ (MonoidHom.mrange F : Set D) :=
    pair_subset ⟨.ofAdd 1, pow_one _⟩ ⟨.ofAdd (-1), pow_one _⟩
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  exact span_mono ((MonoidHom.mrange F).closure_le.mpr h_pair) hx

private theorem exists_finset_subset_span_of_isIntegral (L : Subalgebra A D)
    (hD : ∀ x : D, IsIntegral L x) (G : Set D) [Finite G] :
    ∃ S : Finset D, insert 1 G ∪ (S : Set D) * (S : Set D) ⊆ ↑(span L (S : Set D)) := by
  classical
  obtain ⟨S, hS⟩ : (Algebra.adjoin L G).toSubmodule.FG :=
    _root_.fg_adjoin_of_finite G.toFinite fun g _ ↦ hD g
  refine ⟨S, ?_⟩
  have hS_sub : (S : Set D) ⊆ (Algebra.adjoin L G).toSubmodule := by
    rw [← hS]
    exact subset_span
  rw [hS]
  refine union_subset (insert_subset (Algebra.adjoin L G).one_mem Algebra.subset_adjoin) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (Algebra.adjoin L G).mul_mem (hS_sub ha) (hS_sub hb)

private theorem exists_pow_le_of_mul_le {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    (M : ℤ → ℤ → Submodule S R) (k : ℤ) (h_one : (1 : R) ∈ M (-k) k)
    (h_mul : ∀ a b c d : ℤ, M a b * M c d ≤ M (a + c + -k) (b + d + k)) (n : ℕ) :
    ∃ i j : ℤ, M (-k) k ^ n ≤ M i j := by
  induction n with
  | zero => exact ⟨-k, k, Submodule.one_le.mpr h_one⟩
  | succ n ih =>
    obtain ⟨i, j, h_le⟩ := ih
    exact ⟨i + -k + -k, j + k + k, by
      calc M (-k) k ^ (n + 1) = M (-k) k ^ n * M (-k) k := pow_succ _ n
        _ ≤ M i j * M (-k) k := mul_le_mul_left h_le _
        _ ≤ M (i + -k + -k) (j + k + k) := h_mul i j (-k) k⟩

omit [Algebra B D] [Algebra C D] [IsScalarTower A B D] [IsScalarTower A C D] in
private theorem exists_pow_smul_mem_range_of_pow_succ_smul_mem_range (R : Subring A)
    (F : Submodule R D) [IsNoetherian R F] (φ : B × C →ₗ[A] D) (ϖ : A) :
    ∃ k : ℕ, ∀ z : F, ϖ ^ (k + 1) • z.val ∈ φ.range.restrictScalars R →
      ϖ ^ k • z.val ∈ φ.range.restrictScalars R := by
  let chain (m : ℕ) : Submodule R F := (φ.range.restrictScalars R).comap (ϖ ^ m • F.subtype)
  obtain ⟨k, h_not_lt⟩ : ∃ k : ℕ, ¬chain (k + 1) > chain k := WellFounded.not_rel_apply_succ chain
  have h_mono : chain k ≤ chain (k + 1) := by
    rintro z ⟨v, hv⟩
    exact ⟨ϖ • v, by simp [hv, pow_succ', mul_smul]⟩
  exact ⟨k, not_lt_iff_le_imp_ge.mp h_not_lt h_mono⟩

private theorem Icc_subset_Icc_union_Icc_union_Icc (i j k : ℤ) :
    Icc i j ⊆ Icc k j ∪ Icc i (-k) ∪ Icc (-k) k := by
  intro x hx
  by_cases h1 : k ≤ x
  · exact Or.inl (Or.inl ⟨h1, hx.2⟩)
  · by_cases h2 : x ≤ -k
    · exact Or.inl (Or.inr ⟨hx.1, h2⟩)
    · exact Or.inr ⟨le_of_not_ge h2, le_of_not_ge h1⟩

/-- Eventually in `k : ℤ`, a finite family of elements in `span A (range T)` has all Laurent
coefficients supported in `[-k, k]` over a finitely generated subring of `A`. -/
private theorem eventually_mem_span_Icc {ι : Type*} [Finite ι] (T : ℤ → D) (f : ι → D)
    (hf : ∀ i : ι, f i ∈ span A (range T)) :
    ∀ᶠ k : ℤ in atTop, ∀ i : ι, ∀ᶠ U : Finset A in atTop,
      f i ∈ span (Subring.closure (U : Set A)) (T '' Finset.Icc (-k) k) := by
  have hall := eventually_all.mpr fun i : ι ↦ eventually_mem_span_closure T (f i) (hf i)
  rw [Filter.eventually_atTop] at hall ⊢
  obtain ⟨E, hE⟩ := hall
  refine ⟨((E.sup Int.natAbs : ℕ) : ℤ), fun k hk ↦ ?_⟩
  have hEsub : E ⊆ Finset.Icc (-k) k := fun z hz ↦ by
    rw [Finset.mem_Icc]
    have habs : (z.natAbs : ℤ) ≤ k :=
      (Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs) hz)).trans hk
    rw [Int.natCast_natAbs] at habs
    exact abs_le.mp habs
  exact hE (Finset.Icc (-k) k) hEsub

/-- Multiplication of Laurent-interval submodules `M a b = span R (T '' Icc a b * S)` shifts the
interval bounds by `(-k, k)` whenever `S * S ⊆ M (-k) k`. -/
private theorem mul_span_Icc_le {R : Subring A} (T : ℤ → D)
    (hT : ∀ u v : Set ℤ, T '' u * T '' v ⊆ T '' (u + v)) (S : Set D) (k : ℤ)
    (h_SS : S * S ⊆ span R (T '' Icc (-k) k * S)) (a b c d : ℤ) :
    span R (T '' Icc a b * S) * span R (T '' Icc c d * S) ≤
      span R (T '' Icc (a + c + -k) (b + d + k) * S) := by
  calc span R (T '' Icc a b * S) * span R (T '' Icc c d * S)
      = span R (T '' Icc a b * T '' Icc c d * (S * S)) := by
        rw [Submodule.span_mul_span, mul_mul_mul_comm]
    _ ≤ span R (T '' Icc a b * T '' Icc c d) * span R (T '' Icc (-k) k * S) := by
        rw [← Submodule.span_mul_span]
        exact mul_le_mul_right (Submodule.span_le.mpr h_SS) _
    _ = span R (T '' Icc a b * T '' Icc c d * (T '' Icc (-k) k * S)) := by
        rw [Submodule.span_mul_span]
    _ ≤ span R (T '' Icc (a + c + -k) (b + d + k) * S) := by
        refine Submodule.span_mono ?_
        rw [← mul_assoc]
        refine Set.mul_subset_mul_right ?_
        calc T '' Icc a b * T '' Icc c d * T '' Icc (-k) k
            ⊆ T '' (Icc a b + Icc c d) * T '' Icc (-k) k :=
              Set.mul_subset_mul_right (hT _ _)
          _ ⊆ T '' (Icc a b + Icc c d + Icc (-k) k) := hT _ _
          _ ⊆ T '' Icc (a + c + -k) (b + d + k) :=
              Set.image_mono ((Set.add_subset_add_right (Set.Icc_add_Icc_subset a b c d)).trans
                (Set.Icc_add_Icc_subset (a + c) (b + d) (-k) k))

/-- Build a finitely generated Noetherian subring `R ≤ A` and a finite `R`-submodule `Y ⊆ D`
containing `insert 1 G` such that every power `Y ^ n` sits inside a finitely generated `R`-module
`M ≤ P ⊔ Q ⊔ Y` with `P ≤ B`, `Q ≤ C`, and `P * Q ≤ M`. -/
private theorem exists_isNoetherian_pow_le_fg (hts : algebraMap B D t * algebraMap C D s = 1)
    (hD : ∀ x : D, IsIntegral (Algebra.adjoin A {algebraMap B D t, algebraMap C D s}) x)
    (G : Set D) [Finite G] :
    ∃ (R : Subring A) (Y : Submodule R D),
      insert 1 G ⊆ Y ∧
      IsNoetherian R Y ∧
      ∀ n : ℕ, ∃ P : Submodule R D, P ≤ (IsScalarTower.toAlgHom R B D).toLinearMap.range ∧
        ∃ Q : Submodule R D, Q ≤ (IsScalarTower.toAlgHom R C D).toLinearMap.range ∧
        ∃ M : Submodule R D, M ∈ Icc (Y ^ n) (P ⊔ Q ⊔ Y) ∧
        M.FG ∧
        P * Q ≤ M := by
  classical
  let τ : Dˣ := Units.mkOfMulEqOne (algebraMap B D t) (algebraMap C D s) hts
  let F : Multiplicative ℤ →* D := (Units.coeHom D).comp (zpowersHom Dˣ τ)
  let T : ℤ → D := F
  let L : Subalgebra A D := Algebra.adjoin A {algebraMap B D t, algebraMap C D s}
  -- Choose a finite `L`-spanning set `S` for `insert 1 G ∪ S * S` and Laurent-expand the relations.
  obtain ⟨S, h_gen⟩ := exists_finset_subset_span_of_isIntegral L hD G
  let X : Set D := insert 1 G ∪ (S : Set D) * (S : Set D)
  choose r hr using fun x : X ↦ Submodule.mem_span_finset'.mp (h_gen x.prop)
  have h_ends : ∀ᶠ k : ℤ in atTop, ∀ j ≥ k, ∀ x ∈ S,
      IsLocalization.IsInteger B (((τ ^ j : Dˣ) : D) * x) ∧
      IsLocalization.IsInteger C (((τ⁻¹ ^ j : Dˣ) : D) * x) :=
    eventually_forall_ge_atTop.mpr (S.eventually_all.mpr fun x _ ↦
      (eventually_zpow_mul_mem_range t τ rfl x).and (eventually_zpow_mul_mem_range s τ⁻¹ rfl x))
  have h_coeff := eventually_mem_span_Icc (A := A) T (fun p : X × S ↦ (r p.1 p.2 : D))
    fun p ↦ mem_span_range_zpowers_of_mem_adjoin τ (r p.1 p.2).prop
  obtain ⟨k, h_end, h_mid⟩ := (h_ends.and h_coeff).exists
  obtain ⟨U, hU⟩ := (eventually_all.mpr h_mid).exists
  -- Define `R = ℤ[U]` and the Laurent-interval submodules `M a b = span R (T '' Icc a b * S)`.
  let R : Subring A := Subring.closure (U : Set A)
  let M (a b : ℤ) : Submodule R D := span R (T '' Icc a b * (S : Set D))
  have hY : X ⊆ M (-k) k := fun x hx ↦ by
    have h_sum : ∑ g : S, (r ⟨x, hx⟩ g : D) * g ∈
        span R (T '' Icc (-k) k) * span R (S : Set D) :=
      sum_mem fun g _ ↦ Submodule.mul_mem_mul (by simpa using hU (⟨x, hx⟩, g)) (subset_span g.prop)
    rwa [show ∑ g : S, (r ⟨x, hx⟩ g : D) * g = x from hr ⟨x, hx⟩, Submodule.span_mul_span] at h_sum
  have h_mul := mul_span_Icc_le T (fun _ _ ↦ (Set.image_mul F).ge) (S : Set D) k
    (subset_union_right.trans hY)
  have : IsNoetherianRing R := is_noetherian_subring_closure _ U.finite_toSet
  refine ⟨R, M (-k) k, subset_union_left.trans hY, isNoetherian_span_of_finite _ (toFinite _),
    fun n ↦ ?_⟩
  obtain ⟨i, j, h_le⟩ :=
    exists_pow_le_of_mul_le M k (hY (mem_union_left _ (mem_insert 1 G))) h_mul n
  refine ⟨M k j, span_le.mpr (mul_subset_iff.mpr (forall_mem_image.mpr fun e he x hx ↦
      (h_end e he.1 x hx).1)),
    M i (-k), span_le.mpr (mul_subset_iff.mpr (forall_mem_image.mpr fun e he x hx ↦ by
      have hC := (h_end (-e) (le_neg.mp he.2) x hx).2
      rwa [inv_zpow', neg_neg] at hC)),
    M i j, ⟨h_le, ?_⟩, Submodule.fg_span (toFinite _), by simpa using h_mul k j i (-k)⟩
  simp only [M, ← Submodule.span_union, ← Set.union_mul, ← Set.image_union]
  exact Submodule.span_mono (Set.mul_subset_mul_right (Set.image_mono
    (Icc_subset_Icc_union_Icc_union_Icc i j k)))

/-- The `R`-subalgebra of `D` generated by the powers `F ^ n` of an `R`-submodule `F ⊆ D`
containing `1`. -/
private def powSupSubalgebra {R : Type u} [CommRing R] [Algebra R D] (F : Submodule R D) :
    Subalgebra R D where
  carrier := (⨆ n : ℕ, F ^ n : Submodule R D)
  mul_mem' := fun {a b} ha hb ↦ by
    have h : (⨆ m : ℕ, F ^ m) * (⨆ n : ℕ, F ^ n) ≤ ⨆ k : ℕ, F ^ k := by
      rw [Submodule.iSup_mul]
      refine iSup_le fun m ↦ ?_
      rw [Submodule.mul_iSup]
      exact iSup_le fun n ↦ (pow_add F m n).symm.le.trans (le_iSup (fun k ↦ F ^ k) (m + n))
    exact h (Submodule.mul_mem_mul ha hb)
  one_mem' := le_iSup (fun k ↦ F ^ k) 0 (Submodule.one_le.mp le_rfl)
  add_mem' := fun ha hb ↦ (⨆ n : ℕ, F ^ n : Submodule R D).add_mem ha hb
  zero_mem' := (⨆ n : ℕ, F ^ n : Submodule R D).zero_mem
  algebraMap_mem' := fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (⨆ n : ℕ, F ^ n : Submodule R D).smul_mem r
      (le_iSup (fun k ↦ F ^ k) 0 (Submodule.one_le.mp le_rfl))

/-- Lift a pair of idempotents `x : B` and `y : C` modulo `I` whose cross-differences in `D` are
divisible by `ϖ ∈ I` to a single element `k : A` congruent to `x` and `y` modulo `I`. -/
private theorem exists_common_lift_of_isIdempotentElem
    (hts : algebraMap B D t * algebraMap C D s = 1)
    (hD : ∀ x : D, IsIntegral (Algebra.adjoin A {algebraMap B D t, algebraMap C D s}) x)
    (hA : ∀ (x : B) (y : C), algebraMap B D x = algebraMap C D y →
      (x, y) ∈ range (algebraMap A (B × C)))
    {x : B} {y : C}
    (hx : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap A B)) x))
    (hy : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap A C)) y))
    {ϖ : A} (hϖ : ϖ ∈ I) {α β : D}
    (hα : algebraMap B D x * (1 - algebraMap C D y) = ϖ • α)
    (hβ : algebraMap C D y * (1 - algebraMap B D x) = ϖ • β) :
    ∃ k : A,
      algebraMap A (B ⧸ I.map (algebraMap A B)) k =
        Ideal.Quotient.mk (I.map (algebraMap A B)) x ∧
      algebraMap A (C ⧸ I.map (algebraMap A C)) k =
        Ideal.Quotient.mk (I.map (algebraMap A C)) y := by
  -- Build a Noetherian `R`-submodule `F ⊆ D` and subalgebra `E = ⨆ n, F ^ n ≤ N ⊔ F`.
  obtain ⟨R, F, hGF, h_noeth, h_pow⟩ :=
    exists_isNoetherian_pow_le_fg t s hts hD {algebraMap B D x, algebraMap C D y, α, β}
  let φ : B × C →ₗ[A] D :=
    (IsScalarTower.toAlgHom A B D).toLinearMap.coprod (-(IsScalarTower.toAlgHom A C D).toLinearMap)
  let N : Submodule R D := φ.range.restrictScalars R
  let E : Subalgebra R D := powSupSubalgebra F
  have hE : E.toSubmodule ≤ N ⊔ F := iSup_le fun n ↦ by
    obtain ⟨P, hP, Q, hQ, M, ⟨hFM, hM⟩, -⟩ := h_pow n
    simp only [N, φ, LinearMap.range_coprod, LinearMap.range_neg, restrictScalars_sup]
    exact hFM.trans (hM.trans (sup_le_sup_right (sup_le_sup hP hQ) F))
  have hFE : F ≤ E.toSubmodule := le_iSup_of_le 1 (pow_one F).ge
  obtain ⟨hxE, hyE, hαE, hβE⟩ :
      algebraMap B D x ∈ E ∧ algebraMap C D y ∈ E ∧ α ∈ E ∧ β ∈ E := by
    simpa [Set.subset_def] using hGF.trans hFE
  -- Stabilize `ϖ`-torsion on `F / N`, then lift `p = (1 - (1 - x^n)^n, 1 - (1 - y^n)^n)`.
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_range_of_pow_succ_smul_mem_range R F φ ϖ
  let n : ℕ := k + 1
  let p : B × C := (1 - (1 - x ^ n) ^ n, 1 - (1 - y ^ n) ^ n)
  have h_dvd (u v : E) : u ^ n * (1 - v) ^ n ∣ (1 - (1 - u ^ n) ^ n) * (1 - v ^ n) ^ n :=
    mul_dvd_mul (by simpa using one_sub_dvd_one_sub_pow (1 - u ^ n) n)
      (pow_dvd_pow_of_dvd (one_sub_dvd_one_sub_pow v n) n)
  obtain ⟨i, hi⟩ := h_dvd ⟨algebraMap B D x, hxE⟩ ⟨algebraMap C D y, hyE⟩
  obtain ⟨j, hj⟩ := h_dvd ⟨algebraMap C D y, hyE⟩ ⟨algebraMap B D x, hxE⟩
  obtain ⟨⟨_, w, rfl⟩, z, hwz⟩ :=
    Submodule.mem_sup'.mp (hE (i * ⟨α, hαE⟩ ^ n - j * ⟨β, hβE⟩ ^ n).prop)
  have h_diff : φ (p - ϖ ^ n • w) = ϖ ^ n • z.val := by
    have h_pow_α : (algebraMap B D x * (1 - algebraMap C D y)) ^ n = (ϖ • α) ^ n := by rw [hα]
    have h_pow_β : (algebraMap C D y * (1 - algebraMap B D x)) ^ n = (ϖ • β) ^ n := by rw [hβ]
    rw [map_sub, map_smul]
    simp only [φ, p, LinearMap.coprod_apply, LinearMap.neg_apply, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', map_sub, map_one, map_pow, Algebra.smul_def] at hwz ⊢
    simp only [Subtype.ext_iff, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow,
      OneMemClass.coe_one] at hi hj hwz
    simp only [Algebra.smul_def, mul_pow] at h_pow_α h_pow_β
    linear_combination hi - hj + i.val * h_pow_α - j.val * h_pow_β - (algebraMap A D ϖ) ^ n * hwz
  obtain ⟨v, hv⟩ := hk z ⟨p - ϖ ^ n • w, h_diff⟩
  obtain ⟨k', hk'⟩ := hA _ _ (eq_of_add_neg_eq_zero (by
    rw [map_sub, h_diff, map_smul, hv, smul_smul, ← pow_succ', sub_self] :
      φ (p - ϖ ^ n • w - ϖ • v) = 0))
  obtain ⟨h_fst, h_snd⟩ :
      algebraMap A B k' = 1 - (1 - x ^ n) ^ n - ϖ ^ n • w.fst - ϖ • v.fst ∧
      algebraMap A C k' = 1 - (1 - y ^ n) ^ n - ϖ ^ n • w.snd - ϖ • v.snd := by
    simpa [p, Prod.ext_iff] using hk'
  have h_ϖ {E' : Type u} [CommRing E'] (ψ : A →+* E') : Ideal.Quotient.mk (I.map ψ) (ψ ϖ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (I.mem_map_of_mem ψ hϖ)
  refine ⟨k',
    by rw [IsScalarTower.algebraMap_apply A B (B ⧸ I.map (algebraMap A B)), h_fst,
         Ideal.Quotient.algebraMap_eq]
       simp [hx, n, IsIdempotentElem.pow_succ_eq, Algebra.smul_def, h_ϖ],
    by rw [IsScalarTower.algebraMap_apply A C (C ⧸ I.map (algebraMap A C)), h_snd,
         Ideal.Quotient.algebraMap_eq]
       simp [hy, n, IsIdempotentElem.pow_succ_eq, Algebra.smul_def, h_ϖ]⟩

/-- Clopen descent for two charts of a line modulo `I`: assuming `t * s = 1` in `D`, `D` is
integral over `A[t, s]`, `A` surjects onto the fibre product `B ×_D C`, and every element of
`I.map ψ` is divisible by `ψ i` for some `i ∈ I`, any pair of compatible clopens of `Spec (B / J)`
and `Spec (C / L)` descends to a basic open of a single element `k : A`. -/
theorem exists_eq_basicOpen_of_isClopen_of_preimage_eq
    (hts : algebraMap B D t * algebraMap C D s = 1)
    (hD : ∀ x : D, IsIntegral (Algebra.adjoin A {algebraMap B D t, algebraMap C D s}) x)
    (hA_onto : ∀ (x : B) (y : C), algebraMap B D x = algebraMap C D y →
      (x, y) ∈ range (algebraMap A (B × C)))
    (hI : ∀ {E : Type u} [CommRing E] (ψ : A →+* E), ∀ x ∈ I.map ψ, ∃ i ∈ I, ψ i ∣ x)
    {J : Ideal B} {L : Ideal C} {K : Ideal D} (hJ : I.map (algebraMap A B) = J)
    (hL : I.map (algebraMap A C) = L) (hK : I.map (algebraMap A D) = K)
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    {x : Set (PrimeSpectrum (B ⧸ J))} {y : Set (PrimeSpectrum (C ⧸ L))}
    (hx : IsClopen x) (hy : IsClopen y)
    (h_preimage : PrimeSpectrum.comap (J.quotientMap K (algebraMap B D) hJK) ⁻¹' x =
      PrimeSpectrum.comap (L.quotientMap K (algebraMap C D) hLK) ⁻¹' y) :
    ∃ k : A,
      x = (PrimeSpectrum.basicOpen (algebraMap A (B ⧸ J) k) : Set _) ∧
      y = (PrimeSpectrum.basicOpen (algebraMap A (C ⧸ L) k) : Set _) := by
  let r : B ⧸ J →+* D ⧸ K := J.quotientMap K (algebraMap B D) hJK
  let q : C ⧸ L →+* D ⧸ K := L.quotientMap K (algebraMap C D) hLK
  obtain ⟨e, he : IsIdempotentElem e, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hx
  obtain ⟨f, hf : IsIdempotentElem f, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hy
  obtain ⟨u, rfl⟩ : ∃ u : B, Ideal.Quotient.mk J u = e := Ideal.Quotient.mk_surjective e
  obtain ⟨v, rfl⟩ : ∃ v : C, Ideal.Quotient.mk L v = f := Ideal.Quotient.mk_surjective f
  have huv : Ideal.Quotient.mk K (algebraMap B D u) = Ideal.Quotient.mk K (algebraMap C D v) := by
    have hclopen :
        PrimeSpectrum.isIdempotentElemEquivClopens ⟨r (Ideal.Quotient.mk J u), he.map r⟩ =
          PrimeSpectrum.isIdempotentElemEquivClopens ⟨q (Ideal.Quotient.mk L v), hf.map q⟩ := by
      apply TopologicalSpace.Clopens.ext
      rw [PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply,
        PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply]
      exact Set.ext fun p ↦ by
        have hp := Set.ext_iff.mp h_preimage p
        simpa [r, q] using hp
    have hval : r (Ideal.Quotient.mk J u) = q (Ideal.Quotient.mk L v) :=
      congrArg Subtype.val (PrimeSpectrum.isIdempotentElemEquivClopens.injective hclopen)
    rwa [Ideal.quotientMap_mk, Ideal.quotientMap_mk] at hval
  have h_idem : IsIdempotentElem (Ideal.Quotient.mk K (algebraMap C D v)) := hf.map q
  have h_cross : algebraMap B D u * (1 - algebraMap C D v) ∈ K ∧
      algebraMap C D v * (1 - algebraMap B D u) ∈ K := by
    constructor <;>
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, huv,
        h_idem.mul_one_sub_self]
  subst hJ hL hK
  have h_mem : (algebraMap B D u * (1 - algebraMap C D v),
      algebraMap C D v * (1 - algebraMap B D u)) ∈
      I.map ((algebraMap A D).prod (algebraMap A D)) := by
    apply (Ideal.ideal_prod_eq _).ge
    rw [Ideal.mem_prod, I.map_map, I.map_map, RingHom.fst_comp_prod, RingHom.snd_comp_prod]
    exact h_cross
  obtain ⟨ϖ, hϖ, ⟨α, β⟩, h_div⟩ := hI _ _ h_mem
  obtain ⟨hα, hβ⟩ : algebraMap B D u * (1 - algebraMap C D v) = ϖ • α ∧
      algebraMap C D v * (1 - algebraMap B D u) = ϖ • β := by
    simpa [Algebra.smul_def] using h_div
  obtain ⟨k, hku, hkv⟩ :=
    exists_common_lift_of_isIdempotentElem I t s hts hD hA_onto he hf hϖ hα hβ
  exact ⟨k, by rw [hku], by rw [hkv]⟩

/-- Binomial expansion `(1 + ϖ • c)^m * (1 + ϖ • g) = 1 + ϖ • (g + m • c + ϖ • Φ)` with remainder
`Φ` in `T ^ (m + 1)` whenever `1, g, c ∈ T`. -/
private theorem exists_binom_remainder {R S M : Type*} [CommRing R] [CommRing S] [CommRing M]
    [Algebra R S] [Algebra R M] [Algebra S M] [IsScalarTower R S M]
    (T : Submodule S M) (ϖ : R) {g c : M} (h1 : (1 : M) ∈ T) (hg : g ∈ T) (hc : c ∈ T) (m : ℕ) :
    ∃ Φ ∈ T ^ (m + 1), (1 + ϖ • c) ^ m * (1 + ϖ • g) = 1 + ϖ • (g + m • c + ϖ • Φ) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨Φ, hΦ, ih⟩ := ih
    refine ⟨Φ * (1 + ϖ • c) + c * (g + m • c), add_mem ?_ ?_, ?_⟩
    · exact Submodule.mul_mem_mul hΦ (add_mem h1 (smul_of_tower_mem _ ϖ hc))
    · have h_mem : (1 : M) ^ m * c * (g + m • c) ∈ T ^ m * T * T :=
        Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ h1 m) hc)
          (add_mem hg (nsmul_mem hc m))
      rwa [one_pow, one_mul, ← pow_succ, ← pow_succ] at h_mem
    · rw [pow_succ', mul_assoc, ih]
      simp only [Algebra.smul_def, map_add, map_one]
      ring

/-- Express any element of `span (κ '' N) ^ (ℓ + 1) ⊔ span (κ '' P) * span (κ '' Q)` as an
`MvPolynomial e A`-linear combination of `κ '' e` when `N ^ (ℓ + 1)` and `P * Q` lie in
`span R e`. -/
private theorem exists_sum_smul_eq_of_mem_sup {R : Subring A} {e : Finset D}
    {N P Q : Submodule R D} {ℓ : ℕ}
    (hN : N ^ (ℓ + 1) ≤ span R (e : Set D)) (hPQ : P * Q ≤ span R (e : Set D))
    [Algebra (MvPolynomial e A) (MvPolynomial e D)]
    [IsScalarTower R (MvPolynomial e A) (MvPolynomial e D)]
    {Ψ : MvPolynomial e D}
    (hΨ : Ψ ∈
      span (MvPolynomial e A) (IsScalarTower.toAlgHom R D (MvPolynomial e D) '' N) ^ (ℓ + 1) ⊔
      span (MvPolynomial e A) (IsScalarTower.toAlgHom R D (MvPolynomial e D) '' P) *
        span (MvPolynomial e A) (IsScalarTower.toAlgHom R D (MvPolynomial e D) '' Q)) :
    ∃ p : e → MvPolynomial e A,
      ∑ k : e, p k • IsScalarTower.toAlgHom R D (MvPolynomial e D) k = Ψ := by
  let κ : D →ₐ[R] MvPolynomial e D := IsScalarTower.toAlgHom R D (MvPolynomial e D)
  have h_le : span (MvPolynomial e A) (κ '' (N : Set D)) ^ (ℓ + 1) ⊔
      span (MvPolynomial e A) (κ '' (P : Set D)) * span (MvPolynomial e A) (κ '' (Q : Set D)) ≤
      span (MvPolynomial e A) (κ '' (span R (e : Set D) : Set D)) := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_pow]
      refine Submodule.span_mono ?_
      calc (κ '' (N : Set D)) ^ (ℓ + 1) ⊆ κ '' ((N : Set D) ^ (ℓ + 1)) :=
            (Set.image_pow κ (N : Set D) (ℓ + 1)).ge
        _ ⊆ κ '' ((N ^ (ℓ + 1) : Submodule R D) : Set D) :=
            Set.image_mono fun _ hx ↦ Submodule.pow_subset_pow N hx
        _ ⊆ κ '' (span R (e : Set D) : Set D) := Set.image_mono (SetLike.coe_subset_coe.mpr hN)
    · rw [Submodule.span_mul_span]
      refine Submodule.span_mono ?_
      calc κ '' (P : Set D) * κ '' (Q : Set D) ⊆ κ '' ((P : Set D) * (Q : Set D)) :=
            (Set.image_mul κ).ge
        _ ⊆ κ '' ((P * Q : Submodule R D) : Set D) :=
            Set.image_mono (Submodule.mul_subset_mul P Q)
        _ ⊆ κ '' (span R (e : Set D) : Set D) := Set.image_mono (SetLike.coe_subset_coe.mpr hPQ)
  have h_img : span (MvPolynomial e A) (κ '' (span R (e : Set D) : Set D)) ≤
      span (MvPolynomial e A) (κ '' (e : Set D)) := by
    have hmap : κ '' (span R (e : Set D) : Set D) ⊆
        (span R (κ '' (e : Set D)) : Set (MvPolynomial e D)) := by
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.span_induction (fun w hw ↦ subset_span ⟨w, hw, rfl⟩) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun r _ _ ha ↦ by rw [map_smul]; exact smul_mem _ r ha) hz
    exact (Submodule.span_mono hmap).trans (Submodule.span_span_of_tower R _ _).le
  exact (Submodule.mem_span_image_finset_iff_exists_fun _).mp (h_img (h_le hΨ))

/-- Evaluating `p • C z` (with `MvPolynomial.map (algebraMap A D)` as the scalar action) at
`algebraMap A D ∘ x` gives `algebraMap A D (aeval x p) * z`. -/
private theorem eval_map_smul_C {e : Type*} {x : e → A} (p : MvPolynomial e A) (z : D) :
    letI : Algebra (MvPolynomial e A) (MvPolynomial e D) :=
      (MvPolynomial.map (algebraMap A D)).toAlgebra
    MvPolynomial.eval (algebraMap A D ∘ x) (p • MvPolynomial.C z) =
      algebraMap A D (MvPolynomial.aeval x p) * z := by
  let : Algebra (MvPolynomial e A) (MvPolynomial e D) :=
    (MvPolynomial.map (algebraMap A D)).toAlgebra
  rw [Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra, MvPolynomial.eval_map,
    MvPolynomial.eval_C, MvPolynomial.aeval_def, Algebra.algebraMap_self,
    MvPolynomial.hom_eval₂, RingHom.comp_id]
  rfl

/-- Evaluating `∑ k, X k • C (v k)` at `algebraMap A D ∘ x` gives `∑ k, x k • v k`. -/
private theorem eval_sum_X_smul_C {e : Type*} [Fintype e] {x : e → A} (v : e → D) :
    letI : Algebra (MvPolynomial e A) (MvPolynomial e D) :=
      (MvPolynomial.map (algebraMap A D)).toAlgebra
    MvPolynomial.eval (algebraMap A D ∘ x)
        (∑ k : e, (MvPolynomial.X k : MvPolynomial e A) • MvPolynomial.C (v k)) =
      ∑ k : e, x k • v k := by
  let : Algebra (MvPolynomial e A) (MvPolynomial e D) :=
    (MvPolynomial.map (algebraMap A D)).toAlgebra
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_map_smul_C, MvPolynomial.aeval_X, Algebra.smul_def]

/-- Local-ring Kummer factorization: over an absolutely integrally closed local ring `A`, any
`w ∈ D` with `w ^ ℓ = 1 + ϖ • G` (`ϖ` non-unit, `ℓ` unit) adjusts by `1 + ϖ • c` to a product of
elements congruent to `1` mod `ϖ` from `B` and `C`, via multivariate Hensel lifting. -/
private theorem exists_pow_eq_mul_of_local (hts : algebraMap B D t * algebraMap C D s = 1)
    (hD : ∀ x : D, IsIntegral (Algebra.adjoin A {algebraMap B D t, algebraMap C D s}) x)
    [IsLocalRing A] [IsAbsolutelyIntegrallyClosed A] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : A)) {ϖ : A} (hϖ : ¬IsUnit ϖ) {w G : D} (hw : w ^ ℓ = 1 + ϖ • G) :
    ∃ (a : B) (b : C) (c : D),
      (w * (1 + ϖ • c)) ^ ℓ = algebraMap B D (1 + ϖ • a) * algebraMap C D (1 + ϖ • b) := by
  -- Phase 1: split each generator `k ∈ e` into `B`-, `C`-, and `N`-parts over a Noetherian subring.
  obtain ⟨u, hu⟩ : ∃ u : A, u * -(ℓ : A) = 1 := hℓ.neg.exists_left_inv
  obtain ⟨R, N, hGN, -, h_pow⟩ := exists_isNoetherian_pow_le_fg t s hts hD {G}
  obtain ⟨P, hP, Q, hQ, -, ⟨hN, h_span⟩, ⟨e, rfl⟩, hPQ⟩ := h_pow (ℓ + 1)
  have h_parts (k : e) : ∃ a : B, algebraMap B D a ∈ P ∧ ∃ b : C, algebraMap C D b ∈ Q ∧
      ∃ y ∈ N, algebraMap B D a + algebraMap C D b + y = k := by
    rw [← Submodule.map_comap_eq_self hP, ← Submodule.map_comap_eq_self hQ] at h_span
    simpa [Submodule.mem_sup] using h_span (subset_span k.prop)
  choose a ha b hb y hy h_parts_sum using h_parts
  -- Phase 2: set up the `MvPolynomial e A`-algebra on `MvPolynomial e D` and define `L`, `c`.
  let : Algebra (MvPolynomial e A) (MvPolynomial e D) :=
    (MvPolynomial.map (algebraMap A D)).toAlgebra
  have : IsScalarTower A (MvPolynomial e A) (MvPolynomial e D) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
  have : IsScalarTower R (MvPolynomial e A) (MvPolynomial e D) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply R A D]
  let κ : D →ₐ[R] MvPolynomial e D := IsScalarTower.toAlgHom R D (MvPolynomial e D)
  let T (V : Set D) : Submodule (MvPolynomial e A) (MvPolynomial e D) := span _ (κ '' V)
  let L (v : e → D) : MvPolynomial e D := ∑ k, (MvPolynomial.X k : MvPolynomial e A) • κ (v k)
  have hL {V : Set D} {v : e → D} (hv : ∀ k : e, v k ∈ V) : L v ∈ T V :=
    sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨v k, hv k, rfl⟩)
  let c : MvPolynomial e D := u • (κ G + L y)
  have hc : c ∈ T N :=
    smul_of_tower_mem _ u (add_mem (subset_span ⟨G, hGN (by simp), rfl⟩) (hL hy))
  -- Phase 3: perform the binomial expansion and express the remainder `Ψ` over the generators `e`.
  obtain ⟨Φ, hΦ, h_expand⟩ := exists_binom_remainder (T N) ϖ
    (subset_span ⟨1, hGN (by simp), rfl⟩) (subset_span ⟨G, hGN (by simp), rfl⟩) hc ℓ
  let Ψ : MvPolynomial e D :=
    Φ - (L fun k : e ↦ algebraMap B D (a k)) * L fun k : e ↦ algebraMap C D (b k)
  obtain ⟨p, hp⟩ := exists_sum_smul_eq_of_mem_sup (Ψ := Ψ) hN hPQ
    (Submodule.sub_mem_sup hΦ (Submodule.mul_mem_mul (hL ha) (hL hb)))
  -- Phase 4: solve the fixed-point system `x = ϖ • p(x)` in `A` by multivariate Hensel lifting.
  obtain ⟨x, hx⟩ : ∃ x : e → A, ∀ k : e, x k = MvPolynomial.aeval x ((ϖ • p) k) :=
    HenselianLocalRing.exists_aeval_eq fun k m ↦ by
      rw [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun h ↦ hϖ (isUnit_of_mul_isUnit_left h)
  -- Phase 5: evaluate at `x` and combine the identities with `linear_combination`.
  let ev : MvPolynomial e D →+* D := MvPolynomial.eval (algebraMap A D ∘ x)
  let a₀ : B := ∑ k, x k • a k
  let b₀ : C := ∑ k, x k • b k
  let y₀ : D := ∑ k, x k • y k
  refine ⟨a₀, b₀, ev c, ?_⟩
  have h_ev_expand :
      (1 + algebraMap A D ϖ * ev c) ^ ℓ * (1 + algebraMap A D ϖ * G) =
        1 + algebraMap A D ϖ * (G + ℓ * ev c + algebraMap A D ϖ * ev Φ) := by
    simpa [ev, κ, Algebra.smul_def] using congrArg ev h_expand
  have h_ev_L (v : e → D) : ev (L v) = ∑ k : e, x k • v k := by
    simpa only [ev, L, κ, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq] using
      eval_sum_X_smul_C (A := A) (D := D) (x := x) v
  have h_ev_p : algebraMap A D ϖ * (ev Φ - algebraMap B D a₀ * algebraMap C D b₀) =
      algebraMap B D a₀ + algebraMap C D b₀ + y₀ :=
    calc algebraMap A D ϖ * (ev Φ - algebraMap B D a₀ * algebraMap C D b₀)
        = algebraMap A D ϖ * ev Ψ := by
          simp only [Ψ, map_sub, map_mul, h_ev_L, a₀, b₀, map_sum, Algebra.smul_def,
            ← IsScalarTower.algebraMap_apply]
      _ = ∑ k : e, x k • (k : D) := by
          rw [← hp, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq,
            show ev (p k • MvPolynomial.C (k : D)) =
              algebraMap A D (MvPolynomial.aeval x (p k)) * (k : D) from
                eval_map_smul_C (p k) (k : D),
            ← mul_assoc, ← map_mul,
            show ϖ * MvPolynomial.aeval x (p k) = x k by
              rw [hx k, Pi.smul_apply, map_smul, smul_eq_mul],
            Algebra.smul_def]
      _ = algebraMap B D a₀ + algebraMap C D b₀ + y₀ := by
          simp only [← h_parts_sum, a₀, b₀, y₀, map_sum, Algebra.smul_def, map_mul, mul_add,
            Finset.sum_add_distrib, ← IsScalarTower.algebraMap_apply]
  have h_ev_c : ev c = algebraMap A D u * (G + y₀) := by
    rw [show c = u • (κ G + L y) from rfl, Algebra.smul_def, map_mul, map_add, h_ev_L]
    simp only [ev, κ, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C, y₀]
    rw [show MvPolynomial.eval (algebraMap A D ∘ x) (algebraMap A (MvPolynomial e D) u) =
        algebraMap A D u by
      rw [IsScalarTower.algebraMap_apply A D (MvPolynomial e D), MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_C]]
  have h_u : algebraMap A D u * -(ℓ : D) = 1 := by simpa using congrArg (algebraMap A D) hu
  simp only [mul_pow, hw, Algebra.smul_def, map_add, map_one, map_mul,
    ← IsScalarTower.algebraMap_apply]
  linear_combination h_ev_expand + algebraMap A D ϖ * h_ev_p +
    (algebraMap A D ϖ * (ℓ : D)) * h_ev_c - (algebraMap A D ϖ * (G + y₀)) * h_u

omit [IsLocalization.Away s D] in
private theorem exists_pow_eq_mul_of_away {a : A} (ha : algebraMap A B a * (1 - t) = 1)
    (ha_sub : (algebraMap A C a - 1) * (s - 1) = 1) [IsLocalization.Away a B]
    (h_case : a * (a - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : A, ε + r * ε ^ 2 = 1)
    (h_no_unit : ¬∃ i ∈ I, IsUnit (algebraMap A D i)) {ℓ : ℕ} {w G : D} {ϖ : A} (hϖ : ϖ ∈ I)
    (hG : w ^ ℓ - 1 = algebraMap A D ϖ * G) :
    ∃ (e : B) (f : C), w ^ ℓ = algebraMap B D (1 + ϖ • e) * algebraMap C D (1 + ϖ • f) := by
  have h_assoc : Associated (algebraMap A B (a - 1)) t :=
    ⟨Units.mkOfMulEqOne (1 - t) (algebraMap A B a) (by rw [mul_comm, ha]), by
      simp [sub_mul, ha]⟩
  have h_loc : IsLocalization.Away (a * (a - 1)) D :=
    IsLocalization.Away.mul_of_associated a (a - 1) t h_assoc
  obtain ⟨m, j, hj⟩ :
      ∃ (m : ℕ) (j : A), G * algebraMap A D (a * (a - 1)) ^ m = algebraMap A D j :=
    h_loc.surj _ G
  obtain ⟨c, d, hcd⟩ : IsCoprime (a ^ m) ((a - 1) ^ m) :=
    IsCoprime.pow (IsCoprime.sub_one_right_of_dvd dvd_rfl)
  obtain ⟨ε, hε⟩ : ∃ ε : A, ε + c * d * j * ϖ * ε ^ 2 = 1 :=
    h_case.resolve_left (fun h ↦ h_no_unit ⟨_, h, h_loc.algebraMap_isUnit⟩) _
      (I.mul_mem_left _ hϖ)
  refine ⟨ε • j • d • (1 - t) ^ m, ε • j • c • (s - 1) ^ m, ?_⟩
  simp only [Algebra.smul_def, map_add, map_one, map_mul, map_pow, map_sub,
    ← IsScalarTower.algebraMap_apply]
  set U : D := (1 - algebraMap B D t) ^ m
  set V : D := (algebraMap C D s - 1) ^ m
  have h_U : algebraMap A D a ^ m * U = 1 := by
    simpa [U, ← IsScalarTower.algebraMap_apply, ← mul_pow] using
      congrArg (fun x : B ↦ algebraMap B D x ^ m) ha
  have h_V : (algebraMap A D a - 1) ^ m * V = 1 := by
    simpa [V, ← IsScalarTower.algebraMap_apply, ← mul_pow] using
      congrArg (fun x : C ↦ algebraMap C D x ^ m) ha_sub
  have h_cd : algebraMap A D c * algebraMap A D a ^ m +
      algebraMap A D d * (algebraMap A D a - 1) ^ m = 1 := by
    simpa using congrArg (algebraMap A D) hcd
  have h_j : G * (algebraMap A D a ^ m * (algebraMap A D a - 1) ^ m) = algebraMap A D j := by
    rwa [map_mul, map_sub, map_one, mul_pow] at hj
  have h_ε : algebraMap A D ε + algebraMap A D c * algebraMap A D d * algebraMap A D j *
      algebraMap A D ϖ * algebraMap A D ε ^ 2 = 1 := by
    simpa using congrArg (algebraMap A D) hε
  have h_sum : algebraMap A D d * U + algebraMap A D c * V = U * V := by
    linear_combination U * V * h_cd - algebraMap A D c * V * h_U - algebraMap A D d * U * h_V
  have h_G : algebraMap A D j * U * V = G := by
    linear_combination G * (algebraMap A D a - 1) ^ m * V * h_U + G * h_V - U * V * h_j
  calc w ^ ℓ = 1 + algebraMap A D ϖ * (algebraMap A D j * U * V) *
          (algebraMap A D ε + algebraMap A D c * algebraMap A D d * algebraMap A D j *
            algebraMap A D ϖ * algebraMap A D ε ^ 2) := by
        rw [h_G, h_ε, mul_one, ← hG, add_sub_cancel]
    _ = (1 + algebraMap A D ϖ * (algebraMap A D ε * (algebraMap A D j *
            (algebraMap A D d * U)))) *
          (1 + algebraMap A D ϖ * (algebraMap A D ε * (algebraMap A D j *
            (algebraMap A D c * V)))) := by
        linear_combination -(algebraMap A D ϖ * algebraMap A D ε * algebraMap A D j) * h_sum

/-- If `mk J x - algebraMap A (R' ⧸ J) ζ ^ m` lies in `p.comap (quotientMap J K)`, then the
residue-field image of `algebraMap R' (D ⧸ K) x` at `p` equals the `m`-th power of the image of
`ζ`. -/
private theorem algebraMap_residueField_eq_pow_of_sub_mem {R' : Type u} [CommRing R']
    [Algebra A R'] [Algebra R' D] [IsScalarTower A R' D]
    {J : Ideal R'} {K : Ideal D} (hJK : J ≤ K.comap (algebraMap R' D))
    {ζ : A} {x : R'} {m : ℕ} {p : PrimeSpectrum (D ⧸ K)}
    (hmem : Ideal.Quotient.mk J x - algebraMap A (R' ⧸ J) ζ ^ m ∈
      (p.comap (J.quotientMap K (algebraMap R' D) hJK)).asIdeal) :
    algebraMap (D ⧸ K) p.asIdeal.ResidueField (algebraMap R' (D ⧸ K) x) =
      algebraMap (D ⧸ K) p.asIdeal.ResidueField (algebraMap A (D ⧸ K) ζ) ^ m := by
  have h0 := p.asIdeal.algebraMap_residueField_eq_zero.mpr hmem
  rw [map_sub, map_pow, map_sub, map_pow, sub_eq_zero] at h0
  rw [Ideal.quotientMap_mk, IsScalarTower.algebraMap_apply A R' (R' ⧸ J),
    Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, ← IsScalarTower.algebraMap_apply A R' D]
    at h0
  simpa only [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] using h0

/-- Kummer surjectivity from multiplicative factorization: if every `ℓ`-th root of unity in `D / K`
lifts to an `ℓ`-th power product of `1`-congruent elements from `B` and `C`, then every locally
constant `ZMod ℓ`-valued function on `Spec (D / K)` is a difference of pullbacks. -/
private theorem exists_locallyConstant_eq_sub_of_pow_eq_mul [IsDomain D] {ℓ : ℕ}
    [NeZero ℓ] (hℓ : IsUnit (ℓ : A)) [IsAbsolutelyIntegrallyClosed A]
    [IsAbsolutelyIntegrallyClosed B] [IsAbsolutelyIntegrallyClosed C]
    {J : Ideal B} {L : Ideal C} {K : Ideal D}
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    (h_factor : ∀ w : D ⧸ K, w ^ ℓ = 1 → ∃ (a : B) (b : C) (W : D),
      W ^ ℓ = algebraMap B D a * algebraMap C D b ∧
        Ideal.Quotient.mk J a = 1 ∧ Ideal.Quotient.mk L b = 1 ∧ w = Ideal.Quotient.mk K W)
    (v : LocallyConstant (PrimeSpectrum (D ⧸ K)) (ZMod ℓ)) :
    ∃ (a : LocallyConstant (PrimeSpectrum (B ⧸ J)) (ZMod ℓ))
      (b : LocallyConstant (PrimeSpectrum (C ⧸ L)) (ZMod ℓ)),
      v = a.comap ⟨PrimeSpectrum.comap (J.quotientMap K (algebraMap B D) hJK),
          PrimeSpectrum.continuous_comap _⟩ -
        b.comap ⟨PrimeSpectrum.comap (L.quotientMap K (algebraMap C D) hLK),
          PrimeSpectrum.continuous_comap _⟩ := by
  -- Phase 1: choose a root `ζ ∈ A` of `Φ_ℓ` and build `z = ∑ ζ^c · e_c` with `z^ℓ = 1`.
  have : Nontrivial A := (algebraMap A D).domain_nontrivial
  obtain ⟨ζ, hζ⟩ : ∃ x : A, (Polynomial.cyclotomic ℓ A).IsRoot x :=
    IsAbsolutelyIntegrallyClosed.exists_root _ (Polynomial.cyclotomic.monic ℓ A)
      (by simp [NeZero.pos, Polynomial.natDegree_cyclotomic])
  have : NeZero (ℓ : D) := ⟨by simpa using (hℓ.map (algebraMap A D)).ne_zero⟩
  have hζD : IsPrimitiveRoot (algebraMap A D ζ) ℓ :=
    Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic hζ (algebraMap A D)
  have hζ_pow : algebraMap A (D ⧸ K) ζ ^ ℓ = 1 := by
    rw [IsScalarTower.algebraMap_apply A D (D ⧸ K), ← map_pow, hζD.pow_eq_one, map_one]
  let z : D ⧸ K := ∑ c : ZMod ℓ,
    algebraMap A (D ⧸ K) ζ ^ c.val * PrimeSpectrum.fiberIdempotent v.isLocallyConstant c
  have h_root : z ^ ℓ = 1 := by
    have h_orth := PrimeSpectrum.completeOrthogonalIdempotents_fiberIdempotent v.isLocallyConstant
      (s := Finset.univ) (by simp)
    have hterm (c : ZMod ℓ) : (algebraMap A (D ⧸ K) ζ ^ c.val) ^ ℓ = 1 := by
      rw [← pow_mul, mul_comm c.val ℓ, pow_mul, hζ_pow, one_pow]
    have hpow := h_orth.sum_mul_pow
      (fun c : (Finset.univ : Finset (ZMod ℓ)) ↦ algebraMap A (D ⧸ K) ζ ^ c.val.val) ℓ
    simpa [z, hterm] using hpow.trans (by simpa [hterm] using h_orth.complete)
  -- Phase 2: lift `z` to `W^ℓ = a · b`, extract `ℓ`-th roots in `B` and `C`, and adjust by `ζ^i`.
  obtain ⟨a, b, W, hW, ha_one, hb_one, h_lift⟩ := h_factor z h_root
  obtain ⟨x, rfl⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a (NeZero.pos ℓ)
  obtain ⟨y, rfl⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq b (NeZero.pos ℓ)
  obtain ⟨i, -, rfl⟩ := hζD.exists_pow_mul_eq_of_pow_eq_pow (NeZero.pos ℓ)
    (u := algebraMap B D x * algebraMap C D y) (by simpa [mul_pow, map_pow] using hW)
  -- Phase 3: choose locally constant exponents `ex`, `ey` on `Spec (B / J)` and `Spec (C / L)`.
  obtain ⟨ex, hex⟩ := PrimeSpectrum.exists_locallyConstant_sub_pow_mem_of_pow_eq_one hℓ hζ
    (y := Ideal.Quotient.mk J x) (by rwa [← map_pow])
  obtain ⟨ey, hey⟩ := PrimeSpectrum.exists_locallyConstant_sub_pow_mem_of_pow_eq_one hℓ hζ
    (y := Ideal.Quotient.mk L y) (by rwa [← map_pow])
  -- Phase 4: compare exponents mod `ℓ` in the residue field at each prime `p ∈ Spec (D / K)`.
  refine ⟨ex.map fun m : ℕ ↦ (i : ZMod ℓ) + m, -ey.map fun m : ℕ ↦ (m : ZMod ℓ),
    LocallyConstant.ext fun p ↦ ?_⟩
  let ρ : D ⧸ K →+* p.asIdeal.ResidueField := algebraMap (D ⧸ K) p.asIdeal.ResidueField
  let η : p.asIdeal.ResidueField := ρ (algebraMap A (D ⧸ K) ζ)
  let pB := p.comap (J.quotientMap K (algebraMap B D) hJK)
  let pC := p.comap (L.quotientMap K (algebraMap C D) hLK)
  have : NeZero (ℓ : p.asIdeal.ResidueField) :=
    ⟨by simpa using (hℓ.map (ρ.comp (algebraMap A (D ⧸ K)))).ne_zero⟩
  have hη : IsPrimitiveRoot η ℓ :=
    Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic hζ (ρ.comp (algebraMap A (D ⧸ K)))
  have hx : ρ (algebraMap B (D ⧸ K) x) = η ^ ex pB :=
    algebraMap_residueField_eq_pow_of_sub_mem hJK (hex pB)
  have hy : ρ (algebraMap C (D ⧸ K) y) = η ^ ey pC :=
    algebraMap_residueField_eq_pow_of_sub_mem hLK (hey pC)
  have h_pow : η ^ (i + ex pB + ey pC) = η ^ (v p).val := by
    have hW_eq : ρ (Ideal.Quotient.mk K
        (algebraMap A D ζ ^ i * (algebraMap B D x * algebraMap C D y))) = ρ z := by rw [← h_lift]
    rw [PrimeSpectrum.algebraMap_residueField_sum_mul_fiberIdempotent] at hW_eq
    simp only [map_mul, map_pow, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] at hW_eq
    rwa [hx, hy, ← mul_assoc, ← pow_add, ← pow_add] at hW_eq
  have hmod : i + ex pB + ey pC ≡ (v p).val [MOD ℓ] := by
    have h1 := (hη.isOfFinOrder NeZero.out).pow_eq_pow_iff_modEq.mp h_pow
    rwa [← hη.eq_orderOf] at h1
  have h_sum : (i : ZMod ℓ) + ex pB + ey pC = v p := by
    simpa [Nat.cast_add, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ ℓ).mpr hmod
  simpa [LocallyConstant.sub_apply, LocallyConstant.coe_comap, LocallyConstant.neg_apply,
    LocallyConstant.map_apply, pB, pC, sub_neg_eq_add] using h_sum.symm

/-- Kummer surjectivity for two charts of a line modulo `I`: assuming `D` is a domain,
`A`, `B`, and `C` are absolutely integrally closed, `ℓ ≠ 0` is invertible in `A`, `t * s = 1`
in `D` with `D` integral over `A[t, s]`, every element of `I.map ψ` is divisible by `ψ i` for some
`i ∈ I`, and either `A` is local or some `a : A` satisfies `a * (1 - t) = 1` in `B`,
`(a - 1) * (s - 1) = 1` in `C`, `B = A[1/a]`, and either `a * (a - 1) ∈ I` or every `r ∈ I`
admits `ε` with `ε + r * ε ^ 2 = 1`, every locally constant `ZMod ℓ`-valued function on
`Spec (D / K)` is a difference of pullbacks from `Spec (B / J)` and `Spec (C / L)`. -/
theorem exists_eq_locallyConstant_sub_of_lineChart
    (hts : algebraMap B D t * algebraMap C D s = 1)
    (hD : ∀ x : D, IsIntegral (Algebra.adjoin A {algebraMap B D t, algebraMap C D s}) x)
    [IsDomain D] {ℓ : ℕ} [NeZero ℓ] (hℓ : IsUnit (ℓ : A))
    [IsAbsolutelyIntegrallyClosed A] [IsAbsolutelyIntegrallyClosed B]
    [IsAbsolutelyIntegrallyClosed C]
    (h_cases : (∃ a : A, algebraMap A B a * (1 - t) = 1 ∧ (algebraMap A C a - 1) * (s - 1) = 1 ∧
        IsLocalization.Away a B ∧
        (a * (a - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : A, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing A)
    (hI : ∀ {E : Type u} [CommRing E] (ψ : A →+* E), ∀ x ∈ I.map ψ, ∃ i ∈ I, ψ i ∣ x)
    {J : Ideal B} {L : Ideal C} {K : Ideal D} (hJ : I.map (algebraMap A B) = J)
    (hL : I.map (algebraMap A C) = L) (hK : I.map (algebraMap A D) = K)
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    (u : LocallyConstant (PrimeSpectrum (D ⧸ K)) (ZMod ℓ)) :
    ∃ (a : LocallyConstant (PrimeSpectrum (B ⧸ J)) (ZMod ℓ))
      (b : LocallyConstant (PrimeSpectrum (C ⧸ L)) (ZMod ℓ)),
      u = a.comap ⟨PrimeSpectrum.comap (J.quotientMap K (algebraMap B D) hJK),
          PrimeSpectrum.continuous_comap _⟩ -
        b.comap ⟨PrimeSpectrum.comap (L.quotientMap K (algebraMap C D) hLK),
          PrimeSpectrum.continuous_comap _⟩ := by
  suffices h_factor : ∀ w : D, Ideal.Quotient.mk K w ^ ℓ = 1 → ∃ (a : B) (b : C) (W : D),
      W ^ ℓ = algebraMap B D a * algebraMap C D b ∧
        Ideal.Quotient.mk J a = 1 ∧ Ideal.Quotient.mk L b = 1 ∧
        Ideal.Quotient.mk K w = Ideal.Quotient.mk K W from
    exists_locallyConstant_eq_sub_of_pow_eq_mul hℓ hJK hLK
      (Ideal.Quotient.mk_surjective.forall.mpr h_factor) u
  subst hJ hL hK
  intro w hw
  have h_zero {E : Type u} [CommRing E] (ψ : A →+* E) {i : A} (hi : i ∈ I) :
      Ideal.Quotient.mk (I.map ψ) (ψ i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (I.mem_map_of_mem ψ hi)
  by_cases h_unit : ∃ i ∈ I, IsUnit (algebraMap A D i)
  · obtain ⟨i, hi, hi_unit⟩ := h_unit
    refine ⟨1, 1, 1, ?_, map_one _, map_one _, ?_⟩
    · simp
    · have hu := hi_unit.map (Ideal.Quotient.mk (I.map (algebraMap A D)))
      rw [h_zero (algebraMap A D) hi] at hu
      have : Subsingleton (D ⧸ I.map (algebraMap A D)) :=
        subsingleton_of_zero_eq_one (by obtain ⟨v, hv⟩ := hu.exists_right_inv; simpa using hv)
      exact Subsingleton.elim _ _
  have hw_eq : Ideal.Quotient.mk (I.map (algebraMap A D)) (w ^ ℓ) =
      Ideal.Quotient.mk (I.map (algebraMap A D)) 1 := by
    rw [map_pow, map_one]; exact hw
  obtain ⟨ϖ, hϖ : ϖ ∈ I, G, hG : w ^ ℓ - 1 = algebraMap A D ϖ * G⟩ :=
    hI _ _ (Ideal.Quotient.eq.mp hw_eq)
  obtain ⟨a, ha, ha_sub, h_away, h_case⟩ | h_local := h_cases
  · obtain ⟨e, f, h_pow_eq⟩ := exists_pow_eq_mul_of_away I t s ha ha_sub h_case h_unit hϖ hG
    exact ⟨1 + ϖ • e, 1 + ϖ • f, w, h_pow_eq,
      by simp [Algebra.smul_def, h_zero (algebraMap A B) hϖ],
      by simp [Algebra.smul_def, h_zero (algebraMap A C) hϖ], rfl⟩
  · have hϖ_nonunit : ¬IsUnit ϖ := fun h ↦ h_unit ⟨ϖ, hϖ, h.map (algebraMap A D)⟩
    obtain ⟨a, b, c, h_pow_eq⟩ := exists_pow_eq_mul_of_local t s hts hD hℓ hϖ_nonunit
      (by rw [Algebra.smul_def, ← hG, add_sub_cancel])
    exact ⟨1 + ϖ • a, 1 + ϖ • b, w * (1 + ϖ • c), h_pow_eq,
      by simp [Algebra.smul_def, h_zero (algebraMap A B) hϖ],
      by simp [Algebra.smul_def, h_zero (algebraMap A C) hϖ],
      by simp [Algebra.smul_def, h_zero (algebraMap A D) hϖ]⟩

end LineCharts

end TauCeti
