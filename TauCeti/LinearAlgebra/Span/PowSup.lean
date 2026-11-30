/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Ring

/-!
# Submodule power suprema, Laurent-interval spans, and finite-generation helpers

General commutative-algebra infrastructure on submodules and subalgebras:

* `Submodule.toSubmodule_adjoin_eq_iSup_pow`: the underlying `R`-submodule of
  `Algebra.adjoin R (F : Set D)` for an `R`-submodule `F ⊆ D` is `⨆ n : ℕ, F ^ n`.
* `Submodule.eventually_mem_span_subringClosure` and `Submodule.eventually_mem_span_Icc`:
  eventually in finite subsets / symmetric integer intervals `[-k, k]`, elements of a span lie in
  the span over a finitely generated subring `Subring.closure S`.
* `Submodule.mem_span_range_zpowers_of_mem_adjoin`: elements of `Algebra.adjoin A {τ, τ⁻¹}` lie in
  the `A`-span of the integer powers of `τ : Dˣ`.
* `Submodule.mul_span_Icc_le` and `Submodule.exists_pow_le_of_mul_le`: interval-shifted
  multiplication bounds on `span R (T '' Icc a b * S)` and induced power bounds.
* `Submodule.exists_pow_smul_mem_range_of_pow_succ_smul_mem_range`: stabilization of `ϖ`-torsion
  modulo a linear-map range on a Noetherian submodule.
* `Submodule.exists_binom_remainder`: binomial expansion
  `(1 + ϖ • c) ^ m * (1 + ϖ • g) = 1 + ϖ • (g + m • c + ϖ • Φ)` with remainder `Φ ∈ T ^ (m + 1)`.
* `Submodule.exists_sum_smul_eq_of_mem_sup`: expressing an element of
  `span S (κ '' N) ^ (ℓ + 1) ⊔ span S (κ '' P) * span S (κ '' Q)` as an `S`-linear combination of
  `κ '' e` when `N ^ (ℓ + 1)` and `P * Q` lie in `span R e`.
-/

public section

open scoped Pointwise
open Filter Set

namespace Submodule

/-- An element of `span A (range f)` eventually lies in `span (Subring.closure S) (f '' T)` for
sufficiently large finite sets `T` and `S`. -/
theorem eventually_mem_span_subringClosure {A D κ : Type*} [CommRing A] [CommRing D] [Algebra A D]
    (f : κ → D) (z : D) (hz : z ∈ span A (range f)) :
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

/-- Every element of `Algebra.adjoin A {τ, τ⁻¹}` lies in the `A`-span of the integer powers of
`τ : Dˣ`. -/
theorem mem_span_range_zpowers_of_mem_adjoin {A D : Type*} [CommRing A] [CommRing D] [Algebra A D]
    (τ : Dˣ) {x : D} (hx : x ∈ Algebra.adjoin A {(τ : D), ((τ⁻¹ : Dˣ) : D)}) :
    x ∈ span A (range ((Units.coeHom D).comp (zpowersHom Dˣ τ))) := by
  let F : Multiplicative ℤ →* D := (Units.coeHom D).comp (zpowersHom Dˣ τ)
  have h_pair : {(τ : D), ((τ⁻¹ : Dˣ) : D)} ⊆ (MonoidHom.mrange F : Set D) :=
    pair_subset ⟨.ofAdd 1, pow_one _⟩ ⟨.ofAdd (-1), pow_one _⟩
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  exact span_mono ((MonoidHom.mrange F).closure_le.mpr h_pair) hx

/-- If a doubly-indexed family of submodules `M : ℤ → ℤ → Submodule S R` satisfies `1 ∈ M (-k) k`
and `M a b * M c d ≤ M (a + c + -k) (b + d + k)`, then every power `M (-k) k ^ n` lies in some
`M i j`. -/
theorem exists_pow_le_of_mul_le {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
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

/-- Stabilization of `ϖ`-torsion modulo the range of a linear map `φ : M →ₗ[A] D` on a Noetherian
`R`-submodule `F ⊆ D` for a subring `R ≤ A`. -/
theorem exists_pow_smul_mem_range_of_pow_succ_smul_mem_range {A M D : Type*} [CommRing A]
    [AddCommMonoid M] [Module A M] [AddCommGroup D] [Module A D] (R : Subring A)
    (F : Submodule R D) [IsNoetherian R F] (φ : M →ₗ[A] D) (ϖ : A) :
    ∃ k : ℕ, ∀ z : F, ϖ ^ (k + 1) • z.val ∈ (LinearMap.range φ).restrictScalars R →
      ϖ ^ k • z.val ∈ (LinearMap.range φ).restrictScalars R := by
  let chain (m : ℕ) : Submodule R F :=
    ((LinearMap.range φ).restrictScalars R).comap (ϖ ^ m • F.subtype)
  obtain ⟨k, h_not_lt⟩ : ∃ k : ℕ, ¬chain (k + 1) > chain k := WellFounded.not_rel_apply_succ chain
  have h_mono : chain k ≤ chain (k + 1) := by
    rintro z ⟨v, hv⟩
    exact ⟨ϖ • v, by simp [hv, pow_succ', mul_smul]⟩
  exact ⟨k, not_lt_iff_le_imp_ge.mp h_not_lt h_mono⟩

/-- Eventually in `k : ℤ`, a finite family of elements in `span A (range T)` has all coefficients
supported in `[-k, k]` over a finitely generated subring of `A`. -/
theorem eventually_mem_span_Icc {A D ι : Type*} [CommRing A] [CommRing D] [Algebra A D] [Finite ι]
    (T : ℤ → D) (f : ι → D) (hf : ∀ i : ι, f i ∈ span A (range T)) :
    ∀ᶠ k : ℤ in atTop, ∀ i : ι, ∀ᶠ U : Finset A in atTop,
      f i ∈ span (Subring.closure (U : Set A)) (T '' Finset.Icc (-k) k) := by
  have hall := eventually_all.mpr fun i : ι ↦ eventually_mem_span_subringClosure T (f i) (hf i)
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
theorem mul_span_Icc_le {R D : Type*} [CommRing R] [CommRing D] [Algebra R D] (T : ℤ → D)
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
              Set.image_mono fun _ h ↦ by
                rcases h with ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
                exact ⟨add_le_add (add_le_add hx.1 hy.1) hz.1,
                  add_le_add (add_le_add hx.2 hy.2) hz.2⟩

/-- The underlying `R`-submodule of the subalgebra `Algebra.adjoin R (F : Set D)` generated by an
`R`-submodule `F ⊆ D` is the supremum `⨆ n : ℕ, F ^ n` of all powers of `F`. -/
theorem toSubmodule_adjoin_eq_iSup_pow {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
    (F : Submodule R D) :
    (Algebra.adjoin R (F : Set D)).toSubmodule = ⨆ n : ℕ, F ^ n := by
  apply le_antisymm
  · let S : Subalgebra R D :=
      { carrier := (⨆ n : ℕ, F ^ n : Submodule R D)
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
            (le_iSup (fun k ↦ F ^ k) 0 (Submodule.one_le.mp le_rfl)) }
    exact Algebra.adjoin_le (S := S) fun _ hx ↦ le_iSup_of_le 1 (pow_one F).ge hx
  · refine iSup_le fun n ↦ ?_
    induction n with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      exact (Algebra.adjoin R (F : Set D)).one_mem
    | succ n ih =>
      rw [pow_succ, Submodule.mul_le]
      intro x hx y hy
      exact (Algebra.adjoin R (F : Set D)).mul_mem (ih hx) (Algebra.subset_adjoin hy)

/-- Binomial expansion `(1 + ϖ • c) ^ m * (1 + ϖ • g) = 1 + ϖ • (g + m • c + ϖ • Φ)` with remainder
`Φ` in `T ^ (m + 1)` whenever `1, g, c ∈ T`. -/
theorem exists_binom_remainder {R S M : Type*} [CommRing R] [CommRing S] [CommRing M]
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

/-- Express any element of `span S (κ '' N) ^ (ℓ + 1) ⊔ span S (κ '' P) * span S (κ '' Q)` as an
`S`-linear combination of `κ '' e` when `N ^ (ℓ + 1)` and `P * Q` lie in `span R e`. -/
theorem exists_sum_smul_eq_of_mem_sup {R S D E : Type*} [CommRing R] [CommRing S] [CommRing D]
    [CommRing E] [Algebra R D] [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    (κ : D →ₐ[R] E) {e : Finset D} {N P Q : Submodule R D} {ℓ : ℕ}
    (hN : N ^ (ℓ + 1) ≤ span R (e : Set D)) (hPQ : P * Q ≤ span R (e : Set D)) {Ψ : E}
    (hΨ : Ψ ∈ span S (κ '' (N : Set D)) ^ (ℓ + 1) ⊔
      span S (κ '' (P : Set D)) * span S (κ '' (Q : Set D))) :
    ∃ p : e → S, ∑ k : e, p k • κ k = Ψ := by
  have h_le : span S (κ '' (N : Set D)) ^ (ℓ + 1) ⊔
      span S (κ '' (P : Set D)) * span S (κ '' (Q : Set D)) ≤
      span S (κ '' (span R (e : Set D) : Set D)) := by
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
  have h_img : span S (κ '' (span R (e : Set D) : Set D)) ≤ span S (κ '' (e : Set D)) := by
    have hmap : κ '' (span R (e : Set D) : Set D) ⊆ (span R (κ '' (e : Set D)) : Set E) := by
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.span_induction (fun w hw ↦ subset_span ⟨w, hw, rfl⟩) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun r _ _ ha ↦ by rw [map_smul]; exact smul_mem _ r ha) hz
    exact (Submodule.span_mono hmap).trans (Submodule.span_span_of_tower R _ _).le
  exact (Submodule.mem_span_image_finset_iff_exists_fun _).mp (h_img (h_le hΨ))

end Submodule
