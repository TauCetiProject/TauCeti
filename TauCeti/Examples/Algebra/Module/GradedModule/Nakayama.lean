/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Graded Nakayama fails for submodules that are not homogeneous

`Submodule.IsHomogeneous.eq_top_of_sup_smul_eq_top` says that a homogeneous submodule `N` of a
graded module `L` with finitely generated pieces is all of `L` as soon as `N + I • L = L`, for an
ideal `I` in the Jacobson radical. Here `L` need not be finitely generated, and then homogeneity
of `N` cannot be dropped.

Let `v` be an element of a commutative ring `R`, let `L = ⨁_(n ≥ 0) R eₙ`, graded by `n`, and let
`N` be the submodule spanned by the elements `eₙ − v eₙ₊₁`. Then `N + vL = L`, whatever `v` is.
But `e₀ ∈ N` only if `v` is nilpotent: the linear map from `L` to the localization `R[1/v]` with
`eₙ ↦ v⁻ⁿ` vanishes on `N` and sends `e₀` to `1`. So if `v` is not nilpotent, for example if `R` is
a discrete valuation ring with uniformizer `v`, then `N ≠ L`.

The module `L` is realised as the additive monoid algebra `R[ℕ]`, with Mathlib's grading
`AddMonoidAlgebra.grade`, whose pieces are free of rank one; `eₙ` is `AddMonoidAlgebra.single n 1`.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.GradedNakayamaChecks

variable {R : Type*} [CommRing R] (v : R)

/-- The submodule of `⨁ₙ R eₙ` spanned by the elements `eₙ − v eₙ₊₁`. -/
noncomputable def telescopeSubmodule : Submodule R R[ℕ] :=
  Submodule.span R (Set.range fun n : ℕ ↦ single n (1 : R) - v • single (n + 1) (1 : R))

theorem single_sub_smul_single_mem (n : ℕ) :
    single n (1 : R) - v • single (n + 1) (1 : R) ∈ telescopeSubmodule v :=
  Submodule.subset_span ⟨n, rfl⟩

/-- The submodule spanned by the `eₙ − v eₙ₊₁` is everything modulo `v`. -/
theorem telescopeSubmodule_sup_smul_top :
    telescopeSubmodule v ⊔ Ideal.span {v} • (⊤ : Submodule R R[ℕ]) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single n r =>
    have h : single n r = r • (single n (1 : R) - v • single (n + 1) (1 : R)) +
        v • r • single (n + 1) (1 : R) := by
      rw [smul_sub, smul_comm v r, sub_add_cancel, smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ r (single_sub_smul_single_mem v n))
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self v) trivial)

/-- Modulo the elements `eₙ − v eₙ₊₁`, the vector `e₀` is `vⁿ eₙ`. -/
theorem single_zero_sub_pow_smul_single_mem (n : ℕ) :
    single 0 (1 : R) - v ^ n • single n (1 : R) ∈ telescopeSubmodule v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := add_mem ih (Submodule.smul_mem _ (v ^ n) (single_sub_smul_single_mem v n))
    rwa [smul_sub, sub_add_sub_cancel, smul_smul, ← pow_succ] at h

/-- The vector `e₀` lies in the span of the `eₙ − v eₙ₊₁` exactly when `v` is nilpotent. -/
theorem single_zero_mem_telescopeSubmodule_iff :
    single 0 (1 : R) ∈ telescopeSubmodule v ↔ IsNilpotent v := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · -- `φ` is the map to `R[1/v]` with `φ eₙ = v⁻ⁿ`.
    let A := Localization.Away v
    let u : A := IsLocalization.Away.invSelf v
    have hu : algebraMap R A v * u = 1 := IsLocalization.Away.mul_invSelf v
    let φ : R[ℕ] →ₐ[R] A := AddMonoidAlgebra.lift R A ℕ (powersHom A u)
    have hφ (n : ℕ) : φ (single n 1) = u ^ n := by simp [φ]
    have hle : telescopeSubmodule v ≤ LinearMap.ker φ.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro - ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, hφ, hφ,
        Algebra.smul_def, pow_succ', ← mul_assoc, hu, one_mul, sub_self]
    have h1 : algebraMap R A 1 = algebraMap R A 0 := by
      have h0 := hle h
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, hφ, pow_zero] at h0
      rw [map_one, map_zero, h0]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers v) A).1 h1
    exact ⟨n, by simpa using hn⟩
  · have h := single_zero_sub_pow_smul_single_mem v n
    rwa [hn, zero_smul, sub_zero] at h

variable {v}

/-- **Homogeneity cannot be dropped from the graded Nakayama lemma**: if `v` is not nilpotent, the
span of the `eₙ − v eₙ₊₁` is a proper submodule, although it is everything modulo `v`. -/
theorem telescopeSubmodule_ne_top (hv : ¬ IsNilpotent v) : telescopeSubmodule v ≠ ⊤ :=
  fun h ↦ hv ((single_zero_mem_telescopeSubmodule_iff v).1 (h ▸ Submodule.mem_top))

/-- If `v` is not nilpotent, the span of the `eₙ − v eₙ₊₁` is not homogeneous: it does not
contain the component `e₀` of its element `e₀ − v e₁`. -/
theorem not_isHomogeneous_telescopeSubmodule (hv : ¬ IsNilpotent v) :
    ¬ (telescopeSubmodule v).IsHomogeneous (grade R : ℕ → Submodule R R[ℕ]) := by
  intro h
  refine hv ((single_zero_mem_telescopeSubmodule_iff v).1 ?_)
  simpa using h 0 (single_sub_smul_single_mem v 0)

/-- The failure over a local domain: for a nonzero `v` in the maximal ideal, all hypotheses of the
graded Nakayama lemma except homogeneity hold for the span of the `eₙ − v eₙ₊₁`, and its conclusion
fails. This applies to the uniformizer of a discrete valuation ring. -/
theorem exists_sup_smul_eq_top_and_ne_top [IsLocalRing R] [IsDomain R]
    (hv : v ∈ IsLocalRing.maximalIdeal R) (hv0 : v ≠ 0) :
    ∃ N : Submodule R R[ℕ], (∀ i, (grade R i : Submodule R R[ℕ]).FG) ∧
      Ideal.span {v} ≤ Ring.jacobson R ∧ N ⊔ Ideal.span {v} • ⊤ = ⊤ ∧ N ≠ ⊤ := by
  refine ⟨telescopeSubmodule v, fun i ↦ ?_, ?_, telescopeSubmodule_sup_smul_top v,
    telescopeSubmodule_ne_top (isNilpotent_iff_eq_zero.not.2 hv0)⟩
  · rw [grade_eq_lsingle_range, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact (Ideal.span_singleton_le_iff_mem _).2 hv

end TauCeti.GradedNakayamaChecks
