/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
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
`eₙ ↦ v⁻ⁿ` vanishes on `N` and sends `e₀` to `1`. So if `v` is not nilpotent, then `N ≠ L`. If `v`
also lies in the Jacobson radical, for example if `R` is a discrete valuation ring with uniformizer
`v`, then all hypotheses of the lemma except homogeneity hold for `N`, and its conclusion fails.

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

theorem telescopeSubmodule_eq_span : telescopeSubmodule v =
    Submodule.span R (Set.range fun n : ℕ ↦ single n (1 : R) - v • single (n + 1) (1 : R)) := (rfl)

variable {v} in
/-- A submodule contains `telescopeSubmodule v` exactly when it contains every `eₙ − v eₙ₊₁`. -/
theorem telescopeSubmodule_le_iff {P : Submodule R R[ℕ]} :
    telescopeSubmodule v ≤ P ↔ ∀ n, single n (1 : R) - v • single (n + 1) (1 : R) ∈ P := by
  rw [telescopeSubmodule_eq_span, Submodule.span_le, Set.range_subset_iff]
  rfl

variable {v} in
/-- The elements of `telescopeSubmodule v` are the finite sums `∑ₙ cₙ (eₙ − v eₙ₊₁)`. -/
theorem mem_telescopeSubmodule_iff {x : R[ℕ]} : x ∈ telescopeSubmodule v ↔
    ∃ c : ℕ →₀ R, (c.sum fun n r ↦ r • (single n (1 : R) - v • single (n + 1) (1 : R))) = x := by
  rw [telescopeSubmodule_eq_span, Finsupp.mem_span_range_iff_exists_finsupp]

theorem single_sub_smul_single_mem (n : ℕ) :
    single n (1 : R) - v • single (n + 1) (1 : R) ∈ telescopeSubmodule v :=
  Submodule.subset_span ⟨n, rfl⟩

/-- The submodule spanned by the `eₙ − v eₙ₊₁` is everything modulo `v`. -/
theorem telescopeSubmodule_sup_smul_eq_top :
    telescopeSubmodule v ⊔ Ideal.span {v} • (⊤ : Submodule R R[ℕ]) = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem (AddMonoidAlgebra.basis ℕ R)).2 fun n ↦ ?_
  rw [AddMonoidAlgebra.basis_apply]
  have h := Submodule.add_mem_sup (single_sub_smul_single_mem v n)
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self v)
      (Submodule.mem_top (x := single (n + 1) (1 : R))))
  rwa [sub_add_cancel] at h

/-- Modulo the elements `eₙ − v eₙ₊₁`, the vector `e₀` is `vⁿ eₙ`. -/
theorem single_zero_sub_pow_smul_single_mem (n : ℕ) :
    single 0 (1 : R) - v ^ n • single n (1 : R) ∈ telescopeSubmodule v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := add_mem ih (Submodule.smul_mem _ (v ^ n) (single_sub_smul_single_mem v n))
    rwa [smul_sub, sub_add_sub_cancel, smul_smul, ← pow_succ] at h

/-- The vector `e₀` lies in the span of the `eₙ − v eₙ₊₁` exactly when `v` is nilpotent. -/
@[simp]
theorem single_zero_mem_telescopeSubmodule_iff :
    single 0 (1 : R) ∈ telescopeSubmodule v ↔ IsNilpotent v := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · -- `φ` is the map to `R[1/v]` with `φ eₙ = v⁻ⁿ`.
    let A := Localization.Away v
    let u : A := IsLocalization.Away.invSelf v
    have hu : algebraMap R A v * u = 1 := IsLocalization.Away.mul_invSelf v
    let φ : R[ℕ] →ₐ[R] A := AddMonoidAlgebra.lift R A ℕ (powersHom A u)
    have hφ (n : ℕ) : φ (single n 1) = u ^ n := by simp [φ]
    have hle : telescopeSubmodule v ≤ LinearMap.ker φ.toLinearMap :=
      telescopeSubmodule_le_iff.2 fun n ↦ by
        have hv : v • u ^ (n + 1) = u ^ n := by
          rw [Algebra.smul_def, pow_succ', ← mul_assoc, hu, one_mul]
        simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, hφ, hv, sub_self]
    have h0 : (1 : A) = 0 := by simpa [hφ] using hle h
    exact isNilpotent_iff_zero_mem_powers.2 <|
      (IsLocalization.subsingleton_iff (M := Submonoid.powers v) (S := A)).1
        (subsingleton_of_zero_eq_one h0.symm)
  · have h := single_zero_sub_pow_smul_single_mem v n
    rwa [hn, zero_smul, sub_zero] at h

variable {v}

/-- If `v` is not nilpotent, the span of the `eₙ − v eₙ₊₁` is a proper submodule, although it is
everything modulo `v`. -/
theorem telescopeSubmodule_ne_top (hv : ¬ IsNilpotent v) : telescopeSubmodule v ≠ ⊤ :=
  fun h ↦ hv ((single_zero_mem_telescopeSubmodule_iff v).1 (h ▸ Submodule.mem_top))

/-- If `v` is not nilpotent, the span of the `eₙ − v eₙ₊₁` is not homogeneous: it does not
contain the component `e₀` of its element `e₀ − v e₁`. -/
theorem not_isHomogeneous_telescopeSubmodule (hv : ¬ IsNilpotent v) :
    ¬ (telescopeSubmodule v).IsHomogeneous (grade R : ℕ → Submodule R R[ℕ]) := by
  intro h
  refine hv ((single_zero_mem_telescopeSubmodule_iff v).1 ?_)
  simpa using (h.mem_iff _).1 (single_sub_smul_single_mem v 0) 0

/-- **Homogeneity cannot be dropped from the graded Nakayama lemma**: if `v` lies in the Jacobson
radical and is not nilpotent, all hypotheses of `Submodule.IsHomogeneous.eq_top_of_sup_smul_eq_top`
except homogeneity hold for the span of the `eₙ − v eₙ₊₁`, and its conclusion fails. This applies to
the uniformizer of a discrete valuation ring. -/
theorem exists_sup_smul_eq_top_and_ne_top (hv : v ∈ Ring.jacobson R) (hv' : ¬ IsNilpotent v) :
    ∃ N : Submodule R R[ℕ], (∀ i, (grade R i : Submodule R R[ℕ]).FG) ∧
      Ideal.span {v} ≤ Ring.jacobson R ∧ N ⊔ Ideal.span {v} • ⊤ = ⊤ ∧ N ≠ ⊤ := by
  refine ⟨telescopeSubmodule v, fun i ↦ ?_, (Ideal.span_singleton_le_iff_mem _).2 hv,
    telescopeSubmodule_sup_smul_eq_top v, telescopeSubmodule_ne_top hv'⟩
  rw [grade_eq_lsingle_range]
  exact Submodule.fg_range _

end TauCeti.GradedNakayamaChecks
