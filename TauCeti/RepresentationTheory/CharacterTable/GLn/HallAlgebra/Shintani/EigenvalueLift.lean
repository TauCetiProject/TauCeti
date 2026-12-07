/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import Mathlib.Tactic.LinearCombination
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

/-!
# Shintani lifting of eigenvalue sums via rank induction

This file develops the rank-induction descent machinery for Shintani lifts in the Hall algebra of
`GL_n(k)` along a finite-field extension `k ⊆ k'`:

* `TauCeti.HallAlgebra.LiftsTo.exists_of_descendsTo`: if in every rank `m` some `Z`-linear
  combination of characters of `GL_m(k') ⋊ Gal(k'/k)` descends to `F : HallAlgebra k`, then `F`
  lifts to some `F' : HallAlgebra k'`.
* `TauCeti.HallAlgebra.LiftsTo.exists_add_eq_zero_of_pointwiseMul_moebius`,
  `TauCeti.HallAlgebra.LiftsTo.exists_neg_of_pointwiseMul_moebius`, and
  `TauCeti.HallAlgebra.LiftsTo.exists_of_pointwiseMul_moebius`: for any pair `F, B : HallAlgebra k`
  satisfying `F * constOne = -B` and `F = (B · μ) * constOne`, an `R`-lift of `F · μ` yields an
  `R`-lift of `-F` and hence of `B` by induction on the dimension.
* `TauCeti.HallAlgebra.exists_liftsTo_neg_greenCuspidal_of_pointwiseMul_moebius`,
  `TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius`, and
  `TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_mul_moebius`:
  specialization to Green's cuspidal function `C_η = greenCuspidal K η` and the eigenvalue sum
  `β_η = eigenvalueSum K η`, handling rank `0` automatically.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from `New.Lift.exists_lift_of_descendsTo`,
  `New.exists_lift_greenCuspidal_add_eq_zero`, and `New.exists_lift_brauerLift` in
  `src/Lib/LocalGL/Shintani/CosetDescent.lean` of grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix SemidirectProduct TauCeti TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {Z R k k' : Type*} [Field k] [Field k'] [Algebra k k']

/-- If in every rank `m` some `Z`-linear combination of characters of `GL_m(k') ⋊ Gal(k'/k)`
descends to `F : HallAlgebra k`, then `F` lifts to some `F' : HallAlgebra k'`. -/
theorem LiftsTo.exists_of_descendsTo [CommSemiring Z] [Algebra Z ℂ] {F : HallAlgebra k}
    (h : ∀ m : ℕ, ∃ Φ ∈ Submodule.span Z
        (Set.range (FDRep.character (G := GalSemidirect k k' (Fin m)))),
      DescendsTo (k := k) (k' := k') Φ F) :
    ∃ F' : HallAlgebra k', LiftsTo Z F F' := by
  choose Φ hΦ hdesc using h
  let f : ∀ m : ℕ, ClassFunction ℂ (GL (Fin m) k') := fun m ↦
    ⟨Φ m ∘ SemidirectProduct.inl, ClassFunction.mem_iff.mpr fun y c ↦
      apply_conj_of_mem_span_character
        (comp_mem_span_character SemidirectProduct.inl (hΦ m)) y c⟩
  refine ⟨ofClassFunction f, liftsTo_iff_forall.mpr fun m ↦ ?_⟩
  refine hasCommonLift_iff.mpr ⟨Φ m, hΦ m, hdesc m, descendsTo_self_iff.mpr ?_⟩
  rw [toClassFunction_ofClassFunction]
  rfl

section RankInduction

variable [Finite k] [Finite k'] [CommRing R] [Algebra R ℂ]

/-- **Rank-induction approximation for Shintani lifts.** Given `F, B : HallAlgebra k` with
`F * constOne = -B` and `F = (B · μ) * constOne`, if `F · μ` lifts over `R`, then for every
`N : ℕ` there is an `R`-liftable `J : HallAlgebra k` agreeing with `-F` on all classes of
dimension `< N`. -/
theorem LiftsTo.exists_add_eq_zero_of_pointwiseMul_moebius {F B E : HallAlgebra k}
    (hFB : F * HallAlgebra.constOne = -B) (hE : ∀ c, E c = B c * HallAlgebra.moebius c)
    (hF : F = E * HallAlgebra.constOne) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ F c * HallAlgebra.moebius c : HallAlgebra k) I) (N : ℕ) :
    ∃ (J : HallAlgebra k) (J' : HallAlgebra k'),
      LiftsTo R J J' ∧ ∀ c : SimilarityClass k, c.dim < N → (F + J : HallAlgebra k) c = 0 := by
  induction N with
  | zero => exact ⟨HallAlgebra.constOne, HallAlgebra.constOne, LiftsTo.constOne, nofun⟩
  | succ N ih =>
    obtain ⟨J, J', hJ, hJ_vanish⟩ := ih
    let A : HallAlgebra k := fun c ↦ F c * HallAlgebra.moebius c
    let D : HallAlgebra k :=
      fun c ↦ (J * HallAlgebra.constOne - J : HallAlgebra k) c * HallAlgebra.moebius c
    let D' : HallAlgebra k' :=
      fun c ↦ (J' * HallAlgebra.constOne - J' : HallAlgebra k') c * HallAlgebra.moebius c
    have hD : LiftsTo R D D' := ((hJ.mul LiftsTo.constOne).sub hJ).pointwiseMul_moebius
    refine ⟨(A - D) * HallAlgebra.constOne, (I - D') * HallAlgebra.constOne,
      (hI.sub hD).mul LiftsTo.constOne, fun c hc ↦ ?_⟩
    have h_add : F + (A - D) * HallAlgebra.constOne = (E + (A - D)) * HallAlgebra.constOne := by
      rw [add_mul, ← hF]
    rw [h_add]
    refine mul_apply_eq_zero_of_dim_lt (m := N + 1) (n := 0) (fun a ha ↦ ?_) nofun c hc
    have h0 : ((F + J) * (1 - HallAlgebra.constOne) ^ 1 : HallAlgebra k) a = 0 :=
      mul_apply_eq_zero_of_dim_lt hJ_vanish (one_sub_constOne_pow_apply_eq_zero 1) a ha
    rw [pow_one, mul_sub, mul_one, add_mul, hFB] at h0
    simp only [sub_eq_add_neg, HallAlgebra.add_apply, HallAlgebra.neg_apply, hE, A, D] at h0 ⊢
    linear_combination HallAlgebra.moebius a * h0

/-- Given `F, B : HallAlgebra k` with `F * constOne = -B` and `F = (B · μ) * constOne`, an
`R`-lift of `F · μ` yields an `R`-lift of `-F`. -/
theorem LiftsTo.exists_neg_of_pointwiseMul_moebius {F B E : HallAlgebra k}
    (hFB : F * HallAlgebra.constOne = -B) (hE : ∀ c, E c = B c * HallAlgebra.moebius c)
    (hF : F = E * HallAlgebra.constOne) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ F c * HallAlgebra.moebius c : HallAlgebra k) I) :
    ∃ C : HallAlgebra k', LiftsTo R (-F) C := by
  refine LiftsTo.exists_of_descendsTo fun m ↦ ?_
  obtain ⟨J, _, hJ, hJ0⟩ := hI.exists_add_eq_zero_of_pointwiseMul_moebius hFB hE hF (m + 1)
  obtain ⟨Φ, hΦ, hΦ_J, -⟩ := hasCommonLift_iff.mp (liftsTo_iff_forall.mp hJ m)
  refine ⟨Φ, hΦ, descendsTo_iff_forall.mpr fun σ hσ s γ hs hγ ↦ ?_⟩
  refine (descendsTo_iff_forall.mp hΦ_J σ hσ s γ hs hγ).trans ?_
  have h0 := hJ0 (ofEnd (Matrix.toLin' (γ : Matrix (Fin m) (Fin m) k))) (by simp)
  simp only [toClassFunction_apply, HallAlgebra.add_apply, HallAlgebra.neg_apply] at h0 ⊢
  linear_combination h0

/-- Given `F, B : HallAlgebra k` with `F * constOne = -B` and `F = (B · μ) * constOne`, an
`R`-lift of `F · μ` yields an `R`-lift of `B`. -/
theorem LiftsTo.exists_of_pointwiseMul_moebius {F B E : HallAlgebra k}
    (hFB : F * HallAlgebra.constOne = -B) (hE : ∀ c, E c = B c * HallAlgebra.moebius c)
    (hF : F = E * HallAlgebra.constOne) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ F c * HallAlgebra.moebius c : HallAlgebra k) I) :
    ∃ B' : HallAlgebra k', LiftsTo R B B' := by
  obtain ⟨C, hC⟩ := hI.exists_neg_of_pointwiseMul_moebius hFB hE hF
  exact ⟨C * HallAlgebra.constOne,
    by simpa only [neg_mul, hFB, neg_neg] using hC.mul LiftsTo.constOne⟩

variable {K : Type*} [Field K] [Algebra k K]

/-- If `C_η · μ` lifts over `R`, then `-C_η` lifts over `R`. -/
theorem exists_liftsTo_neg_greenCuspidal_of_pointwiseMul_moebius (η : K → ℂ) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k) I) :
    ∃ C : HallAlgebra k', LiftsTo R (-greenCuspidal K η : HallAlgebra k) C :=
  hI.exists_neg_of_pointwiseMul_moebius (greenCuspidal_mul_constOne (k := k) K η) (fun _ ↦ rfl)
    (greenCuspidal_eq_mul_constOne (k := k) K η fun _ ↦ rfl)

/-- If `C_η · μ` lifts over `R`, then the eigenvalue sum `β_η = eigenvalueSum K η` lifts over `R`.
-/
theorem exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius (η : K → ℂ) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k) I) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K η : HallAlgebra k) B :=
  hI.exists_of_pointwiseMul_moebius (greenCuspidal_mul_constOne (k := k) K η) (fun _ ↦ rfl)
    (greenCuspidal_eq_mul_constOne (k := k) K η fun _ ↦ rfl)

/-- If for every positive rank `m + 1` some `R`-linear combination of characters of
`GL_{m+1}(k') ⋊ Gal(k'/k)` descends to `C_η · μ`, then the eigenvalue sum `β_η = eigenvalueSum K η`
lifts over `R`. -/
theorem exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_mul_moebius (η : K → ℂ)
    (h : ∀ m : ℕ, ∃ Φ ∈ Submodule.span R
        (Set.range (FDRep.character (G := GalSemidirect k k' (Fin (m + 1))))),
      DescendsTo (k := k) (k' := k') Φ
        (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k)) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K η : HallAlgebra k) B := by
  obtain ⟨I, hI⟩ : ∃ I : HallAlgebra k',
      LiftsTo R (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k) I := by
    refine LiftsTo.exists_of_descendsTo ?_
    rintro (_ | m)
    · refine ⟨0, zero_mem _, descendsTo_iff_forall.mpr fun _ _ _ _ _ _ ↦ ?_⟩
      simp [toClassFunction_apply, greenCuspidal_eq_zero_of_dim_eq_zero K η]
    · exact h m
  exact exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius (k := k) (k' := k') (R := R) η hI

end RankInduction

end TauCeti.HallAlgebra
