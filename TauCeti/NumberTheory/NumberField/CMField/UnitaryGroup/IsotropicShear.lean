/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.IsotropicShear
public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Isotropic shears of the finite adelic unitary group of a CM field

Let `E` be a CM field with integral finite adeles `Ô`, and let `A` be a finite set of finite places.
This file provides the two ingredients of an isotropic shear `1 + z x x*` of the finite adelic
unitary group `G_f(m)` that is large exactly at the places of `A ∪ conj A`:

* an isotropic frame `x` over `Ô`: if `E` contains a primitive fourth and a primitive seventh
  root of unity, then `-1 = conj ν · ν` for a unit `ν` of `Ô`, and `2 |n| ≤ |m|` gives an `m × n`
  matrix `x` over `Ô` with `x* x = 0`, `n` of whose rows form the identity matrix
  (`NumberField.IsCMField.exists_integral_isotropic_frame`);
* a skew finite adele `z` (`conj z = -z`) that vanishes outside `A ∪ conj A` and has valuation
  `> 1` at every place of `A ∪ conj A`
  (`NumberField.IsCMField.exists_star_eq_neg_and_one_lt_valued`).

The shear is then `1` at every place outside `A ∪ conj A`
(`TauCeti.finiteAdelicUnitaryGroup.isotropicShear_mem_supportedOn`).

## Main results

* `NumberField.IsCMField.exists_integral_isotropic_frame`: an isotropic frame over `Ô`.
* `NumberField.IsCMField.exists_star_eq_neg_and_one_lt_valued`: a skew finite adele supported on
  `A ∪ conj A` and of valuation `> 1` there.
* `TauCeti.finiteAdelicUnitaryGroup.isotropicShear_mem_supportedOn`: an isotropic shear by a skew
  adele supported on `S` is supported on `S`.

## Attribution

Adapted from `New.SiegelWeil.exists_skew_adele` and `New.SiegelWeil.isotropicShear_mem_supportedOn`
in `src/Lib/SiegelWeil/RallisInner/DualDatum.lean`, and from
`New.SiegelWeil.exists_integral_isotropic_frame` in `src/Lib/SiegelWeil/RallisInner/Doubling.lean`,
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`, which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **An integral isotropic frame.** If `E` contains a primitive fourth and a primitive seventh
root of unity and `2 |n| ≤ |m|`, there is an `m × n` matrix `x` over the integral finite adeles `Ô`
with `x* x = 0`, some `n` of whose rows form the identity matrix. -/
theorem exists_integral_isotropic_frame {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (h_rank : 2 * Fintype.card n ≤ Fintype.card m) :
    ∃ x : Matrix m n 𝔸ᶠ[E], (∀ i j, x i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      xᴴ * x = 0 ∧ ∃ u : n ↪ m, ∀ i, x (u i) = Pi.single i 1 := by
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  obtain ⟨x, hx, hx_iso, hu⟩ :=
    TauCeti.exists_isotropic_frame (coe_star_mul_self_eq_neg_one hν) h_rank
  refine ⟨x, fun i j ↦ ?_, hx_iso, hu⟩
  rcases hx i j with h | h | h <;> rw [h]
  exacts [zero_mem _, one_mem _, (ν : FiniteAdeleRing.integralAdeles (𝓞 E) E).property]

open FiniteAdeleRing in
/-- **A large skew adele.** For a finite set `A` of finite places there is a finite adele `z` with
`conj z = -z` that vanishes outside `A ∪ conj A` and has valuation `> 1` at every place of
`A ∪ conj A`. -/
theorem exists_star_eq_neg_and_one_lt_valued {A : Set (HeightOneSpectrum (𝓞 E))}
    (hA : A.Finite) :
    ∃ z : 𝔸ᶠ[E], star z = -z ∧ (∀ w ∉ A ∪ conjPlace ⁻¹' A, z w = 0) ∧
      ∀ w ∈ A ∪ conjPlace ⁻¹' A, 1 < Valued.v (z w) := by
  classical
  -- a nonzero skew element `j = y - conj y` of `E`
  obtain ⟨y, hy⟩ : ∃ y : E, star y ≠ y := by
    by_contra! h
    exact complexConj_ne_one E (AlgEquiv.ext fun y ↦ by
      rw [← star_eq_complexConj, h, AlgEquiv.one_apply])
  set j := y - star y
  have hj : star j = -j := by rw [star_sub, star_star, neg_sub]
  have hj₀ : j ≠ 0 := sub_ne_zero.2 hy.symm
  set T := A ∪ conjPlace ⁻¹' A
  have : Finite T :=
    (hA.union (hA.preimage (Function.Involutive.injective (f := conjPlace (E := E))
      conjPlace_conjPlace).injOn)).to_subtype
  -- `z = e_T j / N`, where `N` carries `(ϖ_w j)⁻¹` into `Ô` at each `w ∈ T`, so that
  -- `|N|_w ≤ |ϖ_w j|_w < |j|_w`
  choose ϖ hϖ using fun w : HeightOneSpectrum (𝓞 E) ↦ exists_unit_valued_eq_exp E w (-1)
  obtain ⟨N, hN, h_int⟩ := NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles
    fun w : T ↦ single E w.val (((ϖ w.val : w.val.adicCompletion E)) *
      algebraMap E (w.val.adicCompletion E) j)⁻¹
  refine ⟨indicatorOne T * algebraMap E 𝔸ᶠ[E] (j / N), ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [star_mul', star_indicatorOne_union_preimage_conjPlace, ← algebraMap_star_comm, star_div₀,
      hj, star_natCast, neg_div, map_neg, mul_neg]
  · rw [FiniteAdeleRing.mul_apply, indicatorOne_apply_of_notMem hw, zero_mul]
  · set φ := algebraMap E (w.adicCompletion E)
    have hj' : φ j ≠ 0 := (map_ne_zero φ).2 hj₀
    have hN' : (N : w.adicCompletion E) ≠ 0 := by
      rw [← map_natCast φ]
      exact (map_ne_zero φ).2 (Nat.cast_ne_zero.2 hN)
    have hNw : (N : 𝔸ᶠ[E]) w = (N : w.adicCompletion E) :=
      (proj_apply (K := E) w (N : 𝔸ᶠ[E])).symm.trans (map_natCast _ N)
    have h_w := (mul_single_inv_mem_integralAdeles_iff
      (mul_ne_zero (ϖ w).ne_zero hj') (N : 𝔸ᶠ[E])).1 (h_int ⟨w, hw⟩)
    rw [hNw, map_mul, hϖ] at h_w
    rw [FiniteAdeleRing.mul_apply, indicatorOne_apply_of_mem hw, one_mul,
      algebraMap_apply_eq_algebraMap, map_div₀, map_natCast, map_div₀,
      lt_div_iff₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hN')), one_mul]
    exact h_w.trans_lt (mul_lt_of_lt_one_left
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hj'))
      (WithZero.exp_lt_one_iff.2 (by norm_num)))

end NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {m n : Type*} [Fintype m]
  [DecidableEq m] [Fintype n]

/-- An isotropic shear `1 + z x x*` by a skew finite adele `z` that vanishes outside `S` is
supported on `S`: it is `1` at every place outside `S`. -/
theorem isotropicShear_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))} {z : 𝔸ᶠ[E]}
    (hz : star z = -z) (hz_supp : ∀ w ∉ S, z w = 0) {x : Matrix m n 𝔸ᶠ[E]} (hx : xᴴ * x = 0) :
    (isotropicShear hz hx : finiteAdelicUnitaryGroup E m) ∈ supportedOn E m S := by
  refine mem_supportedOn_iff.2 fun w hw ↦ GeneralLinearGroup.ext fun i j ↦ ?_
  rw [proj_apply, coe_isotropicShear]
  simp [Matrix.one_apply, hz_supp w hw, apply_ite (fun y : 𝔸ᶠ[E] ↦ y w)]

end TauCeti.finiteAdelicUnitaryGroup
