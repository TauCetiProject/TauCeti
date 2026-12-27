/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.WeilData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Covolume
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.ThetaProduct.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale.Criterion

/-!
# Uniform vacuum scales across the cyclotomic host tower

Fix parameters `P : TauCeti.OneSidedBound.Parameters` with quadratic base `K = ℚ(√-d)`. At each
tower level `s`, the cyclotomic host `E = P.hostField s = K(ζ_{q₁})` carries Weil data
`W = P.hostWeilData s`. This file constructs a single natural number `P.vacuumBoundConst`,
depending only on `P` and independent of the level `s`, such that at every level `s` every
lattice-invariant continuous linear form `θ` on the rank-one standard space of data admits a
vacuum scale (`TauCeti.WeilData.IsVacuumScale`) for the bound `exp (P.vacuumBoundConst * q₁(s)²)`
(`TauCeti.OneSidedBound.Parameters.exists_isVacuumScale_hostWeilData`).

The construction fixes a CM lattice `(L, t, a₁)` with lattice `Ω₀ (ℤ + ℤ ω)` and covolume
`‖Ω₀‖² √d / 2` (`PeriodPair.exists_isCMLattice_mem_lattice_iff`). At level `s`, repeating the
tight frame of the powers `ζ^k` (`k < q₁`) `q₁` times gives a tight frame of `q₁²` vectors of
bound `q₁²`
(`TauCeti.OneSidedBound.Parameters.exists_isResolutionProduct_pow_prod_of_isPrimitiveRoot`),
so the scale `b = Ω₀ / q₁` matches the covolume of `L` and `b · q₁ = Ω₀ ∈ L.lattice`. The
resulting resolution product `F` of degree-one theta sections `L.translatedTheta t` has
`θ(F) = 1` (hence `F ≠ 0`), is invariant under signed translations along `q₁ · 𝔞₀`, has
ultrametrically integral finite-point values (since `‖ι(a₁⁴ - 64)‖ = 1`), and has conjugates at
finite points bounded by `exp(⌈M⌉₊) ^ (q₁²)`
(`TauCeti.OneSidedBound.Parameters.norm_map_apply_finVec_le_of_isResolutionProduct`), where `M`
is the uniform bound over all CM lattices for `d` on the conjugates of torsion translates of
`L.translatedTheta t` at `0`
(`PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le`). For `θ = 0`
the scale `1` works directly; for `θ ≠ 0`, `θ` is a nonzero multiple of a theta functional so its
entire theta map is injective. Applying `TauCeti.WeilData.exists_isVacuumScale_of_forall_norm_le`
with `δ = q₁` and `N = q₁²`, together with `(q₁²)^φ(q₁) ≤ exp(2 q₁²)`, yields the uniform
constant `⌈M⌉₊ + 2`.

## Main definitions and results

* `TauCeti.OneSidedBound.Parameters.vacuumBoundConst`: the uniform natural-number constant `C`
  depending only on `P`.
* `TauCeti.OneSidedBound.Parameters.exists_isVacuumScale_hostWeilData`: at every level `s`, every
  rank-one standard space of data for `P.hostWeilData s` and lattice-invariant form `θ` has a
  vacuum scale with constant `P.vacuumBoundConst` at level `P.q₁ s`.

## Provenance

Adapted from `New.Parameters.sq_q₁_pow_card_infinitePlace_le`,
`New.Parameters.exists_mul_vacElem_integral_bounded`, and `New.Parameters.vacuumBoundConst` in
`grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
theta functional is fixed on `Unit`, integrality is stated through `p`-adic embeddings, and
conjugates are taken over `K`; here the rank-one index type and lattice-invariant form are
parameters, and the output is `TauCeti.WeilData.IsVacuumScale`.
-/

public section

noncomputable section

open Complex NumberField IsDedekindDomain.FiniteAdeleRing TauCeti.WeilData
  TauCeti.GlobalNumberFields
open scoped ComplexConjugate Pointwise nonZeroDivisors NumberField.AdeleRing

namespace TauCeti.OneSidedBound.Parameters

/-- The uniform natural-number constant `C` (depending only on `P`, independent of the tower level
`s`) such that at every level `s`, the rank-one standard space of data for `P.hostWeilData s`
admits a vacuum scale with conjugate bound `exp (C * q₁(s)²)`. -/
def vacuumBoundConst (P : Parameters) : ℕ :=
  ⌈(PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
    P.prime_d.squarefree P.d_mod_eight).choose⌉₊ + 2

/-- For a rank-one index type `n`,
`(q₁(s)²) ^ #(InfinitePlace (P.hostField s) × n) ≤ exp(2 q₁²)`. -/
private theorem sq_q₁_pow_card_infinitePlace_le (P : Parameters) (s : ℕ) {n : Type*} [Fintype n]
    (hn : Fintype.card n = 1) :
    (((P.q₁ s ^ 2) ^ Fintype.card (InfinitePlace (P.hostField s) × n) : ℕ) : ℝ) ≤
      Real.exp (2 * (P.q₁ s : ℝ) ^ 2) := by
  have hf : Fintype.card (InfinitePlace (P.hostField s) × n) ≤ P.q₁ s := by
    rw [Fintype.card_prod, hn, mul_one, Fintype.card_congr (P.hostPlaceEquiv s),
      ZMod.card_units_eq_totient]
    exact Nat.totient_le _
  have h1 : (1 : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast P.q₁_pos s : (1 : ℝ) ≤ P.q₁ s)
  have hexp : (P.q₁ s : ℝ) ≤ Real.exp (P.q₁ s) := by
    linarith [Real.add_one_le_exp (P.q₁ s : ℝ)]
  calc
    (((P.q₁ s ^ 2) ^ Fintype.card (InfinitePlace (P.hostField s) × n) : ℕ) : ℝ)
        = ((P.q₁ s : ℝ) ^ 2) ^ Fintype.card (InfinitePlace (P.hostField s) × n) := by push_cast; rfl
    _ ≤ ((P.q₁ s : ℝ) ^ 2) ^ P.q₁ s := pow_le_pow_right₀ h1 hf
    _ = (P.q₁ s : ℝ) ^ (2 * P.q₁ s) := by rw [← pow_mul]
    _ ≤ Real.exp (P.q₁ s) ^ (2 * P.q₁ s) := pow_le_pow_left₀ (by positivity) hexp _
    _ = Real.exp (2 * (P.q₁ s : ℝ) ^ 2) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring

/-- Every nonzero lattice-invariant form on the standard space of data has an injective entire
theta map, because it is a nonzero scalar multiple of a theta functional. -/
private theorem entireThetaHom_injective_of_ne_zero (P : Parameters) (s : ℕ) {n : Type*}
    [Fintype n] [DecidableEq n] {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ) (hθ0 : θ ≠ 0) :
    Function.Injective ((P.hostWeilData s).entireThetaHom θ) := by
  obtain ⟨ν, θ₀, _, _, hθ₀⟩ :=
    (P.hostWeilData s).exists_isProbabilityMeasure_isThetaFunctional
      (FramedHermitianSpace.standard (P.hostField s) n)
  obtain ⟨k, hk, rfl⟩ := hθ₀.exists_ne_zero_eq_smul
    ((P.hostWeilData s).isSelfDualLattice_rationalVectors _) hθ hθ0
  intro f₁ f₂ hf
  refine (P.hostWeilData s).entireThetaHom_injective _ hθ₀ (funext fun y ↦ ?_)
  have hy := congrFun hf y
  simp only [entireThetaHom_apply, entireTheta_apply, _root_.smul_apply, smul_eq_mul,
    mul_assoc] at hy ⊢
  exact mul_left_cancel₀ hk hy

/-- For a CM lattice `L` with covolume `‖Ω₀‖² √d / 2`, the scale `Ω₀ / q₁(s)` matches the
`q₁(s)`-fold repeated cyclotomic frame of bound `q₁(s)²`. -/
private theorem covolume_eq_repeated_frame (P : Parameters) (s : ℕ) {L : PeriodPair} {Ω₀ : ℂ}
    (hcov : ZLattice.covolume L.lattice = ‖Ω₀‖ ^ 2 * (√(P.d : ℝ) / 2))
    (τ : InfinitePlace (P.hostField s)) :
    ZLattice.covolume L.lattice =
      ‖Ω₀ / (P.q₁ s : ℂ)‖ ^ 2 * ((Fintype.card (Fin (P.q₁ s)) : ℝ) * (P.q₁ s : ℝ)) /
        (2 * τ (P.hostWeilData s).j) := by
  have hτj : τ (P.hostWeilData s).j = 1 / √(P.d : ℝ) := by
    rw [← (P.hostWeilData s).im_embedding_j τ,
      P.apply_hostWeilData_j s ((P.hostCMType s).embedding_mem τ),
      Complex.div_ofReal_im, Complex.I_im]
  have hq₁_pos : (0 : ℝ) < P.q₁ s := by exact_mod_cast P.q₁_pos s
  rw [hcov, hτj, Fintype.card_fin, norm_div, Complex.norm_natCast, div_pow, ← sq,
    div_mul_cancel₀ _ (by positivity)]
  field_simp

/-- **Uniform vacuum scales across the cyclotomic host tower.** At every tower level `s`, for every
rank-one index type `n` and every lattice-invariant continuous linear form `θ` on the standard
space of data for `P.hostWeilData s`, there exists a vacuum scale `c` with the level-independent
constant `P.vacuumBoundConst`. -/
theorem exists_isVacuumScale_hostWeilData (P : Parameters) (s : ℕ) {n : Type*} [Fintype n]
    [DecidableEq n] (hn : Fintype.card n = 1)
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ) :
    ∃ c : ℂ, (P.hostWeilData s).IsVacuumScale θ (P.vacuumBoundConst : ℝ) (P.q₁ s : ℝ) c := by
  by_cases hθ0 : θ = 0
  · refine ⟨1, one_ne_zero, fun x ↦ by simp [hθ0, isIntegral_zero],
      fun σ x ↦ by simp [hθ0, Real.exp_nonneg]⟩
  have hinj := P.entireThetaHom_injective_of_ne_zero s hθ hθ0
  set M : ℝ := (PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
    P.prime_d.squarefree P.d_mod_eight).choose
  obtain ⟨L, t, a₁, Ω₀, hC, -, hlat, hcov⟩ :=
    PeriodPair.exists_isCMLattice_mem_lattice_iff (d := P.d) (by have := P.d_mod_eight; omega)
  have hne : (P.hostWeilData s).entireTheta θ ((P.hostWeilData s).dataVacuum 1) ≠ 0 := by
    rw [← entireThetaHom_apply]
    exact (map_ne_zero_iff _ hinj).2 ((P.hostWeilData s).dataVacuum_ne_zero 1)
  have hδ : ((P.q₁ s : ℕ) : P.baseField) ≠ 0 := Nat.cast_ne_zero.mpr (P.q₁_pos s).ne'
  have hperiod : (Ω₀ / (P.q₁ s : ℂ)) * conj (((P.q₁ s : ℕ) : P.baseField) : ℂ) ∈ L.lattice := by
    rw [show (Ω₀ / (P.q₁ s : ℂ)) * conj (((P.q₁ s : ℕ) : P.baseField) : ℂ) = Ω₀ by
      simp [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (P.q₁_pos s).ne' : (P.q₁ s : ℂ) ≠ 0)], hlat]
    exact ⟨1, 0, by simp⟩
  obtain ⟨F, hF, hinv, hint⟩ := P.exists_isResolutionProduct_pow_prod_of_isPrimitiveRoot s
    (κ := Fin (P.q₁ s)) hC.isCMPoint hC.isNormalizedPointed (P.isPrimitiveRoot_hostRoot s)
    (P.covolume_eq_repeated_frame s hcov) hθ hne hδ hperiod
  have hF0 : F ≠ 0 := fun hzero ↦ by
    have h0 := hF.theta_translate 0
    simp only [hzero, map_zero, Matrix.mulVec_zero, Pi.zero_apply, neg_zero, one_nsmul,
      AppellHumbertData.twistedTranslate_zero, PeriodPair.monomialSection_apply, pow_one, pow_zero,
      mul_one, L.translatedTheta_zero hC.isNormalizedPointed.notMem, Finset.prod_const_one] at h0
    exact zero_ne_one h0
  refine (P.hostWeilData s).exists_isVacuumScale_of_forall_norm_le hθ hinj
    (δ := ((P.q₁ s : ℕ) : P.hostField s)) (N := P.q₁ s ^ 2)
    (pow_ne_zero 2 (P.q₁_pos s).ne') (by rw [map_natCast]; exact natCast_mem _ _)
    (by simp [sq]) hF0
    ((P.hostWeilData s).differentiable_entireTheta θ
      ((P.hostWeilData s).projReal_eq_self_of_mem_finitePart 1 hF.mem_finitePart))
    (by
      rintro γ ⟨γ₀, hγ₀, rfl⟩
      rw [← map_natCast (algebraMap P.baseField (P.hostField s)) (P.q₁ s)]
      exact hinv γ₀ hγ₀)
    (B := Real.exp (⌈M⌉₊ : ℝ) ^ (P.q₁ s ^ 2))
    (fun σ x ↦ (show Fintype.card ((Fin (P.q₁ s) × Fin (P.q₁ s)) × n) = P.q₁ s ^ 2 by
      simp [hn, sq]) ▸ P.norm_map_apply_finVec_le_of_isResolutionProduct s hC hF
      (fun γ i ↦ P.frameMatrix_mulVec_realImage_mem_torsionPoints s
        (P.baseField_int_mul_mem_lattice hC.isCMPoint) hδ hperiod i) σ x)
    (fun p _ ι x ↦ hint (PadicAlgCl p) (ι : ℂ →+* PadicAlgCl p)
      (hC.norm_map_pow_four_sub_sixty_four_eq_one P.d_mod_eight P.prime_d.squarefree _) x) ?_
  calc
    (((P.q₁ s ^ 2) ^ Fintype.card (InfinitePlace (P.hostField s) × n) : ℕ) : ℝ) *
        Real.exp (⌈M⌉₊ : ℝ) ^ (P.q₁ s ^ 2)
      ≤ Real.exp (2 * (P.q₁ s : ℝ) ^ 2) * Real.exp (⌈M⌉₊ : ℝ) ^ (P.q₁ s ^ 2) :=
        mul_le_mul_of_nonneg_right (P.sq_q₁_pow_card_infinitePlace_le s hn) (by positivity)
    _ = Real.exp ((P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, vacuumBoundConst]
        congr 1; dsimp only [M]; push_cast; ring

end TauCeti.OneSidedBound.Parameters
