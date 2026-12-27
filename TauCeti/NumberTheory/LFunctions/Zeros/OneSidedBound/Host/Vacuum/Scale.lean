/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.WeilData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Covolume
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Translate
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.TightFrameProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale.Criterion

/-!
# Uniform vacuum scales across the cyclotomic host tower

Fix parameters `P : TauCeti.OneSidedBound.Parameters` with quadratic base `K = ℚ(√-d)`. At each
tower level `s`, the cyclotomic host `E = P.hostField s = K(ζ_{q₁})` carries Weil data
`W = P.hostWeilData s`. This file constructs a single natural number `P.vacuumBoundConst`,
depending only on `P` and independent of the level `s`, such that at every level `s` every
lattice-invariant continuous linear form `θ` on the rank-one standard space of data with injective
entire theta map admits a vacuum scale (`TauCeti.WeilData.IsVacuumScale`) for the bound
`exp (P.vacuumBoundConst * q₁(s)²)`
(`TauCeti.OneSidedBound.Parameters.exists_isVacuumScale_hostWeilData`).

The construction fixes a CM lattice `(L, t, a₁)` with lattice `Ω₀ (ℤ + ℤ ω)` and covolume
`‖Ω₀‖² √d / 2` (`PeriodPair.exists_isCMLattice_mem_lattice_iff`). At level `s`, repeating the
tight frame of the powers `ζ^k` (`k < q₁`) `q₁` times gives a tight frame of `q₁²` vectors of
bound `q₁²`, so the scale `b = Ω₀ / q₁` matches the covolume of `L` and `b · q₁ = Ω₀ ∈ L.lattice`.
The resulting resolution product `F` of degree-one theta sections `L.translatedTheta t` has
`θ(F) = 1` (hence `F ≠ 0`), is invariant under signed translations along `q₁ · 𝔞₀`, has
ultrametrically integral finite-point values (since `‖ι(a₁⁴ - 64)‖ = 1`), and has conjugates at
finite points bounded by `exp(⌈M⌉₊) ^ (q₁²)`, where `M` is the uniform bound over all CM lattices
for `d` on the conjugates of torsion translates of `L.translatedTheta t` at `0`
(`PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le`). Applying
`TauCeti.WeilData.exists_isVacuumScale_of_forall_norm_le` with `δ = q₁` and `N = q₁²`, together
with `(q₁²)^φ(q₁) ≤ exp(2 q₁²)`, yields the uniform constant `⌈M⌉₊ + 2`.

## Main definitions and results

* `TauCeti.OneSidedBound.Parameters.vacuumBoundConst`: the uniform natural-number constant `C`
  depending only on `P`.
* `TauCeti.OneSidedBound.Parameters.exists_isVacuumScale_hostWeilData`: at every level `s`, every
  rank-one standard space of data for `P.hostWeilData s` and lattice-invariant form `θ` with
  injective entire theta map has a vacuum scale with constant `P.vacuumBoundConst` at level
  `P.q₁ s`.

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

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing TauCeti.WeilData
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

/-- Every power of `P.hostRoot s` is an algebraic integer and lies in the Weil fractional ideal
of `P.hostWeilData s`. -/
private theorem hostRoot_pow_mem_toFractionalIdeal (P : Parameters) (s k : ℕ) :
    P.hostRoot s ^ k ∈ (toFractionalIdeal (P.hostWeilData s).α :
      FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s)) := by
  have hint : IsIntegral ℤ (P.hostRoot s ^ k) :=
    ((P.isPrimitiveRoot_hostRoot s).isIntegral (A := ℤ) (P.q₁_pos s)).pow k
  exact algebraMap_mem_toFractionalIdeal_of_inv_mem_integralAdeles (P.hostWeilData s).α
    (by rw [P.hostWeilData_α s]
        exact inv_finiteWeilIdele_mem_integralAdeles (P.hostField s) (P.hostTraceOne s)
          (P.hostCyclotomicDerivative_ne_zero s))
    (⟨P.hostRoot s ^ k, hint⟩ : 𝓞 (P.hostField s))

/-- A CM lattice for `P.d` is stable under multiplication by integers of `P.baseField`. -/
private theorem baseField_int_mul_mem_lattice (P : Parameters) {L : PeriodPair} {t a₁ : ℂ}
    (hC : L.IsCMLattice P.d t a₁) (a : 𝓞 P.baseField) (l : ℂ) (hl : l ∈ L.lattice) :
    ((a : P.baseField) : ℂ) * l ∈ L.lattice := by
  obtain ⟨m, r, ha⟩ := (exists_map_ringOfIntegers_eq_iff_cmOmega P.finrank_baseField
    P.discr_baseField (by have := P.d_mod_eight; omega) (algebraMap P.baseField ℂ)
    ((a : P.baseField) : ℂ)).mp ⟨a, rfl⟩
  rw [ha, add_mul, mul_assoc]
  exact L.lattice.add_mem (by simpa [zsmul_eq_mul] using L.lattice.smul_mem m hl)
    (by simpa [zsmul_eq_mul] using L.lattice.smul_mem r (hC.isCMPoint.cmOmega_mul_mem hl))

/-- Repeated-frame resolution product of degree-one theta sections for `L` with lattice
`Ω₀ (ℤ + ℤ ω)` at scale `Ω₀ / q₁` and level `δ = q₁`. -/
private theorem exists_repeated_resolutionProduct (P : Parameters) (s : ℕ) {n : Type*} [Fintype n]
    [DecidableEq n] {L : PeriodPair} {t a₁ Ω₀ : ℂ} (hC : L.IsCMLattice P.d t a₁)
    (hlat : ∀ z, z ∈ L.lattice ↔ ∃ m n : ℤ, z = (m + n * cmOmega P.d) * Ω₀)
    (hcov : ZLattice.covolume L.lattice = ‖Ω₀‖ ^ 2 * (√(P.d : ℝ) / 2))
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ)
    (hne : (P.hostWeilData s).entireTheta θ ((P.hostWeilData s).dataVacuum 1) ≠ 0) :
    letI w : Fin (P.q₁ s) × Fin (P.q₁ s) → P.hostField s := fun i ↦ P.hostRoot s ^ (i.1 : ℕ)
    letI b : ℂ := Ω₀ / (P.q₁ s : ℂ)
    ∃ F : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ),
      (P.hostWeilData s).IsResolutionProduct L b w (fun _ ↦ 1) θ
        (fun _ ↦ L.monomialSection t a₁ 1 0 0) F ∧
      (∀ γ ∈ star ((P.q₁ s : ℕ) : P.hostField s) •
          ((P.hostWeilData s).idealLattice n : Set (n → P.hostField s)),
        ((P.hostWeilData s).semichar ((P.hostWeilData s).finImage γ) : ℂ) •
          ((P.hostWeilData s).thetaDatum n).twistedTranslate ((P.hostWeilData s).realImage γ)
            ((P.hostWeilData s).entireTheta θ F) = (P.hostWeilData s).entireTheta θ F) ∧
      (∀ (γ : n → P.hostField s) (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n),
        ((P.hostWeilData s).frameMatrix n b w *ᵥ (P.hostWeilData s).realImage γ) i ∈
          L.lattice.torsionPoints) := by
  classical
  let w : Fin (P.q₁ s) × Fin (P.q₁ s) → P.hostField s := fun i ↦ P.hostRoot s ^ (i.1 : ℕ)
  let b : ℂ := Ω₀ / (P.q₁ s : ℂ)
  have hq₁_ne : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P.q₁_pos s).ne'
  have hΛ := P.baseField_int_mul_mem_lattice hC
  have hδ : ((P.q₁ s : ℕ) : P.baseField) ≠ 0 := Nat.cast_ne_zero.mpr (P.q₁_pos s).ne'
  have hperiod : b * conj (((P.q₁ s : ℕ) : P.baseField) : ℂ) ∈ L.lattice := by
    rw [show b * conj (((P.q₁ s : ℕ) : P.baseField) : ℂ) = Ω₀ by
      simp [b, div_mul_cancel₀ _ hq₁_ne], hlat]
    exact ⟨1, 0, by simp⟩
  have hw : ∀ τ₁ τ₂ : InfinitePlace (P.hostField s),
      ∑ j : Fin (P.q₁ s) × Fin (P.q₁ s),
        ((1 : ℕ) : ℂ) * (P.hostCMType s).embedding τ₁ (w j) *
          conj ((P.hostCMType s).embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (((P.q₁ s : ℝ) ^ 2 : ℝ) : ℂ) else 0 := by
    intro τ₁ τ₂
    simp only [Nat.cast_one, one_mul, w, Fintype.sum_prod_type_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [P.sum_embedding_pow_mul_conj_of_isPrimitiveRoot s (P.isPrimitiveRoot_hostRoot s) τ₁ τ₂]
    split <;> push_cast <;> ring
  have harea : ∀ τ : InfinitePlace (P.hostField s),
      ZLattice.covolume L.lattice =
        ‖b‖ ^ 2 * ((P.q₁ s : ℝ) ^ 2) / (2 * τ (P.hostWeilData s).j) := by
    intro τ
    have hτj : τ (P.hostWeilData s).j = 1 / √(P.d : ℝ) := by
      rw [← (P.hostWeilData s).im_embedding_j τ,
        P.apply_hostWeilData_j s ((P.hostCMType s).embedding_mem τ),
        Complex.div_ofReal_im, Complex.I_im]
    have hq₁_pos : (0 : ℝ) < P.q₁ s := by exact_mod_cast P.q₁_pos s
    rw [hcov, hτj, norm_div, Complex.norm_natCast, div_pow, div_mul_cancel₀ _ (by positivity)]
    field_simp
  obtain ⟨F, hF, hinv⟩ := (P.hostWeilData s).exists_isResolutionProduct_monomialSection
    hC.isCMPoint P.d_mod_eight
    (fun τ ↦ P.apply_traceOne_hostWeilData s ((P.hostCMType s).embedding_mem τ))
    hw harea (fun _ ↦ (1, 0, 0)) (fun _ ↦ by simp) hθ hne
    (δ := ((P.q₁ s : ℕ) : P.hostField s)) (Nat.cast_ne_zero.mpr (P.q₁_pos s).ne')
    (by
      rintro γ ⟨γ₀, hγ₀, rfl⟩ i
      have hcoord :=
        (Submodule.mem_pi.1 (((P.hostWeilData s).idealLattice_eq_pi).le hγ₀)) i.2 (Set.mem_univ _)
      rw [← map_natCast (algebraMap P.baseField (P.hostField s)) (P.q₁ s)]
      exact P.frameMatrix_mulVec_realImage_star_smul_mem s hΛ hperiod i
        (P.hostRoot_pow_mem_toFractionalIdeal s i.1.1) hcoord)
  exact ⟨F, hF, hinv, fun γ i ↦
    P.frameMatrix_mulVec_realImage_mem_torsionPoints s hΛ hδ hperiod i⟩

/-- Conjugate bound on the finite-point theta values of a degree-one resolution product for `L`
with lattice `Ω₀ (ℤ + ℤ ω)` along a torsion-valued frame. -/
private theorem norm_map_resolutionProduct_le (P : Parameters) (s : ℕ) {n I : Type*} [Fintype n]
    [DecidableEq n] [Fintype I] {L : PeriodPair} {t a₁ Ω₀ b : ℂ} (hC : L.IsCMLattice P.d t a₁)
    (hlat : ∀ z, z ∈ L.lattice ↔ ∃ m n : ℤ, z = (m + n * cmOmega P.d) * Ω₀)
    {w : I → P.hostField s} {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    {F : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ)}
    (hF : (P.hostWeilData s).IsResolutionProduct L b w (fun _ ↦ 1) θ
      (fun _ ↦ L.monomialSection t a₁ 1 0 0) F)
    (htors : ∀ (γ : n → P.hostField s) (i : I × n),
      ((P.hostWeilData s).frameMatrix n b w *ᵥ (P.hostWeilData s).realImage γ) i ∈
        L.lattice.torsionPoints)
    (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[P.hostField s]) :
    ‖σ (θ ((P.hostWeilData s).dataHeisenbergRep 1 ((P.hostWeilData s).finVec x) F))‖ ≤
      Real.exp (⌈(PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
        P.prime_d.squarefree P.d_mod_eight).choose⌉₊ : ℝ) ^ Fintype.card (I × n) := by
  set M : ℝ := (PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
    P.prime_d.squarefree P.d_mod_eight).choose
  have hM := (PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
    P.prime_d.squarefree P.d_mod_eight).choose_spec
  have hΩ₀_mem : Ω₀ ∈ L.lattice := (hlat Ω₀).mpr ⟨1, 0, by simp⟩
  refine hF.norm_map_apply_finVec_le (σ : ℂ →+* ℂ) (fun γ i ↦ ?_) x
  obtain ⟨k, hk, hmem⟩ :=
    Submodule.mem_torsionPoints_iff.mp (L.lattice.torsionPoints.neg_mem (htors γ i))
  obtain ⟨m, r, hmr⟩ := (hlat _).mp hmem
  let u : QuadraticAlgebra ℚ ((-P.d : ℤ) : ℚ) 0 :=
    ⟨((2 * m + r : ℤ) : ℚ) / (2 * k), (r : ℚ) / (2 * k)⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hsqrt : -((((-P.d : ℤ) : ℚ) : ℝ)) = P.d := by push_cast; ring
  have hu : cmEmbedding P.d u * Ω₀ =
      -((P.hostWeilData s).frameMatrix n b w *ᵥ (P.hostWeilData s).realImage γ) i := by
    have hcm : cmEmbedding P.d u = (m + r * cmOmega P.d) / (k : ℂ) := by
      simp only [u, cmEmbedding_apply, QuadraticAlgebra.complexEmbedding_apply, hsqrt, cmOmega_def]
      push_cast; field_simp [hk0]; ring
    rw [hcm, div_mul_eq_mul_div, ← hmr, nsmul_eq_mul, mul_div_cancel_left₀ _ hk0]
  have hmono : L.monomialSection t a₁ 1 0 0 = L.translatedTheta t := by funext z; simp
  rw [one_nsmul, hmono, RingHom.coe_coe, ← hu]
  exact (hM L t a₁ hC Ω₀ hΩ₀_mem σ u).trans
    ((by linarith [Real.add_one_le_exp M] : M ≤ Real.exp M).trans
      (Real.exp_le_exp.mpr (Nat.le_ceil M)))

/-- **Uniform vacuum scales across the cyclotomic host tower.** At every tower level `s`, for every
rank-one index type `n` and every lattice-invariant continuous linear form `θ` on the standard
space of data for `P.hostWeilData s` with injective entire theta map, there exists a vacuum scale
`c` with the level-independent constant `P.vacuumBoundConst`. -/
theorem exists_isVacuumScale_hostWeilData (P : Parameters) (s : ℕ) {n : Type*} [Fintype n]
    [DecidableEq n] (hn : Fintype.card n = 1)
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ)
    (hinj : Function.Injective ((P.hostWeilData s).entireThetaHom θ)) :
    ∃ c : ℂ, (P.hostWeilData s).IsVacuumScale θ (P.vacuumBoundConst : ℝ) (P.q₁ s : ℝ) c := by
  set M : ℝ := (PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
    P.prime_d.squarefree P.d_mod_eight).choose
  obtain ⟨L, t, a₁, Ω₀, hC, -, hlat, hcov⟩ :=
    PeriodPair.exists_isCMLattice_mem_lattice_iff (d := P.d) (by have := P.d_mod_eight; omega)
  have hne : (P.hostWeilData s).entireTheta θ ((P.hostWeilData s).dataVacuum 1) ≠ 0 := by
    rw [← entireThetaHom_apply]
    exact (map_ne_zero_iff ((P.hostWeilData s).entireThetaHom θ) hinj).2
      ((P.hostWeilData s).dataVacuum_ne_zero 1)
  obtain ⟨F, hF, hinv, htors⟩ := P.exists_repeated_resolutionProduct s hC hlat hcov hθ hne
  have hF0 : F ≠ 0 := by
    intro hzero
    have h0 := hF.theta_translate 0
    simp only [hzero, map_zero, Matrix.mulVec_zero, Pi.zero_apply, neg_zero, one_nsmul,
      AppellHumbertData.twistedTranslate_zero, PeriodPair.monomialSection_apply, pow_one, pow_zero,
      mul_one, L.translatedTheta_zero hC.isNormalizedPointed.notMem, Finset.prod_const_one] at h0
    exact zero_ne_one h0
  have hcard : Fintype.card ((Fin (P.q₁ s) × Fin (P.q₁ s)) × n) = P.q₁ s ^ 2 := by
    simp [hn, sq]
  refine (P.hostWeilData s).exists_isVacuumScale_of_forall_norm_le hθ hinj
    (δ := ((P.q₁ s : ℕ) : P.hostField s)) (N := P.q₁ s ^ 2)
    (pow_ne_zero 2 (P.q₁_pos s).ne') (by rw [map_natCast]; exact natCast_mem _ _)
    (by simp [sq]) hF0
    ((P.hostWeilData s).differentiable_entireTheta θ
      ((P.hostWeilData s).projReal_eq_self_of_mem_finitePart 1 hF.mem_finitePart))
    hinv (B := Real.exp (⌈M⌉₊ : ℝ) ^ (P.q₁ s ^ 2))
    (fun σ x ↦ hcard ▸ P.norm_map_resolutionProduct_le s hC hlat hF htors σ x)
    (fun p _ ι x ↦ hF.norm_map_apply_finVec_le_one_of_monomialSection (x := fun _ ↦ (1, 0, 0))
      hC.isNormalizedPointed (fun _ ↦ by simp) htors (ι : ℂ →+* PadicAlgCl p)
      (hC.norm_map_pow_four_sub_sixty_four_eq_one P.d_mod_eight P.prime_d.squarefree _) x) ?_
  calc
    (((P.q₁ s ^ 2) ^ Fintype.card (InfinitePlace (P.hostField s) × n) : ℕ) : ℝ) *
        Real.exp (⌈M⌉₊ : ℝ) ^ (P.q₁ s ^ 2)
      ≤ Real.exp (2 * (P.q₁ s : ℝ) ^ 2) * Real.exp (⌈M⌉₊ : ℝ) ^ (P.q₁ s ^ 2) :=
        mul_le_mul_of_nonneg_right (P.sq_q₁_pow_card_infinitePlace_le s hn) (by positivity)
    _ = Real.exp ((P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, vacuumBoundConst]
        congr 1
        dsimp only [M]
        push_cast
        ring

end TauCeti.OneSidedBound.Parameters
