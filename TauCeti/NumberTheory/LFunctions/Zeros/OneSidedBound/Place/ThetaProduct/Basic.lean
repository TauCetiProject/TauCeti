/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Translate
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.WeilData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.TightFrameProduct

/-!
# Theta products along the cyclotomic frame of the host

Let `P` be the parameters of the one-sided prime-sum bound, `E = P.hostField s` the host CM field
with CM type `Φ = P.hostCMType s` and Weil data `W = P.hostWeilData s`, and let `z` be a primitive
`q₁`-th root of unity of `E`. The powers `z ^ k`, `k < q₁`, form a tight frame of the host of
bound `q₁` (`TauCeti.OneSidedBound.Parameters.sum_embedding_pow_mul_conj_of_isPrimitiveRoot`).

For a normalised CM point `(L, t, a₁)` whose covolume fits the scale `b` and whose lattice
contains the base period `b * conj δ`, this file packages, as a single datum, a resolution
product of the degree-one theta sections of `(L, t)` along that frame
(`TauCeti.OneSidedBound.Parameters.exists_isResolutionProduct_pow_of_isPrimitiveRoot`): a vector
`F` of the finite part whose rational theta functions factor along the frame, whose jet series obey
the product translation law, whose theta function is invariant under the signed translations by the
starred ideal lattice `star δ • 𝔞₀ⁿ`, and whose finite adelic theta values are integral at every
ultrametric place where `‖ι a₁ ^ 4 - 64‖ = 1`. Such a datum with integral, lattice-period
finite values is the input from which a lattice-invariant form acquires a vacuum scale.

The period input is the membership
`TauCeti.OneSidedBound.Parameters.frameMatrix_mulVec_realImage_star_smul_mem`, and the integrality
input is the torsion-period membership
`TauCeti.OneSidedBound.Parameters.frameMatrix_mulVec_realImage_mem_torsionPoints`. The frame
identity is the sum of embedding powers.

The same construction applies to the `κ`-fold repeated cyclotomic frame
`Fin (P.q₁ s) × κ → P.hostField s`, `i ↦ z ^ (i.1 : ℕ)` of frame bound `#κ * q₁`
(`TauCeti.OneSidedBound.Parameters.exists_isResolutionProduct_pow_prod_of_isPrimitiveRoot`),
and every degree-one resolution product along a torsion-valued frame has finite-point theta
conjugates bounded by `exp(⌈M⌉₊) ^ #(I × n)`
(`TauCeti.OneSidedBound.Parameters.norm_map_apply_finVec_le_of_isResolutionProduct`).

## Provenance

Adapted from `New.Parameters.IsThetaProduct` and `New.Parameters.exists_isThetaProduct` in
`New/Derivatives/Vacuum/IntegralVacuum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the CM lattice, the scale and the level are those of the
fixed parameters and the frame vectors are `ζ ^ k / q₁` repeated `q₁` times; here the CM point,
the scale and the frame vectors `z ^ k` are hypotheses, and the resolution product, its jet law,
its invariance and its finite-point integrality are assembled from
`TauCeti.WeilData.exists_isResolutionProduct_monomialSection` and
`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`.
-/

public section
noncomputable section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing TauCeti.WeilData
  TauCeti.GlobalNumberFields
open scoped ComplexConjugate Pointwise nonZeroDivisors NumberField.AdeleRing

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ) {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theta products along the cyclotomic frame of the host.** Let `(L, t, a₁)` be a normalised CM
point of the quadratic base, `z` a primitive `q₁`-th root of unity of the host, `b` a scale whose
squared norm fits the covolume of `L` against the frame bound `q₁`, and `δ ≠ 0` an element of the
quadratic base with `b * conj δ` in the lattice `L.lattice`, which is stable under the base
integers. For every lattice-invariant form `θ` of the standard host space of rank `n` with
`Θ_vac ≠ 0`, there is a vector `F` of the finite part that is a resolution product of the
degree-one theta sections of `(L, t)` along the powers `z ^ k`, whose theta function is invariant
under the signed translations by `star δ • 𝔞₀ⁿ`, and whose finite adelic theta values are integral
at every ultrametric place sending `a₁ ^ 4 - 64` to a unit. The frame vectors `z ^ k`, as powers
of a root of unity, are algebraic integers and so lie in the Weil lattice `𝔞₀`. -/
theorem exists_isResolutionProduct_pow_of_isPrimitiveRoot
    {L : PeriodPair} {t a₁ : ℂ} (hcm : L.IsCMPoint P.d t) (hnp : L.IsNormalizedPointed t a₁)
    {z : P.hostField s} (hz : IsPrimitiveRoot z (P.q₁ s)) {b : ℂ}
    (harea : ∀ τ : InfinitePlace (P.hostField s),
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * (P.q₁ s : ℝ) / (2 * τ (P.hostWeilData s).j))
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ)
    (hne : (P.hostWeilData s).entireTheta θ ((P.hostWeilData s).dataVacuum 1) ≠ 0)
    {δ : P.baseField} (hδ : δ ≠ 0)
    (hΛ : ∀ a : 𝓞 P.baseField, ∀ l ∈ L.lattice, ((a : P.baseField) : ℂ) * l ∈ L.lattice)
    (hperiod : b * conj (δ : ℂ) ∈ L.lattice) :
    ∃ F : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ),
      (P.hostWeilData s).IsResolutionProduct L b (fun k : Fin (P.q₁ s) ↦ z ^ (k : ℕ))
        (fun _ ↦ 1) θ (fun _ ↦ L.monomialSection t a₁ 1 0 0) F ∧
      (∀ γ₀ ∈ (P.hostWeilData s).idealLattice n,
        ((P.hostWeilData s).semichar ((P.hostWeilData s).finImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀)) : ℂ) •
          ((P.hostWeilData s).thetaDatum n).twistedTranslate ((P.hostWeilData s).realImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀))
            ((P.hostWeilData s).entireTheta θ F) = (P.hostWeilData s).entireTheta θ F) ∧
      ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (ι : ℂ →+* A), ‖ι a₁ ^ 4 - 64‖ = 1 →
        ∀ y : n → 𝔸ᶠ[(P.hostField s)],
          ‖ι (θ ((P.hostWeilData s).dataHeisenbergRep 1 ((P.hostWeilData s).finVec y) F))‖ ≤ 1 := by
  classical
  -- Assemble the resolution product of the degree-one theta sections along the frame. The period
  -- hypothesis `hL` is discharged inline so its type comes from the lemma signature.
  obtain ⟨F, hF, hinv⟩ := (P.hostWeilData s).exists_isResolutionProduct_monomialSection (b := b)
    (w := fun k : Fin (P.q₁ s) ↦ z ^ (k : ℕ)) (m := fun _ ↦ 1) (M := (P.q₁ s : ℝ))
    hcm P.d_mod_eight
    (fun τ ↦ P.apply_traceOne_hostWeilData s ((P.hostCMType s).embedding_mem τ))
    (fun τ₁ τ₂ ↦ by
      simp only [Nat.cast_one, one_mul]
      rw [P.sum_embedding_pow_mul_conj_of_isPrimitiveRoot s hz τ₁ τ₂]
      split <;> push_cast <;> ring)
    harea (fun _ ↦ (1, 0, 0)) (fun _ ↦ by simp) hθ hne
    (δ := algebraMap P.baseField (P.hostField s) δ)
    (by simpa using (map_ne_zero_iff _ (algebraMap P.baseField (P.hostField s)).injective).2 hδ)
    (by
      rintro γ ⟨γ₀, hγ₀, rfl⟩ i
      have hcoord :=
        (Submodule.mem_pi.1 (((P.hostWeilData s).idealLattice_eq_pi).le hγ₀)) i.2 (Set.mem_univ _)
      exact P.frameMatrix_mulVec_realImage_star_smul_mem_of_isPrimitiveRoot s hΛ hperiod hz
        (fun k : Fin (P.q₁ s) ↦ (k : ℕ)) i hcoord)
  refine ⟨F, hF, fun γ₀ hγ₀ ↦ hinv _ (Set.smul_mem_smul_set hγ₀),
    fun A _ _ ι hdisc y ↦ ?_⟩
  -- Integrality of the finite values, from the torsion periods of the frame.
  exact hF.norm_map_apply_finVec_le_one_of_monomialSection hnp
    (fun _ ↦ by simp) (fun γ i ↦ P.frameMatrix_mulVec_realImage_mem_torsionPoints s hΛ hδ hperiod i)
    ι hdisc y

/-- **Theta products along a repeated cyclotomic frame of the host.** Repeating the powers
`z ^ k` (`k < q₁`) of a primitive `q₁`-th root of unity across a finite index type `κ` produces
a tight frame of bound `#κ * q₁`. For a normalised CM point `(L, t, a₁)` whose covolume fits
`‖b‖² * (#κ * q₁) / (2 * τ j)` and whose lattice contains `b * conj δ` (`δ ≠ 0`), there is a
resolution product `F` of degree-one theta sections of `(L, t)` along this repeated frame whose
theta function is invariant under signed translations by `star δ • 𝔞₀ⁿ` and whose finite adelic
theta values are integral at every ultrametric place sending `a₁ ^ 4 - 64` to a unit. -/
theorem exists_isResolutionProduct_pow_prod_of_isPrimitiveRoot {κ : Type*} [Fintype κ]
    {L : PeriodPair} {t a₁ : ℂ} (hcm : L.IsCMPoint P.d t) (hnp : L.IsNormalizedPointed t a₁)
    {z : P.hostField s} (hz : IsPrimitiveRoot z (P.q₁ s)) {b : ℂ}
    (harea : ∀ τ : InfinitePlace (P.hostField s),
      ZLattice.covolume L.lattice =
        ‖b‖ ^ 2 * ((Fintype.card κ : ℝ) * (P.q₁ s : ℝ)) / (2 * τ (P.hostWeilData s).j))
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ)
    (hne : (P.hostWeilData s).entireTheta θ ((P.hostWeilData s).dataVacuum 1) ≠ 0)
    {δ : P.baseField} (hδ : δ ≠ 0) (hperiod : b * conj (δ : ℂ) ∈ L.lattice) :
    ∃ F : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ),
      (P.hostWeilData s).IsResolutionProduct L b (fun i : Fin (P.q₁ s) × κ ↦ z ^ (i.1 : ℕ))
        (fun _ ↦ 1) θ (fun _ ↦ L.monomialSection t a₁ 1 0 0) F ∧
      (∀ γ₀ ∈ (P.hostWeilData s).idealLattice n,
        ((P.hostWeilData s).semichar ((P.hostWeilData s).finImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀)) : ℂ) •
          ((P.hostWeilData s).thetaDatum n).twistedTranslate ((P.hostWeilData s).realImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀))
            ((P.hostWeilData s).entireTheta θ F) = (P.hostWeilData s).entireTheta θ F) ∧
      ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (ι : ℂ →+* A), ‖ι a₁ ^ 4 - 64‖ = 1 →
        ∀ y : n → 𝔸ᶠ[(P.hostField s)],
          ‖ι (θ ((P.hostWeilData s).dataHeisenbergRep 1 ((P.hostWeilData s).finVec y) F))‖ ≤ 1 := by
  classical
  have hΛ := P.baseField_int_mul_mem_lattice hcm
  have hw : ∀ τ₁ τ₂ : InfinitePlace (P.hostField s),
      ∑ j : Fin (P.q₁ s) × κ,
        ((1 : ℕ) : ℂ) * (P.hostCMType s).embedding τ₁ (z ^ (j.1 : ℕ)) *
          conj ((P.hostCMType s).embedding τ₂ (z ^ (j.1 : ℕ))) =
        if τ₁ = τ₂ then (((Fintype.card κ : ℝ) * (P.q₁ s : ℝ) : ℝ) : ℂ) else 0 := by
    intro τ₁ τ₂
    simp only [Nat.cast_one, one_mul, Fintype.sum_prod_type_right, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [P.sum_embedding_pow_mul_conj_of_isPrimitiveRoot s hz τ₁ τ₂]
    split <;> push_cast <;> ring
  obtain ⟨F, hF, hinv⟩ := (P.hostWeilData s).exists_isResolutionProduct_monomialSection (b := b)
    (w := fun i : Fin (P.q₁ s) × κ ↦ z ^ (i.1 : ℕ)) (m := fun _ ↦ 1)
    (M := (Fintype.card κ : ℝ) * (P.q₁ s : ℝ)) hcm P.d_mod_eight
    (fun τ ↦ P.apply_traceOne_hostWeilData s ((P.hostCMType s).embedding_mem τ))
    hw harea (fun _ ↦ (1, 0, 0)) (fun _ ↦ by simp) hθ hne
    (δ := algebraMap P.baseField (P.hostField s) δ)
    (by simpa using (map_ne_zero_iff _ (algebraMap P.baseField (P.hostField s)).injective).2 hδ)
    (by
      rintro γ ⟨γ₀, hγ₀, rfl⟩ i
      have hcoord :=
        (Submodule.mem_pi.1 (((P.hostWeilData s).idealLattice_eq_pi).le hγ₀)) i.2 (Set.mem_univ _)
      exact P.frameMatrix_mulVec_realImage_star_smul_mem_of_isPrimitiveRoot s hΛ hperiod hz
        (fun j : Fin (P.q₁ s) × κ ↦ (j.1 : ℕ)) i hcoord)
  refine ⟨F, hF, fun γ₀ hγ₀ ↦ hinv _ (Set.smul_mem_smul_set hγ₀),
    fun A _ _ ι hdisc y ↦ ?_⟩
  exact hF.norm_map_apply_finVec_le_one_of_monomialSection hnp
    (fun _ ↦ by simp) (fun γ i ↦ P.frameMatrix_mulVec_realImage_mem_torsionPoints s hΛ hδ hperiod i)
    ι hdisc y

/-- Conjugate bound on the finite-point theta values of a degree-one resolution product for a CM
lattice `L` along any torsion-valued frame. -/
theorem norm_map_apply_finVec_le_of_isResolutionProduct {I : Type*} [Fintype I]
    {L : PeriodPair} {t a₁ b : ℂ} (hC : L.IsCMLattice P.d t a₁) {w : I → P.hostField s}
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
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
  refine hF.norm_map_apply_finVec_le (σ : ℂ →+* ℂ) (fun γ i ↦ ?_) x
  obtain ⟨k, hk, hmem⟩ :=
    Submodule.mem_torsionPoints_iff.mp (L.lattice.torsionPoints.neg_mem (htors γ i))
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hu : cmEmbedding P.d (algebraMap ℚ _ (k : ℚ)⁻¹) *
      (k • -((P.hostWeilData s).frameMatrix n b w *ᵥ (P.hostWeilData s).realImage γ) i) =
      -((P.hostWeilData s).frameMatrix n b w *ᵥ (P.hostWeilData s).realImage γ) i := by
    rw [cmEmbedding_apply, AlgHom.commutes, map_inv₀, map_natCast, nsmul_eq_mul,
      inv_mul_cancel_left₀ hk0]
  have hmono : L.monomialSection t a₁ 1 0 0 = L.translatedTheta t := by funext z; simp
  rw [one_nsmul, hmono, RingHom.coe_coe, ← hu]
  exact (hM L t a₁ hC _ hmem σ (algebraMap ℚ _ (k : ℚ)⁻¹)).trans
    ((by linarith [Real.add_one_le_exp M] : M ≤ Real.exp M).trans
      (Real.exp_le_exp.mpr (Nat.le_ceil M)))

end TauCeti.OneSidedBound.Parameters
