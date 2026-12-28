/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.WeilData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.TightFrameProduct
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant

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
ultrametric place. Such a datum with integral, lattice-period
finite values is the input from which a lattice-invariant form acquires a vacuum scale.

The period input is the membership
`TauCeti.OneSidedBound.Parameters.frameMatrix_mulVec_realImage_star_smul_mem`, and the integrality
input is the torsion-period membership
`TauCeti.OneSidedBound.Parameters.frameMatrix_mulVec_realImage_mem_torsionPoints`. The frame
identity is the sum of embedding powers.

The general construction applies to any finite family `w : I → P.hostField s` of vectors in the
Weil fractional ideal `𝔞₀` forming a weighted tight frame with multiplicities `m : I → ℕ` and
bound `M`, and any monomial-section exponent triples `x : I × n → ℕ × ℕ × ℕ` of weighted degree
`m i.1` (`TauCeti.OneSidedBound.Parameters.exists_isResolutionProduct`), specializing (with
`m = 1` and `x = (1, 0, 0)`) both to the unrepeated cyclotomic frame `k ↦ z ^ k` (`k < q₁`) of
bound `q₁`
(`TauCeti.OneSidedBound.Parameters.exists_isResolutionProduct_pow_of_isPrimitiveRoot`) and to the
`κ`-fold repeated cyclotomic frame `Fin (P.q₁ s) × κ → P.hostField s`, `i ↦ z ^ (i.1 : ℕ)` of
bound `#κ * q₁`
(`TauCeti.OneSidedBound.Parameters.exists_isResolutionProduct_pow_prod_of_isPrimitiveRoot`).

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

/-- **Theta products along a weighted tight frame in the Weil ideal of the host.** Let
`(L, t, a₁)` be a normalised CM point of the quadratic base, `w : I → P.hostField s` a finite
family of elements of the Weil fractional ideal `𝔞₀` forming a weighted tight frame with
multiplicities `m : I → ℕ` and bound `M`, `b` a scale whose squared norm fits the covolume of `L`
against `M`, `x : I × n → ℕ × ℕ × ℕ` exponent triples of weighted degree `m i.1`, and `δ ≠ 0` an
element of the quadratic base with `b * conj δ ∈ L.lattice`. For every lattice-invariant form `θ`
of the standard host space of rank `n` with `Θ_vac ≠ 0`, there is a vector `F` of the finite part
that is a resolution product of the monomial sections `L.monomialSection t a₁ (x i).1 (x i).2.1
(x i).2.2` along `w`, whose theta function is invariant under the signed translations by
`star δ • 𝔞₀ⁿ`, and whose finite adelic theta values are integral at every ultrametric place. -/
theorem exists_isResolutionProduct
    [DecidableEq (InfinitePlace (P.hostField s))] {I : Type*} [Fintype I]
    {L : PeriodPair} {t a₁ : ℂ} (hcm : L.IsCMPoint P.d t) (hnp : L.IsNormalizedPointed t a₁)
    {w : I → P.hostField s}
    (hw_mem : ∀ j : I, w j ∈ (toFractionalIdeal (P.hostWeilData s).α :
      FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s)))
    {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace (P.hostField s),
      ∑ j : I, (m j : ℂ) * (P.hostCMType s).embedding τ₁ (w j) *
        conj ((P.hostCMType s).embedding τ₂ (w j)) =
      if τ₁ = τ₂ then (M : ℂ) else 0)
    {b : ℂ}
    (harea : ∀ τ : InfinitePlace (P.hostField s),
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ (P.hostWeilData s).j))
    (x : I × n → ℕ × ℕ × ℕ) (hx : ∀ i, (x i).1 + 2 * (x i).2.1 + 3 * (x i).2.2 = m i.1)
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ)
    (hne : (P.hostWeilData s).entireTheta θ ((P.hostWeilData s).dataVacuum 1) ≠ 0)
    {δ : P.baseField} (hδ : δ ≠ 0) (hperiod : b * conj (δ : ℂ) ∈ L.lattice) :
    ∃ F : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ),
      (P.hostWeilData s).IsResolutionProduct L b w m θ
        (fun i ↦ L.monomialSection t a₁ (x i).1 (x i).2.1 (x i).2.2) F ∧
      (∀ γ₀ ∈ (P.hostWeilData s).idealLattice n,
        ((P.hostWeilData s).semichar ((P.hostWeilData s).finImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀)) : ℂ) •
          ((P.hostWeilData s).thetaDatum n).twistedTranslate ((P.hostWeilData s).realImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀))
            ((P.hostWeilData s).entireTheta θ F) = (P.hostWeilData s).entireTheta θ F) ∧
      ∀ (A : Type*) [NormedField A] [IsUltrametricDist A] (ι : ℂ →+* A),
        ∀ y : n → 𝔸ᶠ[(P.hostField s)],
          ‖ι (θ ((P.hostWeilData s).dataHeisenbergRep 1 ((P.hostWeilData s).finVec y) F))‖ ≤ 1 := by
  classical
  have hC : L.IsCMLattice P.d t a₁ := ⟨hnp, hcm⟩
  have hΛ := P.baseField_ringOfIntegers_mul_mem (fun _ ↦ hcm.cmOmega_mul_mem)
  obtain ⟨F, hF, hinv⟩ := (P.hostWeilData s).exists_isResolutionProduct_monomialSection (b := b)
    (w := w) (m := m) (M := M) hcm P.d_mod_eight
    (fun τ ↦ P.apply_traceOne_hostWeilData s ((P.hostCMType s).embedding_mem τ))
    hw harea x hx hθ hne
    (δ := algebraMap P.baseField (P.hostField s) δ)
    (by simpa using (map_ne_zero_iff _ (algebraMap P.baseField (P.hostField s)).injective).2 hδ)
    (by
      rintro γ ⟨γ₀, hγ₀, rfl⟩ i
      have hcoord :=
        (Submodule.mem_pi.1 (((P.hostWeilData s).idealLattice_eq_pi).le hγ₀)) i.2 (Set.mem_univ _)
      exact P.frameMatrix_mulVec_realImage_star_smul_mem s hΛ hperiod i (hw_mem i.1) hcoord)
  refine ⟨F, hF, fun γ₀ hγ₀ ↦ hinv _ (Set.smul_mem_smul_set hγ₀), fun A _ _ ι y ↦ ?_⟩
  exact hF.norm_map_apply_finVec_le_one_of_monomialSection hnp hx
    (fun γ i ↦ P.frameMatrix_mulVec_realImage_mem_torsionPoints s hΛ hδ hperiod i) ι
    (hC.norm_map_pow_four_sub_sixty_four_eq_one P.d_mod_eight P.prime_d.squarefree ι) y

/-- **Theta products along the cyclotomic frame of the host.** Let `(L, t, a₁)` be a normalised CM
point of the quadratic base, `z` a primitive `q₁`-th root of unity of the host, `b` a scale whose
squared norm fits the covolume of `L` against the frame bound `q₁`, and `δ ≠ 0` an element of the
quadratic base with `b * conj δ` in the lattice `L.lattice`. For every lattice-invariant form `θ`
of the standard host space of rank `n` with `Θ_vac ≠ 0`, there is a vector `F` of the finite part
that is a resolution product of the degree-one theta sections of `(L, t)` along the powers `z ^ k`,
whose theta function is invariant under the signed translations by `star δ • 𝔞₀ⁿ`, and whose
finite adelic theta values are integral at every ultrametric place. The frame vectors `z ^ k`,
as powers of a root of unity, are algebraic integers and so lie in the Weil lattice `𝔞₀`. -/
theorem exists_isResolutionProduct_pow_of_isPrimitiveRoot
    {L : PeriodPair} {t a₁ : ℂ} (hcm : L.IsCMPoint P.d t) (hnp : L.IsNormalizedPointed t a₁)
    {z : P.hostField s} (hz : IsPrimitiveRoot z (P.q₁ s)) {b : ℂ}
    (harea : ∀ τ : InfinitePlace (P.hostField s),
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * (P.q₁ s : ℝ) / (2 * τ (P.hostWeilData s).j))
    {θ : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard (P.hostField s) n).rationalVectors θ)
    (hne : (P.hostWeilData s).entireTheta θ ((P.hostWeilData s).dataVacuum 1) ≠ 0)
    {δ : P.baseField} (hδ : δ ≠ 0) (hperiod : b * conj (δ : ℂ) ∈ L.lattice) :
    ∃ F : (P.hostWeilData s).spaceOfData (1 : n → ℤˣ),
      (P.hostWeilData s).IsResolutionProduct L b (fun k : Fin (P.q₁ s) ↦ z ^ (k : ℕ))
        (fun _ ↦ 1) θ (fun _ ↦ L.monomialSection t a₁ 1 0 0) F ∧
      (∀ γ₀ ∈ (P.hostWeilData s).idealLattice n,
        ((P.hostWeilData s).semichar ((P.hostWeilData s).finImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀)) : ℂ) •
          ((P.hostWeilData s).thetaDatum n).twistedTranslate ((P.hostWeilData s).realImage
            (star (algebraMap P.baseField (P.hostField s) δ) • γ₀))
            ((P.hostWeilData s).entireTheta θ F) = (P.hostWeilData s).entireTheta θ F) ∧
      ∀ (A : Type*) [NormedField A] [IsUltrametricDist A] (ι : ℂ →+* A),
        ∀ y : n → 𝔸ᶠ[(P.hostField s)],
          ‖ι (θ ((P.hostWeilData s).dataHeisenbergRep 1 ((P.hostWeilData s).finVec y) F))‖ ≤ 1 := by
  classical
  exact P.exists_isResolutionProduct s hcm hnp
    (fun k : Fin (P.q₁ s) ↦ P.mem_toFractionalIdeal_of_isIntegral s
      ((hz.isIntegral (A := ℤ) (P.q₁_pos s)).pow (k : ℕ)))
    (m := fun _ ↦ 1) (M := (P.q₁ s : ℝ))
    (fun τ₁ τ₂ ↦ by
      simp only [Nat.cast_one, one_mul]
      rw [P.sum_embedding_pow_mul_conj_of_isPrimitiveRoot s hz τ₁ τ₂]
      split <;> push_cast <;> ring)
    harea (fun _ ↦ (1, 0, 0)) (fun _ ↦ by simp) hθ hne hδ hperiod

/-- **Theta products along a repeated cyclotomic frame of the host.** Repeating the powers
`z ^ k` (`k < q₁`) of a primitive `q₁`-th root of unity across a finite index type `κ` produces
a tight frame of bound `#κ * q₁`. For a normalised CM point `(L, t, a₁)` whose covolume fits
`‖b‖² * (#κ * q₁) / (2 * τ j)` and whose lattice contains `b * conj δ` (`δ ≠ 0`), there is a
resolution product `F` of degree-one theta sections of `(L, t)` along this repeated frame whose
theta function is invariant under signed translations by `star δ • 𝔞₀ⁿ` and whose finite adelic
theta values are integral at every ultrametric place. -/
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
      ∀ (A : Type*) [NormedField A] [IsUltrametricDist A] (ι : ℂ →+* A),
        ∀ y : n → 𝔸ᶠ[(P.hostField s)],
          ‖ι (θ ((P.hostWeilData s).dataHeisenbergRep 1 ((P.hostWeilData s).finVec y) F))‖ ≤ 1 := by
  classical
  exact P.exists_isResolutionProduct s hcm hnp
    (fun i : Fin (P.q₁ s) × κ ↦ P.mem_toFractionalIdeal_of_isIntegral s
      ((hz.isIntegral (A := ℤ) (P.q₁_pos s)).pow (i.1 : ℕ)))
    (m := fun _ ↦ 1) (M := (Fintype.card κ : ℝ) * (P.q₁ s : ℝ))
    (fun τ₁ τ₂ ↦ by
      simp only [Nat.cast_one, one_mul, Fintype.sum_prod_type_right, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [P.sum_embedding_pow_mul_conj_of_isPrimitiveRoot s hz τ₁ τ₂]
      split <;> push_cast <;> ring)
    harea (fun _ ↦ (1, 0, 0)) (fun _ ↦ by simp) hθ hne hδ hperiod

end TauCeti.OneSidedBound.Parameters
