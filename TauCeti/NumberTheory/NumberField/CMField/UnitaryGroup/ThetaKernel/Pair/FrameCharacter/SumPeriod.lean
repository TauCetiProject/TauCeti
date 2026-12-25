/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Period.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FrameCharacter
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Unimodular

/-!
# Periods over a summand against the characters of its complementary frame

Let `V` and `V′` be framed hermitian spaces of signs `t` and `t′`, and `Y` a function on the adelic
unitary group of the orthogonal sum `V ⊕ V′` that is left invariant under the rational points. The
standard frame `ξ` of `V′` in `V ⊕ V′` is fixed by the unitary group of `V`. So the moved frame
`X(h) = h⁻¹ x⁻¹ ξ m`, with `x` the adelic frame of `V ⊕ V′` and `m` an adelic invertible matrix,
does not change when `h` is multiplied on the left by `diag(u, 1)`.

Let `S` be split over the zero space along the index type of `V′` by a base-adapted splitting, and
let `θ ≠ 0` and `θ₀` be the theta functionals of the pairs of `V ⊕ V′` with `S` and with the zero
space. If the theta descents of `Y` to `S` vanish for the data that are vacua above `A`, and the
terms of the theta kernel for `Z` and `m` are integrable, then `β(2X(h), Z) · |vac(X(h))|² · Y(h)`
has integral zero over the quotient by the rational stabilizer of `ξ`, for `Z` that vanishes at the
finite places of `A ∪ conj A`
(`TauCeti.WeilData.DescentsVanish.integral_characterWeight_mul_eq_zero`). This stabilizer is the
group of rational points of `V`. Integrating first over `U(V)(E) \ U(V)(𝔸)` replaces `Y` by its
period over `V`, and leaves an integral over the quotient by the adelic unitary group of `V`.

## Main results

* `TauCeti.FramedHermitianSpace.movedFrame_sumHom_mul`: the moved frames of the standard frame of
  `V′` are invariant under the unitary group of `V`.
* `TauCeti.WeilData.DescentsVanish.integral_characterWeight_mul_sumPeriod_eq_zero`: the integral
  of the period of `Y` against `β(2X(h), Z) · |vac(X(h))|²` is zero.

## Attribution

Adapted from `New.SiegelWeil.movedFrame_secondBlock_mul` and
`New.SiegelWeil.DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source
treats definite standard spaces, integrates over the second block and takes `Y` continuous; here the
signs and the spaces are arbitrary, `Y` is measurable, and the integrability of the terms is a
hypothesis. The theta functional of the pair with the zero space is nonzero at the vacuum, since it
has modulus one there (`TauCeti.ReproducingModel.IsThetaFunctional.norm_apply_vacuum`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

section Frame

variable {n' p : Type*} [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] {s' : n' → ℤˣ}

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {t : κ → ℤˣ}

/-- The moved frames `h⁻¹ x⁻¹ ξ m` of the standard frame `ξ` of the second summand `V′` of `V ⊕ V′`
do not change when `h` is multiplied on the left by `diag(u, 1)`, with `u` in the unitary group of
the first summand. -/
@[simp]
theorem FramedHermitianSpace.movedFrame_sumHom_mul (V : FramedHermitianSpace E s')
    (V' : FramedHermitianSpace E t) (m : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E])
    (u : adelicUnitaryGroup E s') (h : adelicUnitaryGroup E (Sum.elim s' t)) :
    (V.sum V').movedFrame (fromRows 0 1 : Matrix (n' ⊕ κ) κ E) m
        (adelicUnitaryGroup.sumHom E s' t (u, 1) * h) =
      (V.sum V').movedFrame (fromRows 0 1) m h := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [movedFrame_def, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev,
      Units.val_mul, adelicUnitaryGroup.coe_sumHom, frame_sum, OneMemClass.coe_one, Prod.fst_one,
      Prod.snd_one, Matrix.mul_assoc, ← map_inv, Prod.inv_mk, inv_one, fromRows_map, map_zero,
      Matrix.map_zero, Matrix.map_one, map_one, fromRows_mul, Matrix.zero_mul, Matrix.one_mul,
      coe_fromBlocksGL_mul_fromRows, Matrix.mul_zero, Units.val_one]

end Frame

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

variable {n n₀ ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [IsEmpty n₀]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {t : ι → ℤˣ} {t' : κ → ℤˣ} {S : FramedHermitianSpace E s} {S₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting S.gram S₀.gram κ) (V : FramedHermitianSpace E t)
  (V' : FramedHermitianSpace E t') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure ((((ι ⊕ κ) × κ → InfiniteAdeleRing E) × ((ι ⊕ κ) × κ → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E ((ι ⊕ κ) × κ)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns (Sum.elim t t') s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns (Sum.elim t t') s₀) →L[ℂ] ℂ}
  (b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ : IsLatticeInvariant (S.hom (V.sum V')).rationalVectors θ)
  {ν₀ : Measure ((((ι ⊕ κ) × n₀ → InfiniteAdeleRing E) × ((ι ⊕ κ) × n₀ → 𝔸ᶠ[E])) ⧸
    (S₀.hom (V.sum V')).rationalVectors.range)}
  [IsProbabilityMeasure ν₀]
  (hθ₀ : IsThetaFunctional (S₀.hom (V.sum V')).rationalVectors ν₀ θ₀)
  {ρ : Measure (adelicUnitaryGroup E t)} [ρ.IsHaarMeasure]
  {ν : Measure (adelicUnitaryGroup E (Sum.elim t t'))} [ν.IsHaarMeasure]
  {Y : adelicUnitaryGroup E (Sum.elim t t') → ℂ}

include hθ₀ in
/-- **Periods over the first summand against the characters of the frame.** Let `Y` be a measurable
function on the unitary group of `V ⊕ V′`, left invariant under the rational points, and let `S` be
split over the zero space along the index type of `V′` by a base-adapted splitting `D`. Let `θ ≠ 0`
be a lattice-invariant form for the pair of `V ⊕ V′` with `S`, and `θ₀` a theta functional for the
pair with the zero space. Suppose the descents of `Y` to `S` vanish for the data that are vacua
above `A`, `Z` vanishes at the finite places of `A ∪ conj A`, and `X(h)` is the moved frame
`h⁻¹ x⁻¹ ξ m` of the standard frame `ξ` of `V′`. If the terms of the theta kernel are integrable,
then `β(2X(h), Z) · |vac(X(h))|²` times the period of `Y` over `V` at `h` is integrable over the
quotient by the unitary group of `V`, with integral zero. -/
theorem WeilData.DescentsVanish.integral_characterWeight_mul_sumPeriod_eq_zero
    (hD : IsBaseAdapted S S₀ D) (h_ne : θ ≠ 0)
    {A : Set (HeightOneSpectrum (𝓞 E))}
    (hY : W.DescentsVanish (1 * normOneAutomorphicRestriction W.υ ^ Fintype.card κ) b h₄ h₇ hθ
      ((V.sum V').rationalPoints.cutoffMeasure ν) A Y)
    (hY_meas : Measurable Y) (hY_inv : ∀ γ ∈ (V.sum V').rationalPoints, ∀ h, Y (γ * h) = Y h)
    (m : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E])
    {Z : Matrix (ι ⊕ κ) κ (InfiniteAdeleRing E) × Matrix (ι ⊕ κ) κ 𝔸ᶠ[E]}
    (hZ : projectPlaces (A ∪ conjPlace ⁻¹' A) (adelicUncurry E (ι ⊕ κ) κ Z).2 = 0)
    (h_int : D.HasIntegrableTerms (V.sum V') W μ θ θ₀
      (1 * normOneAutomorphicRestriction W.υ ^ Fintype.card κ) b h₄ h₇
      ((V.sum V').rationalPoints.cutoffMeasure ν) (D.translatedVacuum W (Sum.elim t t') Z)
      (D.adelicLevi (m, 1)) Y) :
    let F (h : adelicUnitaryGroup E (Sum.elim t t')) : ℂ := W.characterWeight (Sum.elim t t') Z
      ((V.sum V').movedFrame (fromRows 0 1 : Matrix (ι ⊕ κ) κ E) m h)
    let i := (adelicUnitaryGroup.sumHom E t t').comp (MonoidHom.inl _ _)
    Integrable (fun h ↦ F h * V.sumPeriod ρ Y h) (ν.cosetMeasure ρ i) ∧
      ∫ h, F h * V.sumPeriod ρ Y h ∂ν.cosetMeasure ρ i = 0 := by
  intro F i
  -- the space of the zero-space pair is trivial: `θ₀` has modulus one at the vacuum, and every
  -- right translation of `ν₀` is the identity
  have h_norm : ‖θ₀ (W.dataVacuum _)‖ = 1 := by
    rw [dataVacuum_eq, hθ₀.norm_apply_vacuum]
  have h_ne₀ : θ₀ (W.dataVacuum _) ≠ 0 := fun h ↦ by
    simp [h] at h_norm
  have : Subsingleton ((((ι ⊕ κ) × n₀ → InfiniteAdeleRing E) × ((ι ⊕ κ) × n₀ → 𝔸ᶠ[E])) ⧸
      (S₀.hom (V.sum V')).rationalVectors.range) :=
    QuotientAddGroup.mk_surjective.subsingleton
  have : ν₀.IsAddRightInvariant := ⟨fun g ↦ by
    rw [show (· + g) = id from funext fun _ ↦ Subsingleton.elim _ _, Measure.map_id]⟩
  have hξ : IsUnit ((fromRows 0 1 : Matrix (ι ⊕ κ) κ E)ᴴ * (V.sum V').gram *
      (fromRows 0 1 : Matrix (ι ⊕ κ) κ E)) := by
    simpa [gram_sum, conjTranspose_fromRows_mul_fromBlocks_mul_fromRows] using V'.isUnit_gram
  -- The representation of the pair with the zero space is trivial at `g = 1`, `a = 1`.
  have h_triv (h : adelicUnitaryGroup E (Sum.elim t t')) :
      W.pairWeilRep s₀ (Sum.elim t t') 1 b h₄ h₇ (1, h) (W.dataVacuum _) = W.dataVacuum _ := by
    simp
  obtain ⟨h₁, h₂⟩ := hY.integral_characterWeight_mul_eq_zero D (V.sum V') W μ 1 b h₄ h₇ hθ hθ₀ hD
    h_ne hY_meas hY_inv m 1 hZ h_int hξ
  have h_eq (h : adelicUnitaryGroup E (Sum.elim t t')) :
      F h * θ₀ (W.pairWeilRep s₀ (Sum.elim t t') 1 b h₄ h₇ (1, h) (W.dataVacuum _)) * Y h =
        θ₀ (W.dataVacuum _) * (F h * Y h) := by
    rw [h_triv]
    ring
  replace h₁ := h₁.congr (.of_forall h_eq)
  replace h₂ := (integral_congr_ae (.of_forall h_eq)).symm.trans h₂
  have F_cont : Continuous F :=
    (W.continuous_characterWeight _ Z).comp (continuous_movedFrame _ _ _)
  have F_inv (u : adelicUnitaryGroup E t) (h : adelicUnitaryGroup E (Sum.elim t t')) :
      F (adelicUnitaryGroup.sumHom E t t' (u, 1) * h) = F h := by
    simp only [F, movedFrame_sumHom_mul]
  obtain ⟨h₃, h₄'⟩ :=
    integral_mul_cutoffMeasure_rationalFrameStabilizer_eq_integral_mul_sumPeriod (V := V)
    (V' := V')
    (μ := ρ) ν F_cont.measurable hY_meas F_inv
    (fun γ hγ ↦ hY_inv γ ((V.sum V').rationalFrameStabilizer_le_rationalPoints _ hγ))
    ((integrable_const_mul_iff h_ne₀.isUnit _).1 h₁)
  refine ⟨h₃, h₄'.symm.trans ?_⟩
  rw [integral_const_mul] at h₂
  exact (mul_eq_zero.1 h₂).resolve_left h_ne₀

end TauCeti
