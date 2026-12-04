/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.NumberTheory.NumberField.Global.Places.Basic

/-!
# Archimedean stretching for rational points pairing short lattice vectors

Let `V = (J, x)` be a framed hermitian space of signs `s` over a CM field `E`, and let `Ω` be a
compact set in the finite adelic unitary group `G_f`. If `y, y'` are vectors in the lattice of the
moved space `V·g` whose lengths have product at most `δ`, and `γ ∈ U(J)(E)` is a rational point
such that the finite component of `g⁻¹ γ g` lies in `Ω` and `⟨y', γ y⟩ ≠ 0`, then the product of
the `ℓ²` operator norms of the archimedean components of `g⁻¹ γ g` at the infinite places of `E` is
bounded below by `(c · δ)⁻ᶠ`, where `f = |InfinitePlace E|` and `c > 0` depends only on `Ω`.

The proof clears the denominators of `g⁻¹ γ g` using compactness of `Ω`
(`TauCeti.FramedHermitianSpace.exists_nsmul_mem_lattice_of_mem_lattice_smul`), producing a nonzero
algebraic integer `N · ⟨y', γ y⟩`
(`TauCeti.FramedHermitianSpace.isIntegral_star_dotProduct_gram_mulVec`),
whose norm product across all infinite places is at least `1`
(`TauCeti.GlobalNumberFields.one_le_prod_infinitePlace_pow_mult`); Cauchy–Schwarz
(`TauCeti.FramedHermitianSpace.norm_embedding_gram_le`) and the `ℓ²` operator norm bound each local
factor.

## Main results

* `TauCeti.FramedHermitianSpace.exists_one_le_pow_mul_prod_norm`: the archimedean stretching lower
  bound for rational points pairing short lattice vectors non-trivially.

## Attribution

The statement follows `[ShortProof]`, `src/Lib/Adelic/TraceFormula/Stretch.lean`
(`New.Space.exists_one_le_pow_mul_prod_norm`) in `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`);
the formalization here is independent of that code.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped Matrix.Norms.L2Operator NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The complex matrix of an element of `adelicUnitaryGroup E s` at an infinite place `w`. -/
private def archMatrixAt (w : InfinitePlace E) (g : adelicUnitaryGroup E s) : Matrix ι ι ℂ :=
  ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)).map
    ((InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w))

/-- At an infinite place `w`, a rational point `γ` acts on `V.archCoordsAt w` by
`archMatrixAt w (V.rationalEmbedding γ)`. -/
private theorem norm_archCoordsAt_mulVec_le (V : FramedHermitianSpace E s)
    (γ : unitaryGroupOf V.gram) (w : InfinitePlace E) (y : ι → E) :
    ‖V.archCoordsAt w (((γ : GL ι E) : Matrix ι ι E) *ᵥ y)‖ ≤
      ‖archMatrixAt w (V.rationalEmbedding γ)‖ * ‖V.archCoordsAt w y‖ := by
  have hvec : V.archCoordsAt w (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      WithLp.toLp 2 (archMatrixAt w (V.rationalEmbedding γ) *ᵥ (V.archCoordsAt w y).ofLp) := by
    ext i
    simp only [archCoordsAt_apply]
    rw [V.archCoords_apply_eq_sum_mul_archCoords_smul (V.rationalEmbedding γ), mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [archMatrixAt, Matrix.map_apply, RingHom.comp_apply, Pi.evalRingHom_apply,
      V.archCoords_smul_rationalEmbedding_mulVec γ y, archCoordsAt_apply]
  rw [hvec]
  exact Matrix.l2_opNorm_mulVec _ _

/-- Place-by-place upper bound for the archimedean absolute value of `N * ⟨y', γ y⟩`. -/
private theorem infinitePlace_mul_gram_le (V : FramedHermitianSpace E s)
    (γ : unitaryGroupOf V.gram) (y y' : ι → E) (N : ℕ) {δ : ℝ}
    (hδ : V.vectorLength y * V.vectorLength y' ≤ δ) (w : InfinitePlace E) :
    w ((N : E) * (star y' ⬝ᵥ V.gram *ᵥ (((γ : GL ι E) : Matrix ι ι E) *ᵥ y))) ≤
      (N : ℝ) * δ * ‖archMatrixAt w (V.rationalEmbedding γ)‖ := by
  set γy : ι → E := ((γ : GL ι E) : Matrix ι ι E) *ᵥ y
  set z : E := star y' ⬝ᵥ V.gram *ᵥ γy
  have h1 : w ((N : E) * z) = (N : ℝ) * w z := by
    rw [map_mul, ← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  have h2 := V.norm_archCoordsAt_mulVec_le γ w y
  have h3 := V.norm_embedding_gram_le w y' γy
  have hlen : 0 ≤ V.vectorLength y' := V.vectorLength_nonneg y'
  calc w ((N : E) * z)
      = (N : ℝ) * w z := h1
    _ ≤ (N : ℝ) * (‖V.archCoordsAt w y'‖ * ‖V.archCoordsAt w γy‖) := by gcongr
    _ ≤ (N : ℝ) * (V.vectorLength y' *
          (‖archMatrixAt w (V.rationalEmbedding γ)‖ * V.vectorLength y)) := by
        grw [h2, V.norm_archCoordsAt_le_vectorLength w y', V.norm_archCoordsAt_le_vectorLength w y]
    _ = (N : ℝ) * (V.vectorLength y * V.vectorLength y') *
          ‖archMatrixAt w (V.rationalEmbedding γ)‖ := by ring
    _ ≤ (N : ℝ) * δ * ‖archMatrixAt w (V.rationalEmbedding γ)‖ := by gcongr

/-- **Archimedean stretching for rational points pairing short lattice vectors.** For a compact
set `Ω` in the finite adelic unitary group `G_f`, there is `c > 0` such that whenever `y, y'` lie
in the lattice of a moved framed hermitian space `V·x` with product of lengths at most `δ`, and
`γ ∈ U(J)(E)` satisfies `(x⁻¹ γ x)_f ∈ Ω` and `⟨y', γ y⟩ ≠ 0`, the product of the `ℓ²` operator
norms of `(x⁻¹ γ x)_∞` across all infinite places of `E` satisfies
`1 ≤ (c · δ)^|InfinitePlace E| · ∏_w ‖(x⁻¹ γ x)_w‖`. -/
theorem exists_one_le_pow_mul_prod_norm {Ω : Set (finiteAdelicUnitaryGroup E ι)}
    (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : FramedHermitianSpace E s) (x : adelicUnitaryGroup E s)
      (γ : unitaryGroupOf V.gram) (y y' : ι → E) (δ : ℝ),
      y ∈ (MulOpposite.op x • V).lattice → y' ∈ (MulOpposite.op x • V).lattice →
      (MulOpposite.op x • V).vectorLength y * (MulOpposite.op x • V).vectorLength y' ≤ δ →
      adelicUnitaryGroup.finitePart E s (x⁻¹ * V.rationalEmbedding γ * x) ∈ Ω →
      star y' ⬝ᵥ V.gram *ᵥ (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) ≠ 0 →
      1 ≤ (c * δ) ^ Fintype.card (InfinitePlace E) *
        ∏ w : InfinitePlace E,
          ‖(((x⁻¹ * V.rationalEmbedding γ * x :
              GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)).map
            ((InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)))‖ := by
  obtain ⟨N, hN0, hN⟩ := exists_nsmul_mem_lattice_of_mem_lattice_smul
    (hΩ.image (adelicUnitaryGroup.continuous_ofFinite s))
  refine ⟨(N : ℝ), Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0),
    fun V x γ y y' δ hy hy' hδ hγ hne ↦ ?_⟩
  set V' := MulOpposite.op x • V
  set t := x⁻¹ * V.rationalEmbedding γ * x
  set γy : ι → E := ((γ : GL ι E) : Matrix ι ι E) *ᵥ y
  set z : E := star y' ⬝ᵥ V.gram *ᵥ γy
  have ht : V'.rationalEmbedding γ = t := by
    simpa only [V', t, MulOpposite.unop_op, MulAut.conj_apply, inv_inv] using
      V.rationalEmbedding_smul (MulOpposite.op x) γ
  have hNγy : N • γy ∈ V'.lattice := by
    refine hN _ ⟨adelicUnitaryGroup.finitePart E s t, hγ, rfl⟩ V' γy ?_
    simpa only [ht, mem_lattice_iff, frame_smul, MulOpposite.unop_op, Prod.snd_mul,
      adelicUnitaryGroup.coe_ofFinite, adelicUnitaryGroup.coe_finitePart] using
      (V'.mulVec_mem_lattice_smul_rationalEmbedding_iff γ).2 hy
  have hint : IsIntegral ℤ ((N : E) * z) := by
    simpa only [z, V', gram_smul, ← Nat.cast_smul_eq_nsmul E, mulVec_smul, dotProduct_smul,
      smul_eq_mul] using V'.isIntegral_star_dotProduct_gram_mulVec hNγy hy'
  have hprod_ge : (1 : ℝ) ≤ ∏ w : InfinitePlace E, w ((N : E) * z) := by
    let a : 𝓞 E := ⟨(N : E) * z, hint⟩
    have ha0 : a ≠ 0 := fun h ↦ mul_ne_zero (Nat.cast_ne_zero.2 hN0) hne (congrArg Subtype.val h)
    have ha_coe : (a : E) = (N : E) * z := RingOfIntegers.coe_mk hint
    have hsq : (1 : ℝ) ≤ (∏ w : InfinitePlace E, w ((N : E) * z)) ^ 2 := by
      rw [← Finset.prod_pow]
      simpa only [ha_coe, ((inferInstance : IsTotallyComplex E).isComplex _).mult_eq_two] using
        one_le_prod_infinitePlace_pow_mult ha0
    have hnn : 0 ≤ ∏ w : InfinitePlace E, w ((N : E) * z) :=
      Finset.prod_nonneg fun w _ ↦ AbsoluteValue.nonneg w.val _
    nlinarith
  calc 1 ≤ ∏ w : InfinitePlace E, w ((N : E) * z) := hprod_ge
    _ ≤ ∏ w : InfinitePlace E, (N : ℝ) * δ * ‖archMatrixAt w t‖ := by
        gcongr with w
        simpa only [ht, V', gram_smul] using V'.infinitePlace_mul_gram_le γ y y' N hδ w
    _ = ((N : ℝ) * δ) ^ Fintype.card (InfinitePlace E) *
          ∏ w : InfinitePlace E, ‖archMatrixAt w t‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end TauCeti.FramedHermitianSpace
