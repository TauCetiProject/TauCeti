/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.SimpleZero
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
import TauCeti.RingTheory.Coprime.Splitting

/-!
# Automorphic kernels, polynomial by polynomial

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, with Gram matrix `J`. For a
set `S` of polynomials over `E`, the partial kernel of `k ⊗ φ` over the rational points
`γ ∈ U(J)(E)` with characteristic polynomial in `S` is, on the diagonal,

`x ↦ ∑_{γ : χ_γ ∈ S} (k ⊗ φ)(x⁻¹ γ x)`.

Its integral over `x` modulo rational points is the part of the geometric side of the trace formula
given by `S`. This file proves the properties of the integrand that hold at each point `x`.

## Main results

* `TauCeti.FramedHermitianSpace.charpoly_proj_finitePart_inv_mul_mul`: at a finite place `w` the
  characteristic polynomial of `x⁻¹ γ x` is that of `γ`, read over `E_w`.
* `TauCeti.FramedHermitianSpace.partialKernel_charpoly_rationalEmbedding_mul`: the kernel sum over
  `S` is invariant under rational points.
* `TauCeti.FramedHermitianSpace.hasSum_partialKernel_charpoly`: the kernel sum over all rational
  points is the sum over the polynomials `R` of the kernel sums over the points with characteristic
  polynomial `R`.
* `TauCeti.FramedHermitianSpace.partialKernel_charpoly_eq_zero`: the kernel sum over `S` vanishes
  if `φ` vanishes at the points whose component at `w` has its characteristic polynomial in `S`.
* `TauCeti.FramedHermitianSpace.exists_isCoprime_mul_of_partialKernel_charpoly_ne_zero`: if the
  points of the support of `φ` have a simple zero at some finite place and the kernel sum of a
  reducible `R` does not vanish, then `R` is a product of two coprime non-units.

## References

* Y. Flicker, D. Kazhdan, *A simple trace formula*, J. Analyse Math. **50** (1988), 189-200, for
  the simple trace formula, in which the reducible polynomials do not contribute.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean`, declarations
`New.Space.charpoly_atPlace_conj_ratEmbed`, `New.Space.tsum_polyTerm_ratEmbed_mul`,
`New.Space.tendsto_tsum_polyTerm`, `New.Space.geometricSide_singleton_eq_zero_of_forall` and
`New.Space.geometricSide_singleton_eq_zero`. There the last two are about integrals over `x`; here
they are proved for the integrand.
-/

public section

open IsDedekindDomain Matrix NumberField Polynomial

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The component at a finite place `w` of a rational point `γ`, embedded in `G_f`, has the
characteristic polynomial of `γ`, read over `E_w`. -/
@[simp]
theorem charpoly_proj_finiteRationalEmbedding (w : HeightOneSpectrum (𝓞 E))
    (γ : unitaryGroupOf V.gram) :
    (finiteAdelicUnitaryGroup.proj E ι w (V.finiteRationalEmbedding γ) :
        Matrix ι ι (w.adicCompletion E)).charpoly =
      ((γ : GL ι E) : Matrix ι ι E).charpoly.map (algebraMap E (w.adicCompletion E)) := by
  set f := (FiniteAdeleRing.proj E w).toRingHom
  have hf : f.comp (algebraMap E (FiniteAdeleRing (𝓞 E) E)) = algebraMap E (w.adicCompletion E) :=
    (FiniteAdeleRing.proj E w).toAlgHom.comp_algebraMap
  have h : finiteAdelicUnitaryGroup.proj E ι w (V.finiteRationalEmbedding γ) =
      (GeneralLinearGroup.map f V.frame.2)⁻¹ *
        GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) γ *
          GeneralLinearGroup.map f V.frame.2 := by
    rw [finiteAdelicUnitaryGroup.proj_eq_map, coe_finiteRationalEmbedding, map_mul, map_mul,
      map_inv, ← hf, GeneralLinearGroup.map_comp]
    -- The two sides differ by unfolding the composition of homomorphisms.
    rfl
  rw [h, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj', ← charpoly_map]
  -- The matrix of `GeneralLinearGroup.map f g` is by definition that of `g` with `f` applied.
  rfl

/-- At a finite place `w`, the component of `x⁻¹ γ x` has the characteristic polynomial of the
rational point `γ`, read over `E_w`. -/
theorem charpoly_proj_finitePart_inv_mul_mul (w : HeightOneSpectrum (𝓞 E))
    (γ : unitaryGroupOf V.gram) (x : adelicUnitaryGroup E s) :
    (finiteAdelicUnitaryGroup.proj E ι w
        (adelicUnitaryGroup.finitePart E s (x⁻¹ * V.rationalEmbedding γ * x)) :
          Matrix ι ι (w.adicCompletion E)).charpoly =
      ((γ : GL ι E) : Matrix ι ι E).charpoly.map (algebraMap E (w.adicCompletion E)) := by
  rw [← V.charpoly_proj_finiteRationalEmbedding w γ, ← finitePart_rationalEmbedding]
  simp only [map_mul, map_inv, Units.val_mul, coe_units_inv, charpoly_units_conj']

/-- The characteristic polynomial of a rational point. -/
local notation "χ_V" => fun γ : unitaryGroupOf (gram V) ↦
  charpoly (Units.val (Subtype.val γ))

variable (k : infiniteAdelicUnitaryGroup E s → ℂ)

/-- The sum of `(k ⊗ φ)(x⁻¹ γ x)` over the rational points `γ` with characteristic polynomial in `S`
is invariant under left translation of `x` by rational points. -/
theorem partialKernel_charpoly_rationalEmbedding_mul (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (S : Set E[X]) (δ : unitaryGroupOf V.gram) (x : adelicUnitaryGroup E s) :
    V.partialKernel k φ (χ_V ⁻¹' S) (V.rationalEmbedding δ * x) (V.rationalEmbedding δ * x) =
      V.partialKernel k φ (χ_V ⁻¹' S) x x :=
  V.partialKernel_rationalEmbedding_mul_mul k φ (fun γ ↦ by simp) x x

variable {k}

/-- **The kernel, polynomial by polynomial.** Let `|k(z)| ‖z‖ ^ B` be bounded for some `B > 4 n²`,
where `‖z‖` is the product of the operator norms at the infinite places, and let `φ` be bounded with
compact support. Then the kernel sum of `k ⊗ φ` over all rational points is the sum over all
polynomials `R` of the kernel sums over the rational points with characteristic polynomial `R`. -/
theorem hasSum_partialKernel_charpoly {B : ℕ} (hB : 4 * Fintype.card ι ^ 2 < B)
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * infiniteAdelicUnitaryGroup.size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) (g x : adelicUnitaryGroup E s) :
    HasSum (fun R : E[X] ↦ V.partialKernel k φ (χ_V ⁻¹' {R}) g x)
      (V.partialKernel k φ Set.univ g x) := by
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_le hB hk hφc hφb
  simpa only [Set.univ_inter] using
    V.hasSum_partialKernel_inter_preimage χ_V (hC Set.univ g x).1.of_norm

variable (k) in
/-- If `φ` vanishes at every point of `G_f` whose component at the finite place `w` has as its
characteristic polynomial the image of some `R ∈ S`, then the sum of `(k ⊗ φ)(x⁻¹ γ x)` over the
rational points `γ` with characteristic polynomial in `S` is zero. -/
theorem partialKernel_charpoly_eq_zero (w : HeightOneSpectrum (𝓞 E)) {S : Set E[X]}
    {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφ : ∀ R ∈ S, ∀ y, (finiteAdelicUnitaryGroup.proj E ι w y :
      Matrix ι ι (w.adicCompletion E)).charpoly = R.map (algebraMap E (w.adicCompletion E)) →
        φ y = 0) (x : adelicUnitaryGroup E s) :
    V.partialKernel k φ (χ_V ⁻¹' S) x x = 0 :=
  V.partialKernel_eq_zero_of_forall k fun γ hγ ↦
    hφ _ hγ _ (V.charpoly_proj_finitePart_inv_mul_mul w γ x)

/-- **Reducible polynomials.** Suppose that the component at the finite place `w` of every point of
`G_f` where `φ` does not vanish is integral with `0` as a simple root of its characteristic
polynomial modulo `w`. If `R` is not irreducible and the sum of `(k ⊗ φ)(x⁻¹ γ x)` over the rational
points `γ` with characteristic polynomial `R` is not zero, then `R` is a product of two coprime
non-units. -/
theorem exists_isCoprime_mul_of_partialKernel_charpoly_ne_zero (w : HeightOneSpectrum (𝓞 E))
    {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφ : ∀ y, φ y ≠ 0 → HasSimpleZero (w.adicCompletionIntegers E)
      (finiteAdelicUnitaryGroup.proj E ι w y : Matrix ι ι (w.adicCompletion E)))
    {R : E[X]} (hR : ¬Irreducible R) {x : adelicUnitaryGroup E s}
    (h : V.partialKernel k φ (χ_V ⁻¹' {R}) x x ≠ 0) :
    ∃ A B : E[X], IsCoprime A B ∧ ¬IsUnit A ∧ ¬IsUnit B ∧ R = A * B := by
  classical
  obtain ⟨γ, rfl, hγ⟩ : ∃ γ : unitaryGroupOf V.gram, χ_V γ = R ∧
      φ (adelicUnitaryGroup.finitePart E s (x⁻¹ * V.rationalEmbedding γ * x)) ≠ 0 := by
    by_contra! h_zero
    exact h (V.partialKernel_eq_zero_of_forall k h_zero)
  have h_monic : (χ_V γ).Monic := charpoly_monic _
  -- A proper power stays one over `E_w`, where the simple zero excludes it.
  have h_pow (Q : E[X]) (j : ℕ) (hj : 1 < j) : χ_V γ ≠ Q ^ j := fun hQ ↦
    (hφ _ hγ).charpoly_ne_pow (Q.map (algebraMap E (w.adicCompletion E))) hj <| by
      rw [V.charpoly_proj_finitePart_inv_mul_mul w γ x, ← Polynomial.map_pow, ← hQ]
  refine PrincipalIdealRing.exists_isCoprime_mul_of_not_irreducible_of_not_associated_pow
    h_monic.ne_zero (fun hu ↦ h_pow 1 2 one_lt_two ?_) hR fun p j hp_irr hj hp ↦
      h_pow (normalize p) j hj ?_
  · rw [one_pow]
    exact h_monic.isUnit_iff.1 hu
  · exact eq_of_monic_of_associated h_monic ((monic_normalize hp_irr.ne_zero).pow j)
      (hp.trans (normalize_associated p).symm.pow_pow)

end TauCeti.FramedHermitianSpace
