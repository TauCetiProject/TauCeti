/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.SimpleZero
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CoprimeFactors.BlockLocus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Charpoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.RationalRadical
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound

/-!
# Automorphic kernels, polynomial by polynomial

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, with Gram matrix `J`. For a
set `S` of polynomials over `E`, the partial kernel of `k ⊗ φ` over the rational points
`γ ∈ U(J)(E⁺)` with characteristic polynomial in `S`
(`TauCeti.FramedHermitianSpace.charpolyPreimage`) is, on the diagonal,

`x ↦ ∑_{γ : χ_γ ∈ S} (k ⊗ φ)(x⁻¹ γ x)`.

Its integral over `x` modulo rational points is the part of the geometric side of the trace formula
given by `S`. This file proves the properties of the integrand that hold at each point `x`.

## Main results

* `TauCeti.FramedHermitianSpace.partialKernel_charpolyPreimage_rationalEmbedding_mul_mul`: the
  kernel sum over `S` is invariant under translating both variables by a rational point.
* `TauCeti.FramedHermitianSpace.partialKernel_charpolyPreimage_inter_mul_rationalEmbedding_mul`:
  over the points of `S` that keep a cusp of `V · x`, the kernel sum is left invariant under the
  rational points of its unipotent radical.
* `TauCeti.FramedHermitianSpace.hasSum_partialKernel_charpolyPreimage`: the kernel sum over all
  rational points is the sum over the polynomials `R` of the kernel sums over the points with
  characteristic polynomial `R`.
* `TauCeti.FramedHermitianSpace.partialKernel_charpolyPreimage_eq_zero`: the kernel sum over `S`
  vanishes if `φ` vanishes on the characteristic polynomial loci at `w` of the images of `R ∈ S`.
* `TauCeti.FramedHermitianSpace.exists_isCoprime_mul_of_partialKernel_charpolyPreimage_ne_zero`: if
  the points of the support of `φ` have a simple zero at some finite place and the kernel sum of a
  reducible `R` does not vanish, then `R` is a product of two coprime non-units
  (`Matrix.HasSimpleZero.exists_isCoprime_mul_of_charpoly_eq`).

## References

* Y. Flicker, D. Kazhdan, *A simple trace formula*, J. Analyse Math. **50** (1988), 189-200, for
  the simple trace formula, in which the reducible polynomials do not contribute.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean`, declarations
`New.Space.tsum_polyTerm_ratEmbed_mul`,
`New.Space.tendsto_tsum_polyTerm`, `New.Space.geometricSide_singleton_eq_zero_of_forall` and
`New.Space.geometricSide_singleton_eq_zero`. There the last two are about integrals over `x`; here
they are proved for the integrand.
-/

public section

open IsDedekindDomain Matrix NumberField Polynomial

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

variable (k : infiniteAdelicUnitaryGroup E s → ℂ)

/-- The sum of `(k ⊗ φ)(x⁻¹ γ x)` over the rational points `γ` with characteristic polynomial in `S`
is invariant under left translation of `x` by rational points; more generally, the kernel sum of
`(k ⊗ φ)(g⁻¹ γ x)` is invariant under translating `g` and `x` by the same rational point. -/
theorem partialKernel_charpolyPreimage_rationalEmbedding_mul_mul
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (S : Set E[X]) (δ : unitaryGroupOf V.gram)
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ (V.charpolyPreimage S) (V.rationalEmbedding δ * g)
        (V.rationalEmbedding δ * x) =
      V.partialKernel k φ (V.charpolyPreimage S) g x :=
  V.partialKernel_rationalEmbedding_mul_mul k φ (fun γ ↦ by simp) g x

/-- Let `X` be a cusp of the moved space `V · x` and `ν` a rational point of its adelic unipotent
radical. The partial kernel of `V` over the points that keep the span of the columns of `X`, with
characteristic polynomial in `S`, does not change when its first point `x y` becomes
`x ν y`. -/
theorem partialKernel_charpolyPreimage_inter_mul_rationalEmbedding_mul
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {p : Type*} [Finite p] {X : Matrix ι p E}
    {x : adelicUnitaryGroup E s} {ν : unitaryGroupOf V.gram}
    (hν : (MulOpposite.op x • V).rationalEmbedding ν ∈
      adelicUnipotentRadical s ((MulOpposite.op x • V).adelicFrameInvMul X))
    (S : Set E[X]) (y h : adelicUnitaryGroup E s) :
    V.partialKernel k φ (V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)})
      (x * ((MulOpposite.op x • V).rationalEmbedding ν * y)) h =
    V.partialKernel k φ (V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)}) (x * y) h := by
  have key := (MulOpposite.op x • V).mul_mem_charpolyPreimage_inter_iff hν S
  rw [charpolyPreimage_smul] at key
  rw [rationalEmbedding_op_smul, show x * (x⁻¹ * V.rationalEmbedding ν * x * y) =
    V.rationalEmbedding ν * (x * y) by simp [mul_assoc]]
  exact V.partialKernel_rationalEmbedding_mul k φ key (x * y) h

variable {k}

/-- **The kernel, polynomial by polynomial.** Let `|k(z)| ‖z‖ ^ B` be bounded for some `B > 4 n²`,
where `‖z‖` is the product of the operator norms at the infinite places, and let `φ` be bounded with
compact support. Then the kernel sum of `k ⊗ φ` over all rational points is the sum over all
polynomials `R` of the kernel sums over the rational points with characteristic polynomial `R`. -/
theorem hasSum_partialKernel_charpolyPreimage {B : ℕ} (hB : 4 * Fintype.card ι ^ 2 < B)
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * infiniteAdelicUnitaryGroup.size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) (g x : adelicUnitaryGroup E s) :
    HasSum (fun R : E[X] ↦ V.partialKernel k φ (V.charpolyPreimage {R}) g x)
      (V.partialKernel k φ Set.univ g x) := by
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_le hB hk hφc hφb
  simpa only [Set.univ_inter, ← charpolyPreimage_def] using
    V.hasSum_partialKernel_inter_preimage
      (fun γ : unitaryGroupOf V.gram ↦ ((γ : GL ι E) : Matrix ι ι E).charpoly)
      (hC Set.univ g x).1.of_norm

variable (k) in
/-- If `φ` vanishes on the characteristic polynomial locus at the finite place `w` of the image of
every `R ∈ S`, that is at every point of `G_f` whose component at `w` has as its characteristic
polynomial the image of some `R ∈ S`, then the sum of `(k ⊗ φ)(x⁻¹ γ x)` over the
rational points `γ` with characteristic polynomial in `S` is zero. -/
theorem partialKernel_charpolyPreimage_eq_zero (w : HeightOneSpectrum (𝓞 E)) {S : Set E[X]}
    {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφ : ∀ R ∈ S, ∀ y ∈ finiteAdelicUnitaryGroup.charpolyLocus E ι w
      (R.map (algebraMap E (w.adicCompletion E))), φ y = 0) (x : adelicUnitaryGroup E s) :
    V.partialKernel k φ (V.charpolyPreimage S) x x = 0 :=
  V.partialKernel_eq_zero_of_forall k fun γ hγ ↦
    hφ _ (V.mem_charpolyPreimage_iff.1 hγ) _
      (finiteAdelicUnitaryGroup.mem_charpolyLocus.2 (V.charpoly_proj_finitePart_inv_mul_mul w γ x))

/-- **Reducible polynomials.** Suppose that the component at the finite place `w` of every point of
`G_f` where `φ` does not vanish is integral with `0` as a simple root of its characteristic
polynomial modulo `w`. If `R` is not irreducible and the sum of `(k ⊗ φ)(x⁻¹ γ x)` over the rational
points `γ` with characteristic polynomial `R` is not zero, then `R` is a product of two coprime
non-units. -/
theorem exists_isCoprime_mul_of_partialKernel_charpolyPreimage_ne_zero (w : HeightOneSpectrum (𝓞 E))
    {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφ : ∀ y, φ y ≠ 0 → HasSimpleZero (w.adicCompletionIntegers E)
      (finiteAdelicUnitaryGroup.proj E ι w y : Matrix ι ι (w.adicCompletion E)))
    {R : E[X]} (hR : ¬Irreducible R) {x : adelicUnitaryGroup E s}
    (h : V.partialKernel k φ (V.charpolyPreimage {R}) x x ≠ 0) :
    ∃ A B : E[X], IsCoprime A B ∧ ¬IsUnit A ∧ ¬IsUnit B ∧ R = A * B := by
  classical
  obtain ⟨γ, rfl, hγ⟩ : ∃ γ : unitaryGroupOf V.gram,
      ((γ : GL ι E) : Matrix ι ι E).charpoly = R ∧
      φ (adelicUnitaryGroup.finitePart E s (x⁻¹ * V.rationalEmbedding γ * x)) ≠ 0 := by
    by_contra! h_zero
    exact h (V.partialKernel_eq_zero_of_forall k fun γ hγ ↦
      h_zero γ (V.mem_charpolyPreimage_iff.1 hγ))
  exact (hφ _ hγ).exists_isCoprime_mul_of_charpoly_eq
    (V.charpoly_proj_finitePart_inv_mul_mul w γ x) hR

end TauCeti.FramedHermitianSpace
