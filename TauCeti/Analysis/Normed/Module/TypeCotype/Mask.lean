/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.ProductRandomization
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Double
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.Order.Fin.Embedding
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Multiplier constants for random double sums

For a square array `x : Fin k × Fin k → E` and a scalar array `a`, the entrywise product `a • x`
can be compared with `x` in the double random norm `MeasureTheory.Measure.doubleNorm ν s`, which
randomizes the entry `(i, j)` by the product `εᵢ ε'ⱼ` of a row and a column coefficient.

* `TauCeti.TypeCotype.Mask` distinguishes two classes of multipliers: `Mask.full`, all scalar
  arrays with entries in the closed unit ball, and `Mask.lower`, the lower triangular indicator
  including the diagonal.
* `TauCeti.TypeCotype.maskConst E M ν s` is the supremum, over all sizes and all multipliers of the
  class `M`, of the ratios `doubleNorm ν s (a • x) / doubleNorm ν s x`. For the full class it is
  the constant `αₛ`, for the lower class the triangular truncation constant `Δₛ`.

For a sign-symmetric unimodular probability law the mask constant is the optimal multiplier in
the finite test (`TauCeti.TypeCotype.maskConst_le_iff`). For a unit probability law, such as real
signs or complex phases, the full mask constant dominates the triangular one and both comparison
constants `TauCeti.TypeCotype.alphaPlus` and `TauCeti.TypeCotype.alphaMinus`, and for `1 ≤ s` it is
at most their product:

* `TauCeti.TypeCotype.maskConst_le_maskConst_full`: `Δₛ ≤ αₛ`;
* `TauCeti.TypeCotype.alphaPlus_le_maskConst_full`: `αₛ⁺ ≤ αₛ`;
* `TauCeti.TypeCotype.alphaMinus_le_maskConst_full`: `αₛ⁻ ≤ αₛ`;
* `TauCeti.TypeCotype.maskConst_full_le_alphaPlus_mul_alphaMinus`: `αₛ ≤ αₛ⁺ αₛ⁻`. This upper
  bound holds for every symmetric probability law, including a standard Gaussian law.

The two lower bounds average over independent entry multipliers: by
`MeasureTheory.Measure.lawNorm_eq_eLpNorm_doubleNorm_smul`, the random norm with independent entry
coefficients is the Lˢ average of the double norms of the arrays `θ • x`, and each of these is
comparable to the double norm of `x` because `θ` and its entrywise inverse are full masks. The
upper bound passes through independent entries and uses the contraction principle there. All
four estimates hold at every moment, including infinity, except that the upper bound needs
`1 ≤ s`. Zero padding reduces rectangular arrays to square ones.

The triangular constant also controls every threshold multiplier on a rectangular array, which
keeps the entries `(i, j)` with `c j ≤ r i` for arbitrary labels of the rows and columns in a
linear order (`TauCeti.TypeCotype.doubleNorm_ite_le_maskConst_lower_mul`): sorting rows and
columns together by their labels makes the kept entries lower triangular.

Rotating the rows and columns of an array compares different coefficient laws: for a σ-finite law
`g` invariant under every scalar of norm one, both mask constants are at most those of any
unimodular probability law, symmetric or not
(`TauCeti.TypeCotype.maskConst_le_maskConst_of_symmetricLaw`). On complex spaces the constants for
uniform phases are therefore at most those for real signs.

The lower class has a single multiplier of each size, so the triangular truncation constant is a
supremum over square arrays only (`TauCeti.TypeCotype.maskConst_lower_eq`). Pushing a σ-finite
real coefficient law into the scalar field of a real or complex space therefore leaves it unchanged
(`MeasureTheory.Measure.maskConst_lower_map_ofReal`), and for such a law a norm-preserving additive
map from `E` into a real normed space `F` bounds the constant of `E` by that of `F`
(`AddMonoidHom.maskConst_lower_map_ofReal_le_of_isometry`).

For every coefficient law the mask constants are stable under embeddings, and for a σ-finite
law under passage to Bochner spaces:

* `TauCeti.TypeCotype.maskConst_le_of_distortion`: a linear embedding of `E` into `F` with
  distortion `D` gives `maskConst E ≤ D * maskConst F`;
* `TauCeti.TypeCotype.maskConst_Lp_eq`: for `1 ≤ s < ∞` and a measure with a set of finite
  positive measure, `Lˢ(μ; E)` has the same mask constants as `E` at the matching moment `s`.

For the upper bound `TauCeti.TypeCotype.maskConst_Lp_le`, Fubini's theorem
(`MeasureTheory.Measure.doubleNorm_Lp_eq_eLpNorm_doubleNorm`) writes the double random norm in
`Lˢ(μ; E)` as the `Lˢ(μ)` norm of the pointwise double random norms in `E`; when the latter norm
is finite, the pointwise norms are finite almost everywhere and the finite test applies there.
The lower bound `TauCeti.TypeCotype.maskConst_le_maskConst_Lp` embeds `E` by the indicator of a
set of finite positive measure, which multiplies all norms by the same factor.

Changing positive finite moments costs the square of the product of the single-sum moment
multipliers, for both mask classes:

* `TauCeti.TypeCotype.maskConst_le_sq_mul_of_momentBounds`: for a unimodular probability law,
  single-sum moment multipliers `K` and `L` in the two directions give the factor `(K * L)²`;
* `TauCeti.TypeCotype.maskConst_lt_top_iff_of_momentBounds`: for every probability law with such
  multipliers, finiteness of either mask constant is the same at both moments.

Real signs use Kahane's multipliers. Complex unit and standard circular Gaussian laws use the
complex Kahane estimate through any intermediate moment at least one. Moments below one are
included, and no completeness assumption is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, Definitions 7.5.1–7.5.2 and Propositions 7.5.3–7.5.4, pp. 130–132, and
  Definition 7.5.7, p. 136, and Proposition 7.5.8, p. 136.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

/-- The two classes of entrywise multipliers on square arrays: `Mask.full` consists of all scalar
arrays with entries in the closed unit ball, and `Mask.lower` of the lower triangular indicator
including the diagonal. -/
inductive Mask where
  /-- All scalar arrays with entries of norm at most one. -/
  | full
  /-- The lower triangular indicator, including the diagonal. -/
  | lower
  deriving DecidableEq

namespace Mask

variable {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}

/-- The scalar arrays belonging to a class of multipliers: for `Mask.full` the arrays with entries
of norm at most one, and for `Mask.lower` the indicator of the entries `(i, j)` with `j ≤ i`. -/
def Allowed : Mask → (Fin n × Fin n → 𝕜) → Prop
  | .full, a => ∀ ij, ‖a ij‖ ≤ 1
  | .lower, a => ∀ ij, a ij = if ij.2 ≤ ij.1 then 1 else 0

/-- A full multiplier is a scalar array with entries in the closed unit ball. -/
@[simp]
theorem allowed_full_iff {a : Fin n × Fin n → 𝕜} : full.Allowed a ↔ ∀ ij, ‖a ij‖ ≤ 1 := .rfl

/-- The lower multiplier is the indicator of the lower triangle, including the diagonal. -/
@[simp]
theorem allowed_lower_iff {a : Fin n × Fin n → 𝕜} :
    lower.Allowed a ↔ ∀ ij, a ij = if ij.2 ≤ ij.1 then 1 else 0 := .rfl

/-- Every multiplier of a class has entries in the closed unit ball, so it is a full
multiplier. -/
theorem Allowed.full {M : Mask} {a : Fin n × Fin n → 𝕜} (ha : M.Allowed a) : full.Allowed a := by
  cases M with
  | full => exact ha
  | lower =>
    intro ij
    rw [ha ij]
    split_ifs <;> simp

end Mask

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The mask constant of a class `M` of multipliers: the supremum, over square arrays of every
size and every multiplier `a` of the class, of the ratio of the double random norm of the
entrywise product `a • x` to that of `x`. For `Mask.full` this is the contraction constant `αₛ`,
and for `Mask.lower` the triangular truncation constant `Δₛ`. For a sign-symmetric unimodular
probability law it is the optimal multiplier in the corresponding finite test
(`TauCeti.TypeCotype.maskConst_le_iff`). -/
def maskConst (M : Mask) (ν : Measure 𝕜) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜) (_ : M.Allowed a),
    doubleNorm ν s (a • x) / doubleNorm ν s x

variable {E} {M : Mask} {ν : Measure 𝕜} {s : ℝ≥0∞} {k : ℕ}

/-- The ratio formula for the mask constant. -/
theorem maskConst_def : maskConst E M ν s =
    ⨆ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜) (_ : M.Allowed a),
      doubleNorm ν s (a • x) / doubleNorm ν s x := (rfl)

/-- Every array and every multiplier of the class bound the mask constant from below. -/
theorem div_le_maskConst (x : Fin k × Fin k → E) {a : Fin k × Fin k → 𝕜} (ha : M.Allowed a) :
    doubleNorm ν s (a • x) / doubleNorm ν s x ≤ maskConst E M ν s := by
  rw [maskConst_def]
  exact le_iSup_of_le k <| le_iSup_of_le x <| le_iSup_of_le a <| le_iSup_of_le ha le_rfl

/-- A constant passing every finite test bounds the mask constant. -/
theorem maskConst_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜), M.Allowed a →
      doubleNorm ν s (a • x) ≤ C * doubleNorm ν s x) :
    maskConst E M ν s ≤ C := by
  rw [maskConst_def]
  exact iSup_le fun k ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦
    ENNReal.div_le_of_le_mul (h k x a ha)

/-- The triangular truncation constant as a supremum over square arrays: the lower class has a
single multiplier of each size, whose entrywise product keeps the entries `(i, j)` with `j ≤ i`. -/
theorem maskConst_lower_eq : maskConst E .lower ν s = ⨆ (k : ℕ) (x : Fin k × Fin k → E),
    doubleNorm ν s (fun ij ↦ if ij.2 ≤ ij.1 then x ij else 0) / doubleNorm ν s x := by
  have hmul {k : ℕ} {a : Fin k × Fin k → 𝕜} (ha : Mask.lower.Allowed a) (x : Fin k × Fin k → E) :
      a • x = fun ij ↦ if ij.2 ≤ ij.1 then x ij else 0 := by
    funext ij
    rw [Pi.smul_apply', Mask.allowed_lower_iff.1 ha ij, ite_smul, one_smul, zero_smul]
  rw [maskConst_def]
  refine iSup_congr fun k ↦ iSup_congr fun x ↦ le_antisymm
    (iSup₂_le fun a ha ↦ (hmul ha x).symm ▸ le_rfl) ?_
  have ha : Mask.lower.Allowed fun ij : Fin k × Fin k ↦ if ij.2 ≤ ij.1 then (1 : 𝕜) else 0 :=
    Mask.allowed_lower_iff.2 fun _ ↦ rfl
  exact le_iSup₂_of_le _ ha (by rw [hmul ha x])

/-- Every class of multipliers has mask constant at most that of the full class. In particular the
triangular truncation constant `Δₛ` is at most the contraction constant `αₛ`. -/
theorem maskConst_le_maskConst_full : maskConst E M ν s ≤ maskConst E .full ν s := by
  rw [maskConst_def]
  exact iSup_le fun k ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦
    div_le_maskConst x ha.full

/-- The triangular truncation constant `Δₛ` is at most the mask constant of either class. -/
theorem maskConst_lower_le : maskConst E .lower ν s ≤ maskConst E M ν s := by
  cases M with
  | full => exact maskConst_le_maskConst_full
  | lower => exact le_rfl

/-- Two-sided comparisons of double random norms along a linear map transport either mask
constant with the product of the comparison multipliers. The coefficient laws and moments may
differ. The multiplier `A` may be infinite, but `B` must be finite to control the double norm of
the image whenever the original double norm is finite. -/
theorem _root_.LinearMap.maskConst_le_mul_of_doubleNorm_le
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {μ : Measure 𝕜} {p q A B : ℝ≥0∞} (f : E →ₗ[𝕜] F) (hB : B ≠ ∞)
    (hpq : ∀ (n : ℕ) (x : Fin n × Fin n → E),
      doubleNorm μ q x ≤ A * doubleNorm ν p (fun ij ↦ f (x ij)))
    (hqp : ∀ (n : ℕ) (x : Fin n × Fin n → E),
      doubleNorm ν p (fun ij ↦ f (x ij)) ≤ B * doubleNorm μ q x) :
    maskConst E M μ q ≤ A * B * maskConst F M ν p := by
  rw [maskConst_def]
  refine iSup_le fun n ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  let y := fun ij ↦ f (x ij)
  have hmap : (fun ij ↦ f ((a • x) ij)) = a • y := by
    funext ij
    simp only [y, Pi.smul_apply', map_smul]
  refine ENNReal.div_le_mul_mul_of_le_mul (hpq n (a • x)) (hqp n x) ?_ hB ?_
  · rw [hmap]
    exact div_le_maskConst y ha
  · intro hB₀
    simpa [hB₀] using hqp n (a • x)

end NormedField

section UnitLaw

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {M : Mask} {s C : ℝ≥0∞} {k l : ℕ}

/-- For a sign-symmetric unimodular probability law, the mask constant is an admissible
multiplier: the double random norm of `a • x` is at most the mask constant times that of `x`,
for every multiplier `a` of the class. This holds at every moment, including infinity. -/
theorem doubleNorm_smul_le_maskConst_mul [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (x : Fin k × Fin k → E) {a : Fin k × Fin k → 𝕜} (ha : M.Allowed a) :
    doubleNorm ν s (a • x) ≤ maskConst E M ν s * doubleNorm ν s x := by
  rcases eq_or_ne (doubleNorm ν s x) 0 with h0 | h0
  · -- A vanishing double norm forces the array, or the exponent, to vanish.
    rcases eq_or_ne s 0 with rfl | hs
    · rw [doubleNorm_exponent_zero]
      exact zero_le
    · rw [(doubleNorm_eq_zero_iff_of_ae_norm_eq_one hν hs).1 h0, smul_zero, doubleNorm_zero]
      exact zero_le
  exact (ENNReal.div_le_iff_le_mul (.inl h0)
    (.inl (doubleNorm_ne_top_of_ae_norm_le_one (hν.mono fun _ hz ↦ hz.le) x))).1
    (div_le_maskConst x ha)

/-- For a sign-symmetric unimodular probability law, multiplying an array entrywise by arbitrary
scalars costs at most the full mask constant times the supremum norm of the scalar array,
including for rectangular arrays.
This holds at every moment, including infinity. -/
theorem doubleNorm_smul_le_maskConst_full_mul_enorm [ν.IsNegInvariant]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : Fin k × Fin l → E) (a : Fin k × Fin l → 𝕜) :
    doubleNorm ν s (a • x) ≤ maskConst E .full ν s * ‖a‖ₑ * doubleNorm ν s x := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  let c : 𝕜 := ‖a‖
  have hc : ‖c‖ = ‖a‖ := by simp [c]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc.trans_ne (norm_ne_zero_iff.2 ha))
  let e₁ := Fin.castLEEmb (le_max_left k l)
  let e₂ := Fin.castLEEmb (le_max_right k l)
  let b := Function.extend (Prod.map e₁ e₂) (c⁻¹ • a) 0
  let y := Function.extend (Prod.map e₁ e₂) (c • x) 0
  have hb : Mask.full.Allowed b := by
    intro ij
    dsimp [b, Function.extend]
    split
    · rw [norm_mul, norm_inv, hc]
      exact (inv_mul_le_one₀ (norm_pos_iff.2 ha)).2 (norm_le_pi_norm a _)
    · simp
  have hscale : doubleNorm ν s (c • x) = ‖a‖ₑ * doubleNorm ν s x := by
    simp only [doubleNorm_def, Pi.smul_apply]
    simp_rw [smul_comm _ c, ← Finset.smul_sum]
    rw [← Pi.smul_def, eLpNorm_const_smul]
    simp [← ofReal_norm, hc]
  have h := doubleNorm_smul_le_maskConst_mul (s := s) hν y hb
  have heq : b • y = Function.extend (Prod.map e₁ e₂) (a • x) 0 := by
    ext ij
    dsimp [b, y, Function.extend]
    split <;> simp [smul_smul, mul_comm, hc0]
  simpa only [heq, y, doubleNorm_extend_zero, hscale, mul_assoc] using h

/-- **Threshold multipliers.** For a sign-symmetric unimodular probability law, restricting a
rectangular array to the entries `(i, j)` with `c j ≤ r i`, for arbitrary labels of the rows and
columns in a linear order, costs at most the triangular truncation constant. The labels need not
be monotone or distinct. This holds at every moment, including infinity. -/
theorem doubleNorm_ite_le_maskConst_lower_mul {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder α] [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (r : ι → α) (c : κ → α)
    (x : ι × κ → E) :
    doubleNorm ν s (fun ij ↦ if c ij.2 ≤ r ij.1 then x ij else 0) ≤
      maskConst E .lower ν s * doubleNorm ν s x := by
  obtain ⟨M, e₁, e₂, he⟩ := Fin.exists_embedding_le_iff r c
  let a : Fin M × Fin M → 𝕜 := fun ij ↦ if ij.2 ≤ ij.1 then 1 else 0
  have h := doubleNorm_smul_le_maskConst_mul (s := s) hν (Function.extend (Prod.map e₁ e₂) x 0)
    (M := .lower) (a := a) (Mask.allowed_lower_iff.2 fun _ ↦ rfl)
  have heq : a • Function.extend (Prod.map e₁ e₂) x 0 =
      Function.extend (Prod.map e₁ e₂) (fun ij ↦ if c ij.2 ≤ r ij.1 then x ij else 0) 0 := by
    have hinj := e₁.injective.prodMap e₂.injective
    ext ij
    by_cases hij : ∃ kl, Prod.map e₁ e₂ kl = ij
    · obtain ⟨kl, rfl⟩ := hij
      simp [a, hinj.extend_apply, he]
    · simp [Function.extend_apply' _ _ _ hij]
  simpa only [heq, doubleNorm_extend_zero] using h

/-- For a sign-symmetric unimodular probability law, a constant bounds the mask constant exactly
when it passes every finite test with multipliers of the class. -/
theorem maskConst_le_iff [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : maskConst E M ν s ≤ C ↔
    ∀ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜), M.Allowed a →
      doubleNorm ν s (a • x) ≤ C * doubleNorm ν s x :=
  ⟨fun h _ x _ ha ↦ (doubleNorm_smul_le_maskConst_mul hν x ha).trans (mul_le_mul_left h _),
    maskConst_le_of_forall⟩

/-- **Changing the coefficient law.** Both mask constants for a sigma-finite law invariant under
every scalar of norm one are at most those for any unimodular probability law, which need not be
symmetric. This holds at every moment, including infinity. -/
theorem maskConst_le_maskConst_of_symmetricLaw {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {g : Measure 𝕜} [SigmaFinite g] (hg : SymmetricLaw 𝕜 id g)
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : maskConst E M g s ≤ maskConst E M ν s := by
  rcases eq_or_ne (maskConst E M ν s) ∞ with hC | hC
  · exact hC ▸ le_top
  refine maskConst_le_of_forall fun k x a ha ↦ ?_
  have hm (y : Fin k × Fin k → E) : Measurable fun w : (Fin k → 𝕜) × (Fin k → 𝕜) ↦
      doubleNorm ν s ((fun ij : Fin k × Fin k ↦ w.1 ij.1 * w.2 ij.2) • y) :=
    (measurable_doubleNorm_smul y).comp (by fun_prop :
      Measurable fun (w : (Fin k → 𝕜) × (Fin k → 𝕜)) (ij : Fin k × Fin k) ↦ w.1 ij.1 * w.2 ij.2)
  rw [doubleNorm_eq_eLpNorm_doubleNorm_smul hg hν, doubleNorm_eq_eLpNorm_doubleNorm_smul hg hν]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s (hm _).aestronglyMeasurable
    (.of_forall fun w ↦ ?_)
  rw [smul_comm]
  -- The finite test holds for each rotated array because the constant for `ν` is finite.
  simpa only [eNorm_eq_self] using (ENNReal.div_le_iff_le_mul (.inr hC)
    (.inl (doubleNorm_ne_top_of_ae_norm_le_one (hν.mono fun _ hz ↦ hz.le) _))).1
    (div_le_maskConst _ ha)

/-- For a unimodular probability law and a nonzero moment, every mask constant of a nontrivial
space is at least one, by arrays with a single entry. The law need not be symmetric. -/
theorem one_le_maskConst [Nontrivial E] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) :
    1 ≤ maskConst E M ν s := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : Fin 1 × Fin 1 → E := fun _ ↦ v
  have ha : M.Allowed (1 : Fin 1 × Fin 1 → 𝕜) := by
    cases M <;> simp [Subsingleton.elim _ (0 : Fin 1)]
  -- The double random sum has constant norm `‖v‖`.
  have hx : doubleNorm ν s x = ‖v‖ₑ := by
    have h : ∀ᵐ z ∂(Measure.pi fun _ : Fin 1 ↦ ν).prod (Measure.pi fun _ : Fin 1 ↦ ν),
        ‖∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)‖ = ‖v‖ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_pi_of_ae fun _ ↦ hν),
        Measure.quasiMeasurePreserving_snd.ae (Measure.ae_pi_of_ae fun _ ↦ hν)] with z h₁ h₂
      simp [x, norm_smul, h₁ 0, h₂ 0]
    rw [doubleNorm_def, eLpNorm_congr_norm_ae
      (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable aestronglyMeasurable_const h,
      eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero _)]
    simp
  simpa [hx, ENNReal.div_self (eNorm_ne_zero.2 hv) eNorm_ne_top] using
    div_le_maskConst (ν := ν) (s := s) x ha

omit [IsProbabilityMeasure ν] in
/-- For a unit law, the entry coefficients are almost surely full multipliers, and so are their
entrywise inverses. -/
private theorem ae_allowed_full_smul (hν : IsUnitLaw ν) :
    ∀ᵐ θ ∂Measure.pi (fun _ : Fin k × Fin k ↦ ν),
      Mask.full.Allowed θ ∧ Mask.full.Allowed θ⁻¹ ∧ ∀ x : Fin k × Fin k → E, θ⁻¹ • θ • x = x := by
  filter_upwards [Measure.ae_pi_of_ae fun _ : Fin k × Fin k ↦ hν.ae_norm_eq_one] with θ hθ
  refine ⟨fun ij ↦ (hθ ij).le, fun ij ↦ by simp [hθ ij], fun x ↦ funext fun ij ↦ ?_⟩
  have h0 : θ ij ≠ 0 := norm_ne_zero_iff.1 ((hθ ij).trans_ne one_ne_zero)
  simp [smul_smul, h0]

/-- On square arrays, for a unit probability law, the random norm with independent entry
coefficients is at most the full mask constant times the double random norm. -/
private theorem lawNorm_le_maskConst_full_mul (hν : IsUnitLaw ν) (x : Fin k × Fin k → E) :
    lawNorm ν s x ≤ maskConst E .full ν s * doubleNorm ν s x := by
  have := hν.symmetricLaw.isNegInvariant
  rw [lawNorm_eq_eLpNorm_doubleNorm_smul hν.symmetricLaw hν.ae_norm_eq_one]
  have h := eLpNorm_le_of_ae_eNorm_bound (p := s) (C := maskConst E .full ν s * doubleNorm ν s x)
    (measurable_doubleNorm_smul x).aestronglyMeasurable <| by
    filter_upwards [ae_allowed_full_smul (E := E) hν] with θ hθ
    exact doubleNorm_smul_le_maskConst_mul hν.ae_norm_eq_one x hθ.1
  simpa using h

/-- On square arrays, for a unit probability law, the double random norm is at most the full mask
constant times the random norm with independent entry coefficients. -/
private theorem doubleNorm_le_maskConst_full_mul (hν : IsUnitLaw ν) (x : Fin k × Fin k → E) :
    doubleNorm ν s x ≤ maskConst E .full ν s * lawNorm ν s x := by
  have := hν.symmetricLaw.isNegInvariant
  rcases eq_or_ne s 0 with rfl | hs
  · rw [doubleNorm_exponent_zero]
    exact zero_le
  -- The double norm of `x` is the `Lˢ` norm of a constant function of the entry coefficients.
  have hconst : doubleNorm ν s x =
      eLpNorm (fun _ : Fin k × Fin k → 𝕜 ↦ doubleNorm ν s x) s (Measure.pi fun _ ↦ ν) := by
    simp [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero _)]
  rw [lawNorm_eq_eLpNorm_doubleNorm_smul hν.symmetricLaw hν.ae_norm_eq_one,
    ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hs), hconst]
  refine eLpNorm_mono_eNorm_ae aestronglyMeasurable_const ?_
  filter_upwards [ae_allowed_full_smul (E := E) hν] with θ hθ
  simpa [hθ.2.2] using doubleNorm_smul_le_maskConst_mul hν.ae_norm_eq_one (θ • x) hθ.2.1

/-- Padding a rectangular array with zero rows and columns to a square array preserves both
random norms for a probability coefficient law. -/
private theorem exists_square (x : Fin k × Fin l → E) :
    ∃ (n : ℕ) (y : Fin n × Fin n → E), lawNorm ν s y = lawNorm ν s x ∧
      doubleNorm ν s y = doubleNorm ν s x :=
  ⟨max k l, Function.extend (Prod.map (Fin.castLEEmb (le_max_left k l))
      (Fin.castLEEmb (le_max_right k l))) x 0,
    by rw [← Function.Embedding.coe_prodMap]; exact lawNorm_extend_zero _ x,
    doubleNorm_extend_zero _ _ x⟩

/-- For a unit probability law, the comparison constant `αₛ⁺` is at most the full mask constant
`αₛ`, at every moment, including infinity. -/
theorem alphaPlus_le_maskConst_full (hν : IsUnitLaw ν) :
    alphaPlus E ν s ≤ maskConst E .full ν s :=
  alphaPlus_le_of_forall fun _ _ x ↦ by
    obtain ⟨n, y, hl, hd⟩ := exists_square (ν := ν) (s := s) x
    rw [← hl, ← hd]
    exact lawNorm_le_maskConst_full_mul hν y

/-- For a unit probability law, the comparison constant `αₛ⁻` is at most the full mask constant
`αₛ`, at every moment, including infinity. -/
theorem alphaMinus_le_maskConst_full (hν : IsUnitLaw ν) :
    alphaMinus E ν s ≤ maskConst E .full ν s :=
  alphaMinus_le_of_forall fun _ _ x ↦ by
    obtain ⟨n, y, hl, hd⟩ := exists_square (ν := ν) (s := s) x
    rw [← hl, ← hd]
    exact doubleNorm_le_maskConst_full_mul hν y

/-- **The upper bound `αₛ ≤ αₛ⁺ αₛ⁻` for symmetric laws.** For `1 ≤ s ≤ ∞` and a probability law
invariant under every scalar of norm one, possibly with infinite `s`-th moment, the full mask
constant is at most the product of the two comparison constants. -/
theorem maskConst_full_le_alphaPlus_mul_alphaMinus (hν : SymmetricLaw 𝕜 id ν) (hs : 1 ≤ s) :
    maskConst E .full ν s ≤ alphaPlus E ν s * alphaMinus E ν s := by
  have := hν.isNegInvariant
  rw [maskConst_def]
  refine iSup_le fun k ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  rcases eq_or_ne (doubleNorm ν s (a • x)) 0 with hz | hz
  · simp [hz]
  rcases eq_or_ne (doubleNorm ν s x) ∞ with ht | ht
  · simp [ht]
  -- A nontrivial ratio forces a positive finite scalar moment.
  have hax : a • x ≠ 0 := fun h ↦ hz (by rw [h, doubleNorm_zero])
  have hx : x ≠ 0 := fun h ↦ hax (by rw [h, smul_zero])
  have hm : MemLp id s ν :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 <|
      lt_top_iff_ne_top.2 fun h ↦ ht (doubleNorm_eq_top h hx)
  have h₀ : eLpNorm id s ν ≠ 0 := by
    intro h
    apply hz
    rw [doubleNorm_eq_eLpNorm_lawNorm_left]
    simp_rw [lawNorm_eq_zero_of_eLpNorm_eq_zero (one_pos.trans_le hs).ne' h]
    simp
  -- The original and masked arrays witness positivity of the two comparison constants.
  have hA := (ENNReal.div_pos ((lawNorm_eq_zero_iff h₀).not.2 hx) ht).trans_le (div_le_alphaPlus x)
  have hB := (ENNReal.div_pos hz (hm.lawNorm_ne_top (a • x))).trans_le (div_le_alphaMinus _)
  refine ENNReal.le_mul_of_ne_top_imp_le (fun h ↦ (hA.ne' h).elim) (fun h ↦ (hB.ne' h).elim)
    fun hA' hB' ↦ ENNReal.div_le_of_le_mul ?_
  have hsmul : lawNorm ν s (a • x) ≤ lawNorm ν s x := by
    simpa using lawNorm_smul_le_of_forall_norm_le hν hs (M := 1) ha x
  rw [mul_comm (alphaPlus E ν s), mul_assoc]
  exact (doubleNorm_le_mul_of_alphaMinus_le le_rfl hB.ne' hB' _).trans
    (mul_le_mul_right (hsmul.trans (lawNorm_le_mul_of_alphaPlus_le le_rfl hA.ne' hA' x)) _)

end UnitLaw

section Transport

variable {𝕜 E F : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ν : Measure 𝕜} {M : Mask} {s : ℝ≥0∞}

/-- **Transport of mask constants.** For every coefficient law, a linear map from `E` into `F`
with a common positive lower scale `b` and upper scale `D * b` transports the mask constants with
loss at most the distortion `D`, at every moment, including infinity. -/
theorem maskConst_le_of_distortion (f : E →ₗ[𝕜] F) {b D : ℝ≥0}
    (hb : 0 < b) (hlo : ∀ v, b * ‖v‖ ≤ ‖f v‖) (hhi : ∀ v, ‖f v‖ ≤ (D * b : ℝ≥0) * ‖v‖) :
    maskConst E M ν s ≤ D * maskConst F M ν s := by
  have hK (v : E) : ‖v‖ ≤ (b⁻¹ : ℝ≥0) * ‖f v‖ := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ (NNReal.coe_pos.mpr hb)]
    exact hlo v
  calc maskConst E M ν s
      ≤ (b⁻¹ : ℝ≥0) * ((D * b : ℝ≥0) : ℝ≥0∞) * maskConst F M ν s := by
        refine f.maskConst_le_mul_of_doubleNorm_le ENNReal.coe_ne_top ?_ ?_
        · intro n x
          simpa only [ENNReal.ofReal_coe_nnreal] using f.doubleNorm_le_mul_comp hK x
        · intro n x
          simpa only [ENNReal.ofReal_coe_nnreal] using f.doubleNorm_comp_le hhi x
    _ = D * maskConst F M ν s := by
        rw [mul_right_comm, ENNReal.coe_inv_mul_mul_coe_mul hb.ne']

end Transport

section Bochner

variable {𝕜 E T : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace T]
  {μ : Measure T} {ν : Measure 𝕜} {M : Mask} {r s : ℝ≥0∞} {A : Set T}

/-- **Mask constants of Bochner spaces, upper bound.** For a σ-finite coefficient law and a finite
moment `1 ≤ s < ∞`, the mask constant of `Lˢ(μ; E)` at the matching moment `s` is at most that of
`E`. The measure `μ` is arbitrary and `E` need not be complete. -/
theorem maskConst_Lp_le [SigmaFinite ν] [Fact (1 ≤ s)] (hs : s ≠ ∞) :
    maskConst (Lp E s μ) M ν s ≤ maskConst E M ν s := by
  rw [maskConst_def (E := Lp E s μ)]
  refine iSup_le fun k ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  rcases eq_or_ne (maskConst E M ν s) ∞ with hC | hC
  · exact hC ▸ le_top
  rcases eq_or_ne (doubleNorm ν s x) ∞ with hx | hx
  · rw [hx, ENNReal.div_top]
    exact zero_le
  have hs₀ : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  have hm (ij : Fin k × Fin k) : StronglyMeasurable (x ij) := Lp.stronglyMeasurable (x ij)
  -- The pointwise double norms of `x` are almost everywhere finite.
  have hfin : ∀ᵐ t ∂μ, doubleNorm ν s (fun ij ↦ x ij t) ≠ ∞ := by
    rw [doubleNorm_Lp_eq_eLpNorm_doubleNorm hs,
      ← lt_top_iff_ne_top, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hs₀ hs
        (measurable_doubleNorm_apply hm).aestronglyMeasurable] at hx
    filter_upwards [ae_lt_top ((measurable_doubleNorm_apply hm).pow_const _) hx.ne] with t ht
    rw [ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hs₀ hs)] at ht
    exact ht.ne
  -- The representatives of the entries of `a • x` are those of `x` multiplied by `a`.
  have hcoe : ∀ᵐ t ∂μ, (fun ij ↦ (a • x) ij t) = a • fun ij ↦ x ij t := by
    filter_upwards [ae_all_iff.2 fun ij ↦ Lp.coeFn_smul (a ij) (x ij)] with t ht
    funext ij
    simp only [Pi.smul_apply', ht ij, Pi.smul_apply]
  refine ENNReal.div_le_of_le_mul ?_
  rw [doubleNorm_Lp_eq_eLpNorm_doubleNorm hs, doubleNorm_Lp_eq_eLpNorm_doubleNorm hs,
    eLpNorm_congr_ae (hcoe.mono fun t ht ↦ congrArg (doubleNorm ν s) ht)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s ?_ ?_
  · have hm' (ij : Fin k × Fin k) : StronglyMeasurable fun t ↦ a ij • x ij t :=
      (hm ij).const_smul (a ij)
    simp only [Pi.smul_def']
    exact (measurable_doubleNorm_apply hm').aestronglyMeasurable
  · filter_upwards [hfin] with t ht
    simpa only [eNorm_eq_self] using (ENNReal.div_le_iff_le_mul (.inr hC) (.inl ht)).1
      (div_le_maskConst (fun ij ↦ x ij t) ha)

/-- **Bochner spaces contain the fibre.** If `μ` has a measurable set of finite positive measure,
then for every coefficient law the mask constant of `E` is at most that of `Lʳ(μ; E)`, for every
`1 ≤ r ≤ ∞` and every moment `s`. -/
theorem maskConst_le_maskConst_Lp [Fact (1 ≤ r)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0)
    (hA₁ : μ A ≠ ∞) : maskConst E M ν s ≤ maskConst (Lp E r μ) M ν s := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hb : 0 < μ.real A ^ (1 / r.toReal) := Real.rpow_pos_of_pos (ENNReal.toReal_pos hA₀ hA₁) _
  simpa using maskConst_le_of_distortion (M := M) (s := s) (ν := ν) (indicatorConstLpₗ 𝕜 r hA hA₁)
    (D := 1) (Real.toNNReal_pos.mpr hb)
    (fun v ↦ by rw [norm_indicatorConstLpₗ hr₀ hA₀, Real.coe_toNNReal _ hb.le])
    (fun v ↦ by rw [one_mul, norm_indicatorConstLpₗ hr₀ hA₀, Real.coe_toNNReal _ hb.le])

/-- **Mask constants of Bochner spaces.** If `μ` has a measurable set of finite positive measure,
then for a σ-finite coefficient law and `1 ≤ s < ∞`, the mask constant of `Lˢ(μ; E)` at the
matching moment `s` equals that of `E`. In particular the contraction constant `αₛ` and the
triangular truncation constant `Δₛ` of `Lˢ(μ; E)` are those of `E`. -/
theorem maskConst_Lp_eq [SigmaFinite ν] [Fact (1 ≤ s)] (hs : s ≠ ∞)
    (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) :
    maskConst (Lp E s μ) M ν s = maskConst E M ν s :=
  le_antisymm (maskConst_Lp_le hs) (maskConst_le_maskConst_Lp hA hA₀ hA₁)

end Bochner

section MomentBound

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] {ν : Measure 𝕜} [IsProbabilityMeasure ν] {M : Mask} {p q : ℝ≥0∞} {K L : ℝ≥0}

/-- **Change of moments for mask constants.** For a unimodular probability law, single-sum moment
multipliers in both directions transport the full or triangular mask constant with the square of
their product. The moments need not be ordered. -/
theorem maskConst_le_sq_mul_of_momentBounds (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hpq : MomentBound ν E q p K) (hqp : MomentBound ν E p q L) :
    maskConst E M ν q ≤ ((K : ℝ≥0∞) * L) ^ 2 * maskConst E M ν p := by
  simpa only [mul_pow] using LinearMap.id.maskConst_le_mul_of_doubleNorm_le (by finiteness)
    (fun _ x ↦ hpq.doubleNorm_le_of_ae_norm_eq_one hν x)
    (fun _ x ↦ hqp.doubleNorm_le_of_ae_norm_eq_one hν x)

/-- For any probability law, single-sum moment multipliers at least one in both directions
transport either mask constant with the square of their product. -/
theorem maskConst_le_sq_mul_of_momentBounds_of_one_le
    (hpq : MomentBound ν E q p K) (hqp : MomentBound ν E p q L) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    maskConst E M ν q ≤ ((K : ℝ≥0∞) * L) ^ 2 * maskConst E M ν p := by
  simpa only [mul_pow] using LinearMap.id.maskConst_le_mul_of_doubleNorm_le (by finiteness)
    (fun _ x ↦ hpq.doubleNorm_le_of_one_le hK x)
    (fun _ x ↦ hqp.doubleNorm_le_of_one_le hL x)

/-- For a probability law with single-sum moment multipliers in both directions, the full or
triangular mask constant is finite at one moment exactly when it is at the other. The law need not
be unimodular. -/
theorem maskConst_lt_top_iff_of_momentBounds
    (hpq : MomentBound ν E q p K) (hqp : MomentBound ν E p q L) :
    maskConst E M ν p < ∞ ↔ maskConst E M ν q < ∞ := by
  have hq := hpq.mono (le_max_left K 1)
  have hp := hqp.mono (le_max_left L 1)
  constructor <;> intro h
  · exact (maskConst_le_sq_mul_of_momentBounds_of_one_le hq hp
      (le_max_right K 1) (le_max_right L 1)).trans_lt (ENNReal.mul_lt_top (by finiteness) h)
  · exact (maskConst_le_sq_mul_of_momentBounds_of_one_le hp hq
      (le_max_right L 1) (le_max_right K 1)).trans_lt (ENNReal.mul_lt_top (by finiteness) h)

end MomentBound

section RealLaw

variable {𝕜 E : Type*} [RCLike 𝕜]

/-- On a real or complex normed space, a σ-finite real coefficient law and its image in the scalar
field have the same triangular truncation constants, at every moment. -/
@[simp]
theorem _root_.MeasureTheory.Measure.maskConst_lower_map_ofReal [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (μ : Measure ℝ) [SigmaFinite μ]
    (s : ℝ≥0∞) :
    maskConst E .lower (μ.map (RCLike.ofReal : ℝ → 𝕜)) s = maskConst E .lower μ s := by
  simp only [maskConst_lower_eq, doubleNorm_map_ofReal]

/-- A norm-preserving additive map from a normed space `E` over `𝕜 = ℝ` or `ℂ` into a real normed
space `F` bounds the triangular truncation constant of `E` for a σ-finite real coefficient law,
viewed as a law of scalars in `𝕜`, by that of `F` for the real law, at every moment. -/
theorem _root_.AddMonoidHom.maskConst_lower_map_ofReal_le_of_isometry {F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →+ F)
    (hf : ∀ v, ‖f v‖ = ‖v‖) (μ : Measure ℝ) [SigmaFinite μ] (s : ℝ≥0∞) :
    maskConst E .lower (μ.map (RCLike.ofReal : ℝ → 𝕜)) s ≤ maskConst F .lower μ s := by
  let _ := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [μ.maskConst_lower_map_ofReal]
  simpa using maskConst_le_of_distortion (M := .lower) (ν := μ) (s := s)
    (f.toRealLinearMap (AddMonoidHomClass.isometry_of_norm f hf).continuous).toLinearMap
    (b := 1) (D := 1) one_pos (fun v ↦ by simp [hf]) (fun v ↦ by simp [hf])

end RealLaw

section Rademacher

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Mask} {p q : ℝ}

/-- Changing a positive finite moment of either real-sign mask constant costs at most
`(kahaneConst p q * kahaneConst q p)²`. This also covers moments below one. -/
theorem maskConst_rademacherMeasure_le_kahaneConst_sq_mul (hp : 0 < p) (hq : 0 < q) :
    maskConst E M Probability.rademacherMeasure (.ofReal q) ≤
      ((kahaneConst p q : ℝ≥0∞) * kahaneConst q p) ^ 2 *
        maskConst E M Probability.rademacherMeasure (.ofReal p) :=
  maskConst_le_sq_mul_of_momentBounds isUnitLaw_rademacherMeasure.ae_norm_eq_one
    (momentBound_rademacherMeasure hp hq) (momentBound_rademacherMeasure hq hp)

/-- Finiteness of the full or triangular real-sign mask constant is independent of the
positive finite random moment. -/
theorem maskConst_rademacherMeasure_lt_top_iff (hp : 0 < p) (hq : 0 < q) :
    maskConst E M Probability.rademacherMeasure (.ofReal p) < ∞ ↔
      maskConst E M Probability.rademacherMeasure (.ofReal q) < ∞ :=
  maskConst_lt_top_iff_of_momentBounds
    (momentBound_rademacherMeasure hp hq) (momentBound_rademacherMeasure hq hp)

/-- For real signs, viewed as scalars in `𝕜 = ℝ` or `ℂ`, finiteness of the triangular truncation
constant is independent of the positive finite random moment. -/
theorem maskConst_lower_map_ofReal_rademacherMeasure_lt_top_iff {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (hp : 0 < p) (hq : 0 < q) :
    maskConst E .lower (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) (.ofReal p) < ∞ ↔
      maskConst E .lower (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) (.ofReal q) < ∞ := by
  let _ := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ := IsScalarTower.restrictScalars ℝ 𝕜 E
  simpa only [Measure.maskConst_lower_map_ofReal] using
    maskConst_rademacherMeasure_lt_top_iff (E := E) (M := .lower) hp hq

end Rademacher

section Complex

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {ν : Measure ℂ} [IsProbabilityMeasure ν] {M : Mask} {p q : ℝ}

/-- For a complex unit or standard circular Gaussian law, changing positive finite moments of
either mask constant costs at most the squared product of the two complex Kahane multipliers
through any intermediate moment `b ≥ 1`. -/
theorem maskConst_le_kahaneConst_sq_mul_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hp : 0 < p) (hq : 0 < q) {b : ℝ} (hb : 1 ≤ b) :
    maskConst E M ν (.ofReal q) ≤
      (((4 * kahaneConst b q * kahaneConst p b : ℝ≥0) : ℝ≥0∞) *
        (4 * kahaneConst b p * kahaneConst q b : ℝ≥0)) ^ 2 * maskConst E M ν (.ofReal p) := by
  have hK {r s : ℝ} (hr : 0 < r) : 1 ≤ 4 * kahaneConst b s * kahaneConst r b :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_kahaneConst (zero_le_one.trans hb)))
      (one_le_kahaneConst hr.le)
  exact maskConst_le_sq_mul_of_momentBounds_of_one_le
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hp hb)
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hq hb) (hK hp) (hK hq)

/-- For a complex unit or standard circular Gaussian law, finiteness of the full or triangular
mask constant is independent of the positive finite random moment. -/
theorem maskConst_lt_top_iff_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hp : 0 < p) (hq : 0 < q) :
    maskConst E M ν (.ofReal p) < ∞ ↔ maskConst E M ν (.ofReal q) < ∞ :=
  maskConst_lt_top_iff_of_momentBounds
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hp le_rfl)
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hq le_rfl)

end Complex

end TauCeti.TypeCotype
