/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Basic.Real.ConjExponents
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Biorthogonal tests and linear independence in `Lᵖ`

`TauCeti.BiorthogonalAt` records scalar coordinates in `Lᵖ` together with tests at the
conjugate exponent, and the moment identities `∫ aᵢ conj(bⱼ) = δᵢⱼ` needed for coefficient
duality. The identities transfer to the `Lᵖ` classes of the coordinates and tests
(`TauCeti.BiorthogonalAt.integral_toLp_mul_conj`), the form used by finite biorthogonal
projections.
The classes of the coordinates are `TauCeti.BiorthogonalAt.coord`; they agree with the coordinates
almost everywhere (`TauCeti.BiorthogonalAt.coeFn_coord`). Tests common to two exponents are also
tests at the exponents between them (`TauCeti.BiorthogonalAt.of_inv_eq`). For `x` in a Banach
space, the test `bᵢ` recovers the coefficient of `aⱼ ⊗ x`
(`TauCeti.BiorthogonalAt.integral_conj_smul_toSpanSingleton_compLp`).
After conjugation, the coordinates and the tests may exchange their roles at the conjugate exponent
(`TauCeti.BiorthogonalAt.conj_symm`), and their classes are the conjugates of the original classes
(`TauCeti.BiorthogonalAt.coeFn_coord_conj_symm`, `TauCeti.BiorthogonalAt.coeFn_toLp_conj_symm`).
For one test `g` and finitely many functions `φᵢ` with `g φᵢ` integrable and `∫ g φᵢ = δᵢⱼ`, the
integral of `g ∑ᵢ cᵢ φᵢ` is `cⱼ` (`TauCeti.integral_mul_sum_mul_of_biorthogonal`).

On a σ-finite measure space, a finite family of `Lᵖ` classes admits essentially bounded
biorthogonal tests exactly when it is linearly independent. Coordinates with biorthogonal tests,
for any measure and any index set, are linearly independent in `Lᵖ`
(`TauCeti.BiorthogonalAt.linearIndependent`). Conversely, on a σ-finite measure space, finitely
many linearly independent `Lᵖ` classes admit essentially bounded tests
(`TauCeti.linearIndependent_iff_exists_bounded_biorthogonalAt`). Pairing with a coordinate is
a linear functional on the functions lying in every `Lq`, and these functionals are linearly
independent: a vanishing combination of them gives a linear combination of the coordinates whose
integral over every set of finite measure vanishes, so the combination is zero. Hence the
pairings take every prescribed value (`LinearIndependent.pi_surjective`). No probabilistic
independence, centering, or common distribution of the coordinates is assumed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33. The characterization of
  linear independence extends the biorthogonal tests constructed in that proof.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

/-- Scalar coordinates and their biorthogonal tests at conjugate exponents on one measure
space. The pairing is linear in the coordinate and conjugate-linear in the test. -/
structure BiorthogonalAt (a b : ι → Ω → 𝕜) (p : ℝ≥0∞) (μ : Measure Ω) : Prop where
  /-- Integrability of the coordinates. -/
  memLp_left : ∀ i, MemLp (a i) p μ
  /-- Integrability of the tests at the conjugate exponent. -/
  memLp_right : ∀ j, MemLp (b j) p.conjExponent μ
  /-- Each test pairs to one with its coordinate. -/
  integral_mul_conj_self : ∀ i, (∫ ω, a i ω * conj (b i ω) ∂μ) = 1
  /-- Each test annihilates the other coordinates. -/
  integral_mul_conj_of_ne : ∀ ⦃i j⦄, i ≠ j → (∫ ω, a i ω * conj (b j ω) ∂μ) = 0

/-- The pairing of coordinate `i` with test `j` is the Kronecker delta. -/
theorem BiorthogonalAt.integral_mul_conj {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) [DecidableEq ι] (i j : ι) :
    (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst j
    exact h.integral_mul_conj_self i
  · exact h.integral_mul_conj_of_ne hij

/-- The Kronecker-delta pairing also holds for the `Lᵖ` classes of the coordinates and tests,
the form of the biorthogonality hypothesis of `TauCeti.finiteCoordinateOperator`. -/
theorem BiorthogonalAt.integral_toLp_mul_conj {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) [DecidableEq ι] (i j : ι) :
    (∫ ω, (h.memLp_left i).toLp (a i) ω * conj ((h.memLp_right j).toLp (b j) ω) ∂μ) =
      if i = j then 1 else 0 := by
  rw [← h.integral_mul_conj i j]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp_left i).coeFn_toLp, (h.memLp_right j).coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]

/-- If each coordinate `a i` of a family with biorthogonal tests is almost everywhere a function
`F (A i)` determined by a parameter `A i`, then these parameters are distinct. -/
theorem BiorthogonalAt.injective_of_ae_eq {β : Type*} {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    {A : ι → β} {F : β → Ω → 𝕜} (h : BiorthogonalAt a b p μ) (ha : ∀ i, a i =ᵐ[μ] F (A i)) :
    Function.Injective A := by
  intro i j hij
  by_contra hne
  have hae : a i =ᵐ[μ] a j := (ha i).trans (hij ▸ (ha j).symm)
  have h1 := h.integral_mul_conj_self j
  rw [← integral_congr_ae (hae.mono fun ω hω ↦ congrArg (· * conj (b j ω)) hω),
    h.integral_mul_conj_of_ne hne] at h1
  exact zero_ne_one h1

/-- **Exchanging coordinates and tests.** If the coordinates `a i ∈ Lᵖ(μ)` have tests `b i`, then at
the conjugate exponent the conjugated tests `conj (b i)`, as coordinates, have the conjugated
coordinates `conj (a i)` as tests. -/
theorem BiorthogonalAt.conj_symm {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) (q : ℝ≥0∞) [q.HolderConjugate p] :
    BiorthogonalAt (fun i ω ↦ conj (b i ω)) (fun i ω ↦ conj (a i ω)) q μ where
  memLp_left i := by
    have : p.HolderConjugate q := (inferInstance : q.HolderConjugate p).symm
    rw [← ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
    exact (h.memLp_right i).star
  memLp_right i := by
    rw [ENNReal.HolderConjugate.conjExponent_eq (p := q) (q := p)]
    exact (h.memLp_left i).star
  integral_mul_conj_self i := by
    simpa only [RCLike.conj_conj, mul_comm] using h.integral_mul_conj_self i
  integral_mul_conj_of_ne i j hij := by
    simpa only [RCLike.conj_conj, mul_comm] using h.integral_mul_conj_of_ne hij.symm

/-- The coordinates and tests at distinct indices `e k` form a biorthogonal system. -/
theorem BiorthogonalAt.comp_injective {κ : Type*} {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) {e : κ → ι} (he : Function.Injective e) :
    BiorthogonalAt (fun k ↦ a (e k)) (fun k ↦ b (e k)) p μ where
  memLp_left k := h.memLp_left (e k)
  memLp_right k := h.memLp_right (e k)
  integral_mul_conj_self k := h.integral_mul_conj_self (e k)
  integral_mul_conj_of_ne _ _ hkl := h.integral_mul_conj_of_ne (he.ne hkl)

/-- Real coordinates with biorthogonal real tests, regarded as scalars in `𝕜 = ℝ` or `ℂ`, have the
same tests. -/
protected theorem BiorthogonalAt.ofReal (𝕜 : Type*) [RCLike 𝕜]
    {μ : Measure Ω} {p : ℝ≥0∞} {a b : ι → Ω → ℝ} (h : BiorthogonalAt a b p μ) :
    BiorthogonalAt (fun i ω ↦ (a i ω : 𝕜)) (fun i ω ↦ (b i ω : 𝕜)) p μ := by
  have hint (i j : ι) : ∫ ω, (a i ω : 𝕜) * conj (b j ω : 𝕜) ∂μ =
      ((∫ ω, a i ω * conj (b j ω) ∂μ : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    simp only [RCLike.conj_ofReal, conj_trivial, RCLike.ofReal_mul]
  exact ⟨fun i ↦ (h.memLp_left i).ofReal, fun j ↦ (h.memLp_right j).ofReal,
    fun i ↦ by rw [hint, h.integral_mul_conj_self i, RCLike.ofReal_one],
    fun i j hij ↦ by rw [hint, h.integral_mul_conj_of_ne hij, RCLike.ofReal_zero]⟩

/-- The `Lᵖ` classes of a family of coordinates with biorthogonal tests. -/
def BiorthogonalAt.coord {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) (i : ι) : Lp 𝕜 p μ :=
  (h.memLp_left i).toLp (a i)

/-- The family `h.coord` consists of the classes `(h.memLp_left i).toLp (a i)`. Rewriting with this
equality carries `TauCeti.BiorthogonalAt.integral_toLp_mul_conj` and
`TauCeti.BiorthogonalAt.linearIndependent` over to `h.coord`. -/
theorem BiorthogonalAt.coord_def {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) : h.coord = fun i ↦ (h.memLp_left i).toLp (a i) := (rfl)

/-- The class of a coordinate agrees with the coordinate almost everywhere. -/
theorem BiorthogonalAt.coeFn_coord {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) (i : ι) : h.coord i =ᵐ[μ] a i :=
  (h.memLp_left i).coeFn_toLp

/-- After exchanging coordinates and tests, the class of a coordinate is the conjugate of the class
of the test. -/
theorem BiorthogonalAt.coeFn_coord_conj_symm {a b : ι → Ω → 𝕜} {p q : ℝ≥0∞} {μ : Measure Ω}
    [q.HolderConjugate p] (h : BiorthogonalAt a b p μ) (i : ι) :
    (h.conj_symm q).coord i =ᵐ[μ] fun ω ↦ conj ((h.memLp_right i).toLp (b i) ω) :=
  ((h.conj_symm q).coeFn_coord i).trans
    ((h.memLp_right i).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

/-- After exchanging coordinates and tests, the class of a test is the conjugate of the class of the
coordinate. -/
theorem BiorthogonalAt.coeFn_toLp_conj_symm {a b : ι → Ω → 𝕜} {p q : ℝ≥0∞} {μ : Measure Ω}
    [q.HolderConjugate p] (h : BiorthogonalAt a b p μ) (i : ι) :
    ((h.conj_symm q).memLp_right i).toLp (fun ω ↦ conj (a i ω)) =ᵐ[μ]
      fun ω ↦ conj (h.coord i ω) :=
  ((h.conj_symm q).memLp_right i).coeFn_toLp.trans
    ((h.coeFn_coord i).mono fun ω hω ↦ by simp only [hω])

/-- The classes of one family of coordinates at two exponents agree almost everywhere. -/
theorem BiorthogonalAt.coord_ae_eq_coord {a b b' : ι → Ω → 𝕜} {p q : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) (h' : BiorthogonalAt a b' q μ) (i : ι) :
    h.coord i =ᵐ[μ] h'.coord i :=
  (h.coeFn_coord i).trans (h'.coeFn_coord i).symm

/-- Coordinates with common biorthogonal tests at two exponents `p₀, p₁ ≥ 1` have the same tests at
the interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁`, `0 ≤ θ ≤ 1`. -/
theorem BiorthogonalAt.of_inv_eq {a b : ι → Ω → 𝕜} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} {μ : Measure Ω}
    (h₀ : BiorthogonalAt a b p₀ μ) (h₁ : BiorthogonalAt a b p₁ μ) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    BiorthogonalAt a b p μ where
  memLp_left i := (h₀.memLp_left i).of_inv_eq (h₁.memLp_left i) hθ hp
  memLp_right i := (h₀.memLp_right i).of_inv_eq (h₁.memLp_right i) hθ
    (inv_conjExponent_eq_of_inv_eq hp₀ hp₁ hθ hp)
  integral_mul_conj_self := h₀.integral_mul_conj_self
  integral_mul_conj_of_ne := h₀.integral_mul_conj_of_ne

/-- **Coefficient recovery.** If, for every `i` of finitely many, `g * φ i` is integrable with
integral `1` for `i = j` and `0` otherwise, then `g * ∑ i, c i * φ i` has integral `c j`. -/
theorem integral_mul_sum_mul_of_biorthogonal {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {φ : ι → Ω → A} {g : Ω → A} (c : ι → A) {j : ι}
    (hg : ∀ i, Integrable (fun ω ↦ g ω * φ i ω) μ)
    (hgd : ∀ i, ∫ ω, g ω * φ i ω ∂μ = if i = j then 1 else 0) :
    ∫ ω, g ω * ∑ i, c i * φ i ω ∂μ = c j := by
  simp only [Finset.mul_sum, mul_left_comm (g _)]
  rw [integral_finsetSum _ fun i _ ↦ (hg i).const_mul (c i)]
  simp [integral_const_mul_of_integrable (hg _), hgd]

section VectorValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} {p : ℝ≥0∞}

/-- The product of a function in `Lᵖ` with a conjugated test is integrable. -/
theorem BiorthogonalAt.integrable_conj_smul [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}
    (h : BiorthogonalAt a b p μ) (i : ι) {f : Ω → E} (hf : MemLp f p μ) :
    Integrable (fun ω ↦ conj (b i ω) • f ω) μ :=
  (h.memLp_right i).star.integrable_smul hf

/-- For coordinates with biorthogonal tests, a vanishing coefficient sum has only zero
coefficients. The vector space need not be complete. -/
theorem BiorthogonalAt.eq_zero_of_eLpNorm_sum_smul_eq_zero [Fintype ι] [Fact (1 ≤ p)]
    {a b : ι → Ω → 𝕜} (h : BiorthogonalAt a b p μ) {x : ι → E}
    (h0 : eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ = 0) : x = 0 := by
  classical
  rw [eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne'] at h0
  funext j
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun φ ↦ ?_
  rw [← integral_mul_sum_mul_of_biorthogonal (φ := a) (g := fun ω ↦ conj (b j ω))
    (fun i ↦ φ (x i)) (j := j) (fun i ↦ h.integrable_conj_smul j (h.memLp_left i))
    (fun i ↦ by simpa only [mul_comm] using h.integral_mul_conj i j)]
  apply integral_eq_zero_of_ae
  filter_upwards [h0] with ω hω
  have he := congrArg φ hω
  simp only [Pi.zero_apply, map_sum, map_smul, smul_eq_mul, map_zero] at he
  simp only [mul_comm (φ _), he, mul_zero, Pi.zero_apply]

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The coefficient of `a j ⊗ x` at `i` is `x` for `i = j` and zero otherwise. -/
@[simp]
theorem BiorthogonalAt.integral_conj_smul_toSpanSingleton_compLp [DecidableEq ι]
    {a b : ι → Ω → 𝕜} (h : BiorthogonalAt a b p μ) (i j : ι) (x : E) :
    ∫ ω, conj (b i ω) • ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (h.coord j)) ω ∂μ =
      if j = i then x else 0 := by
  rw [Lp.integral_smul_toSpanSingleton_compLp, integral_congr_ae
    ((h.coeFn_coord j).mono fun ω hω ↦ congrArg (· * conj (b i ω)) hω),
    h.integral_mul_conj]
  split_ifs <;> simp

end VectorValued

variable {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinates admitting biorthogonal tests are linearly independent in `Lᵖ`: pairing with the
`j`-th test recovers the `j`-th coefficient of every finite linear combination. The index set
may be infinite, and the measure is arbitrary. -/
theorem BiorthogonalAt.linearIndependent {a b : ι → Ω → 𝕜} (h : BiorthogonalAt a b p μ) :
    LinearIndependent 𝕜 fun i ↦ (h.memLp_left i).toLp (a i) := by
  classical
  let P := (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ p p.conjExponent
  let Φ : Lp 𝕜 p μ →ₗ[𝕜] ι → 𝕜 :=
    LinearMap.pi fun j ↦ (P.flip ((h.memLp_right j).star.toLp _)).toLinearMap
  refine LinearIndependent.of_comp Φ ?_
  convert Pi.linearIndependent_single_one ι 𝕜 with i
  ext j
  rw [Pi.single_apply, eq_comm (a := j), ← h.integral_mul_conj i j]
  simp [Φ, P, ContinuousLinearMap.lpPairing_mul_toLp_toLp_eq_integral, RCLike.star_def]

/-- A linear combination of linearly independent `Lᵖ` coordinates whose products with the
indicator of every set of finite measure integrate to zero has zero coefficients. -/
private theorem eq_zero_of_forall_sum_mul_integral_mul_indicator_eq_zero [Fintype ι]
    [SigmaFinite μ] {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ)
    (hli : LinearIndependent 𝕜 fun i ↦ (ha i).toLp (a i)) {c : ι → 𝕜}
    (hc : ∀ s, MeasurableSet s → μ s < ∞ →
      ∑ i, c i * ∫ ω, a i ω * s.indicator (fun _ ↦ (1 : 𝕜)) ω ∂μ = 0) :
    c = 0 := by
  refine funext <| Fintype.linearIndependent_iff.1 hli c ?_
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ Fact.out hs.ne) fun s hs hμs ↦ ?_
  -- Integration over `s` is a continuous linear functional on `Lᵖ`.
  rw [← Set.setIntegralLp_apply (𝕜 := 𝕜) s hμs, map_sum, ← hc s hs hμs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, Set.setIntegralLp_apply, ← integral_indicator hs]
  refine congrArg _ (integral_congr_ae ((ha i).coeFn_toLp.mono fun ω hω ↦ ?_))
  by_cases hωs : ω ∈ s <;> simp [hω, hωs]

/-- On a σ-finite measure space, a finite family of linearly independent `Lᵖ` classes admits
essentially bounded biorthogonal tests at the conjugate exponent. -/
theorem exists_bounded_biorthogonalAt_of_linearIndependent [Finite ι] [SigmaFinite μ]
    {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ)
    (hli : LinearIndependent 𝕜 fun i ↦ (ha i).toLp (a i)) :
    ∃ b : ι → Ω → 𝕜, (∀ j, MemLp (b j) ∞ μ) ∧ BiorthogonalAt a b p μ := by
  classical
  cases nonempty_fintype ι
  -- The tests: scalar functions lying in every `Lq`.
  let V : Submodule 𝕜 (Ω → 𝕜) :=
    { carrier := {h | ∀ q, MemLp h q μ}
      add_mem' := fun hf hg q ↦ (hf q).add (hg q)
      zero_mem' := fun _ ↦ MemLp.zero
      smul_mem' := fun c _ hh q ↦ (hh q).const_smul c }
  have hint : ∀ i (h : V), Integrable (fun ω ↦ a i ω * (h : Ω → 𝕜) ω) μ :=
    fun i h ↦ (ha i).integrable_mul (h.property p.conjExponent)
  -- The pairings of the tests with the coordinates.
  let l : ι → Module.Dual 𝕜 V := fun i ↦
    { toFun := fun h ↦ ∫ ω, a i ω * (h : Ω → 𝕜) ω ∂μ
      map_add' := fun h g ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, integral_add (hint i h) (hint i g)]
      map_smul' := fun c h ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm (a i _), integral_const_mul] }
  -- Testing on indicators of sets of finite measure shows that the pairings are independent.
  have hl : LinearIndependent 𝕜 l := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun
      (eq_zero_of_forall_sum_mul_integral_mul_indicator_eq_zero ha hli fun s hs hμs ↦ ?_)
    simpa [l] using LinearMap.congr_fun hc
      ⟨_, fun q ↦ memLp_indicator_const q hs.nullMeasurableSet (1 : 𝕜) (.inr hμs.ne)⟩
  choose h hh using fun j ↦ hl.pi_surjective (Pi.single j 1)
  refine ⟨fun j ↦ star (h j : Ω → 𝕜), fun j ↦ ((h j).property ∞).star,
    ⟨ha, fun j ↦ ((h j).property _).star, fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · simpa [l] using congrFun (hh i) i
  · simpa [l, Pi.single_apply, hij] using congrFun (hh j) i

/-- On a σ-finite measure space, a finite family of `Lᵖ` classes is linearly independent exactly
when it admits essentially bounded biorthogonal tests at the conjugate exponent. -/
theorem linearIndependent_iff_exists_bounded_biorthogonalAt [Finite ι] [SigmaFinite μ]
    {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ) :
    LinearIndependent 𝕜 (fun i ↦ (ha i).toLp (a i)) ↔
      ∃ b : ι → Ω → 𝕜, (∀ j, MemLp (b j) ∞ μ) ∧ BiorthogonalAt a b p μ :=
  ⟨exists_bounded_biorthogonalAt_of_linearIndependent ha, fun ⟨_, _, h⟩ ↦ h.linearIndependent⟩

end TauCeti
