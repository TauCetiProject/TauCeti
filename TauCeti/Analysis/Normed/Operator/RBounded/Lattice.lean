/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Lattice.RandomSum
public import TauCeti.Analysis.Normed.Operator.RBounded.SquareFunction

/-!
# Square bounds between Banach lattices

For a set of operators, `TauCeti.RBounded.latticeSquareBound` is the supremum of the ratios
`‖(∑ i, |Tᵢ xᵢ| ^ 2) ^ (1 / 2)‖ / ‖(∑ i, |xᵢ| ^ 2) ^ (1 / 2)‖`
over all finite families of operators `Tᵢ` in the set, repetitions allowed, and of vectors `xᵢ`. The
absolute values are taken with respect to two given maps into real seminormed ordered spaces: the
absolute value itself for real Banach lattices, and the modulus of a
`TauCeti.LatticeComplexification` for complex ones. If a vanishing input square function forces a
vanishing output square function, this supremum is the least constant `C` with
`‖(∑ i, |Tᵢ xᵢ| ^ 2) ^ (1 / 2)‖ ≤ C ‖(∑ i, |xᵢ| ^ 2) ^ (1 / 2)‖`
in all these finite tests (`TauCeti.RBounded.latticeSquareBound_le_iff`). The condition holds for
real and for complex Banach lattices (`TauCeti.RBounded.latticeSquareBound_abs_le_iff`,
`TauCeti.RBounded.latticeSquareBound_modulus_le_iff`).

The square bound is compared with the bound `TauCeti.RBounded.familyBound` of random sums with
independent coefficients: real signs over `ℝ` and uniform phases over `ℂ`. Let `C(q, X)` denote the
cotype `q` constant of `X`, for `1 ≤ q < ∞` and any probability law on the closed unit ball of the
scalars, and let `K = 5 √q * bestSignConstant 2 1`.

* The square bound is at most `K C(q, X)` times the random bound with input moment at most `2q` and
  output moment at least one, where `X` is the input lattice.
* The random bound with output moment at most `2q` and input moment at least one is at most
  `K C(q, Y)` times the square bound, where `Y` is the output lattice.

Each estimate needs finite cotype of one lattice only. If both lattices have finite cotype, then
square boundedness is equivalent to boundedness of the family for signs or phases and for standard
Gaussian coefficients, for all finite nonzero moments. For operators between inner product spaces,
with the norm in place of the absolute value, the square bound equals the random bound with output
and input moment two, for every centred coefficient law of finite nonzero second moment. This
includes operators on the real line.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 8.1.3–8.1.4, pp. 166–168.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure TauCeti.TypeCotype
open scoped ENNReal NNReal

namespace TauCeti.RBounded

section Definition

variable {𝕜 X Y E F : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup E] [Module ℝ E] [PartialOrder E]
  [SeminormedAddCommGroup F] [Module ℝ F] [PartialOrder F]
  {mX : X → E} {mY : Y → F} {S S' : Set (X →L[𝕜] Y)}

/-- The supremum of the ratios of the norms of the output and input lattice square functions over
all finite tests of a family of operators, for absolute values `mX : X → E` on the input space and
`mY : Y → F` on the output space. Take `abs` for real Banach lattices and
`TauCeti.LatticeComplexification.modulus` for complex ones. Tuples may be empty and may repeat
operators. If a vanishing input square function forces a vanishing output square function, then this
is the least constant in the simultaneous square function estimates
(`latticeSquareBound_le_iff`). -/
def latticeSquareBound (mX : X → E) (mY : Y → F) (S : Set (X →L[𝕜] Y)) : ℝ≥0∞ :=
  squareBound (fun {_} x ↦ latticePowerENorm 2 fun i ↦ mX (x i))
    (fun {_} y ↦ latticePowerENorm 2 fun i ↦ mY (y i)) S

/-- The supremum formula for the lattice square bound. -/
theorem latticeSquareBound_def : latticeSquareBound mX mY S =
    ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S) (x : Fin k → X),
      latticePowerENorm 2 (fun i ↦ mY (T i (x i))) / latticePowerENorm 2 fun i ↦ mX (x i) := by
  rw [latticeSquareBound, squareBound_def]

/-- Every finite test ratio is at most the lattice square bound. -/
theorem div_le_latticeSquareBound {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S)
    (x : Fin k → X) :
    latticePowerENorm 2 (fun i ↦ mY (T i (x i))) / latticePowerENorm 2 (fun i ↦ mX (x i)) ≤
      latticeSquareBound mX mY S :=
  div_le_squareBound (QX := fun {_} x ↦ latticePowerENorm 2 fun i ↦ mX (x i))
    (QY := fun {_} y ↦ latticePowerENorm 2 fun i ↦ mY (y i)) hT x

/-- A constant passing every finite test bounds the lattice square bound. -/
theorem latticeSquareBound_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
      latticePowerENorm 2 (fun i ↦ mY (T i (x i))) ≤ C * latticePowerENorm 2 fun i ↦ mX (x i)) :
    latticeSquareBound mX mY S ≤ C :=
  squareBound_le_of_forall h

/-- The lattice square bound passes every finite test in which a vanishing input square function
forces a vanishing output square function. The bound may be infinite. -/
theorem latticePowerENorm_le_latticeSquareBound_mul {k : ℕ} {T : Fin k → X →L[𝕜] Y}
    (hT : ∀ i, T i ∈ S) (x : Fin k → X)
    (hzero : latticePowerENorm 2 (fun i ↦ mX (x i)) = 0 →
      latticePowerENorm 2 (fun i ↦ mY (T i (x i))) = 0) :
    latticePowerENorm 2 (fun i ↦ mY (T i (x i))) ≤
      latticeSquareBound mX mY S * latticePowerENorm 2 fun i ↦ mX (x i) :=
  le_squareBound_mul (QX := fun {_} x ↦ latticePowerENorm 2 fun i ↦ mX (x i))
    (QY := fun {_} y ↦ latticePowerENorm 2 fun i ↦ mY (y i)) hT x (latticePowerENorm_ne_top _) hzero

/-- If a vanishing input square function forces a vanishing output square function, then a constant
bounds the lattice square bound exactly when it passes every finite test. The constant may be
infinite. For the absolute value and the modulus of Banach lattices this condition holds, see
`latticeSquareBound_abs_le_iff` and `latticeSquareBound_modulus_le_iff`. -/
theorem latticeSquareBound_le_iff {C : ℝ≥0∞}
    (hzero : ∀ {k : ℕ} (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
      latticePowerENorm 2 (fun i ↦ mX (x i)) = 0 →
        latticePowerENorm 2 (fun i ↦ mY (T i (x i))) = 0) :
    latticeSquareBound mX mY S ≤ C ↔
      ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
        latticePowerENorm 2 (fun i ↦ mY (T i (x i))) ≤ C * latticePowerENorm 2 fun i ↦ mX (x i) :=
  squareBound_le_iff (QX := fun {_} x ↦ latticePowerENorm 2 fun i ↦ mX (x i))
    (QY := fun {_} y ↦ latticePowerENorm 2 fun i ↦ mY (y i)) (fun _ ↦ latticePowerENorm_ne_top _)
    hzero

/-- Enlarging the operator family increases the lattice square bound. -/
@[gcongr]
theorem latticeSquareBound_mono (h : S ⊆ S') :
    latticeSquareBound mX mY S ≤ latticeSquareBound mX mY S' :=
  squareBound_mono h

/-- The empty family has lattice square bound zero. -/
@[simp]
theorem latticeSquareBound_empty :
    latticeSquareBound mX mY (∅ : Set (X →L[𝕜] Y)) = 0 :=
  squareBound_empty <| by
    rw [show (fun i ↦ mY ((![] : Fin 0 → Y) i)) = 0 from Subsingleton.elim _ _,
      latticePowerENorm_zero]

end Definition

section InnerProduct

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- For operators between real or complex inner product spaces, with the norm in place of the
absolute value, the lattice square bound equals the random bound with output and input moment two,
for every centred coefficient law of finite nonzero second moment. -/
theorem latticeSquareBound_norm_eq_familyBound_two (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (hν0 : eLpNorm id 2 ν ≠ 0) (S : Set (H →L[𝕜] K)) :
    latticeSquareBound (fun x : H ↦ ‖x‖) (fun y : K ↦ ‖y‖) S = familyBound ν 2 2 S := by
  -- The root mean square of the law cancels in every ratio.
  simp only [latticeSquareBound_def, familyBound_def,
    lawNorm_two_eq_mul_latticePowerENorm_norm hν h0,
    ENNReal.mul_div_mul_left _ _ hν0 hν.eLpNorm_ne_top]

/-- For operators on the real line, the lattice square bound equals the random bound with output and
input moment two, for every centred coefficient law of finite nonzero second moment. -/
theorem latticeSquareBound_abs_eq_familyBound_two {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hν0 : eLpNorm id 2 ν ≠ 0) (S : Set (ℝ →L[ℝ] ℝ)) :
    latticeSquareBound (abs : ℝ → ℝ) (abs : ℝ → ℝ) S = familyBound ν 2 2 S := by
  simpa only [Real.norm_eq_abs] using latticeSquareBound_norm_eq_familyBound_two hν h0 hν0 S

end InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [Lattice F]
  [IsOrderedAddMonoid F] [HasSolidNorm F] [NormedSpace ℝ F] [IsOrderedModule ℝ F] [CompleteSpace F]
  {q q' : ℝ} {p s : ℝ≥0∞}

section Real

variable {μ ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Set (E →L[ℝ] F)}

omit [HasSolidNorm F] [CompleteSpace F] in
/-- In real Banach lattices, a constant bounds the lattice square bound exactly when it passes every
finite test. The constant may be infinite, and the output lattice need not be complete. The absolute
values are omitted from the tests, since they do not change the square functions. -/
theorem latticeSquareBound_abs_le_iff {C : ℝ≥0∞} :
    latticeSquareBound (abs : E → E) (abs : F → F) S ≤ C ↔
      ∀ (k : ℕ) (T : Fin k → E →L[ℝ] F), (∀ i, T i ∈ S) → ∀ x : Fin k → E,
        latticePowerENorm 2 (fun i ↦ T i (x i)) ≤ C * latticePowerENorm 2 x := by
  rw [latticeSquareBound_le_iff]
  · simp only [latticePowerENorm_abs]
  · intro k T _ x hx
    obtain rfl : x = 0 := by simpa using hx
    simp [← Pi.zero_def]

section Cotype

variable [IsProbabilityMeasure μ]

/-- **Square bounds from sign bounds in real Banach lattices.** Let the input lattice have cotype
`q`, for some probability law on `[-1, 1]` and `1 ≤ q < ∞`. Then the lattice square bound of a
family is at most `5 √q * bestSignConstant 2 1` times the cotype constant times its bound for real
signs with output moment `s ≥ 1` and input moment `p ≤ 2q`. The output lattice need not have finite
cotype. -/
theorem latticeSquareBound_abs_le_mul_cot_mul_familyBound (hν : ν.IsUnitLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hs : 1 ≤ s) (hpq : p ≤ .ofReal (2 * q)) :
    latticeSquareBound (abs : E → E) (abs : F → F) S ≤
      ENNReal.ofReal (5 * √q) * bestSignConstant 2 1 * cot E μ (.ofReal q) (.ofReal q) *
        familyBound ν s p S := by
  have hp : ENNReal.ofReal (2 * q) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  grw [← familyBound_mono_exponent hs hpq]
  refine (squareBound_le_mul_familyBound_mul (q := 1) (a := bestSignConstant 2 1)
    (b := ENNReal.ofReal (5 * √q) * cot E μ (.ofReal q) (.ofReal q)) (hν.memLp_id _) hp
    (fun x ↦ ?_) fun y ↦ ?_).trans_eq (by ring) <;> rw [latticePowerENorm_abs]
  · exact lawNorm_le_five_mul_sqrt_mul_cot_mul_latticePowerENorm_two hν hμ hq le_rfl x
  · exact latticePowerENorm_two_le_bestSignConstant_mul_lawNorm_one hν y

/-- **Sign bounds from square bounds in real Banach lattices.** Let the output lattice have cotype
`q`, for some probability law on `[-1, 1]` and `1 ≤ q < ∞`. Then the bound of a family for real
signs with output moment `s ≤ 2q` and input moment `p ≥ 1` is at most `5 √q * bestSignConstant 2 1`
times the cotype constant times its lattice square bound. The input lattice need not have finite
cotype. -/
theorem familyBound_le_mul_cot_mul_latticeSquareBound_abs (hν : ν.IsUnitLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hsq : s ≤ .ofReal (2 * q)) (hp : 1 ≤ p) :
    familyBound ν s p S ≤
      ENNReal.ofReal (5 * √q) * bestSignConstant 2 1 * cot F μ (.ofReal q) (.ofReal q) *
        latticeSquareBound (abs : E → E) (abs : F → F) S := by
  grw [familyBound_mono_exponent hsq hp]
  refine (familyBound_le_mul_squareBound_mul
    (QX := fun {_} x ↦ latticePowerENorm 2 fun i ↦ |x i|)
    (QY := fun {_} y ↦ latticePowerENorm 2 fun i ↦ |y i|)
    (a := ENNReal.ofReal (5 * √q) * cot F μ (.ofReal q) (.ofReal q)) (b := bestSignConstant 2 1)
    (fun {_ _} h ↦ by simpa using h) (fun x ↦ ?_) fun y ↦ ?_).trans_eq
      (by rw [latticeSquareBound]; ring) <;> rw [latticePowerENorm_abs]
  · exact latticePowerENorm_two_le_bestSignConstant_mul_lawNorm_one hν x
  · exact lawNorm_le_five_mul_sqrt_mul_cot_mul_latticePowerENorm_two hν hμ hq le_rfl y

/-- **Square boundedness and random boundedness in real Banach lattices of finite cotype.** If the
input lattice has finite cotype `q` and the output lattice finite cotype `q'`, with
`1 ≤ q, q' < ∞` and probability laws `μ` and `μ'` on `[-1, 1]` that may be different, then the
lattice square bound of a family is finite if and only if its bound for real signs is finite, and
likewise for standard real Gaussian coefficients. The output and input moments of the random sums
are arbitrary in `(0, ∞)`. -/
theorem latticeSquareBound_abs_lt_top_iff_familyBound_lt_top {μ' : Measure ℝ}
    [IsProbabilityMeasure μ'] (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hμ' : ∀ᵐ z ∂μ', ‖z‖ ≤ 1) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hE : cot E μ (.ofReal q) (.ofReal q) ≠ ∞) (hF : cot F μ' (.ofReal q') (.ofReal q') ≠ ∞)
    (hs : s ≠ 0) (hs' : s ≠ ∞) (hp : p ≠ 0) (hp' : p ≠ ∞) :
    latticeSquareBound (abs : E → E) (abs : F → F) S < ∞ ↔ familyBound ν s p S < ∞ := by
  obtain ⟨a, ha⟩ := exists_latticePowerENorm_two_le_mul_lawNorm (E := F) hν hs
  obtain ⟨b, hb⟩ := exists_lawNorm_le_mul_latticePowerENorm_two (E := E) hν hμ hq hE hp'
  obtain ⟨c, hc⟩ := exists_lawNorm_le_mul_latticePowerENorm_two (E := F) hν hμ' hq' hF hs'
  obtain ⟨d, hd⟩ := exists_latticePowerENorm_two_le_mul_lawNorm (E := E) hν hp
  refine squareBound_lt_top_iff_familyBound_lt_top (a := a) (b := b) (c := c) (d := d)
    (fun x ↦ ?_) (fun y ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_) <;> rw [latticePowerENorm_abs]
  exacts [hb _ x, ha _ y, hd _ x, hc _ y]

end Cotype

end Real

section Complex

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] (L : LatticeComplexification E V) (M : LatticeComplexification F W)
  {μ ν : Measure ℂ} {S : Set (V →L[ℂ] W)}

omit [IsOrderedAddMonoid F] [HasSolidNorm F] [IsOrderedModule ℝ F] [CompleteSpace F] in
/-- In complex Banach lattices, a constant bounds the lattice square bound of the moduli exactly
when it passes every finite test. The constant may be infinite, and the output lattice need not be
complete. -/
theorem latticeSquareBound_modulus_le_iff {C : ℝ≥0∞} :
    latticeSquareBound L.modulus M.modulus S ≤ C ↔
      ∀ (k : ℕ) (T : Fin k → V →L[ℂ] W), (∀ i, T i ∈ S) → ∀ x : Fin k → V,
        latticePowerENorm 2 (fun i ↦ M.modulus (T i (x i))) ≤
          C * latticePowerENorm 2 fun i ↦ L.modulus (x i) := by
  refine latticeSquareBound_le_iff fun T _ x hx ↦ ?_
  obtain rfl := L.latticePowerENorm_modulus_eq_zero_iff.1 hx
  simp [← Pi.zero_def]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Square bounds from phase bounds in complex Banach lattices.** Let the input lattice have
cotype `q`, for some probability law on the closed unit disc and `1 ≤ q < ∞`. Then the lattice
square bound of a family is at most `5 √q * bestSignConstant 2 1` times the cotype constant times
its bound for uniform phases with output moment `s ≥ 1` and input moment `p ≤ 2q`. The constants
are those of the real case, and the output lattice need not have finite cotype. -/
theorem latticeSquareBound_modulus_le_mul_cot_mul_familyBound (hν : ν.IsUnitLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hs : 1 ≤ s) (hpq : p ≤ .ofReal (2 * q)) :
    latticeSquareBound L.modulus M.modulus S ≤
      ENNReal.ofReal (5 * √q) * bestSignConstant 2 1 * cot V μ (.ofReal q) (.ofReal q) *
        familyBound ν s p S := by
  have hp : ENNReal.ofReal (2 * q) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  grw [← familyBound_mono_exponent hs hpq]
  refine (squareBound_le_mul_familyBound_mul (q := 1) (a := bestSignConstant 2 1)
    (b := ENNReal.ofReal (5 * √q) * cot V μ (.ofReal q) (.ofReal q)) (hν.memLp_id _) hp
    (L.lawNorm_le_five_mul_sqrt_mul_cot_mul_latticePowerENorm_two_modulus hν hμ hq le_rfl)
    (M.latticePowerENorm_two_modulus_le_bestSignConstant_mul_lawNorm_one hν)).trans_eq (by ring)

/-- **Phase bounds from square bounds in complex Banach lattices.** Let the output lattice have
cotype `q`, for some probability law on the closed unit disc and `1 ≤ q < ∞`. Then the bound of a
family for uniform phases with output moment `s ≤ 2q` and input moment `p ≥ 1` is at most
`5 √q * bestSignConstant 2 1` times the cotype constant times its lattice square bound. The
constants are those of the real case, and the input lattice need not have finite cotype. -/
theorem familyBound_le_mul_cot_mul_latticeSquareBound_modulus (hν : ν.IsUnitLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hsq : s ≤ .ofReal (2 * q)) (hp : 1 ≤ p) :
    familyBound ν s p S ≤
      ENNReal.ofReal (5 * √q) * bestSignConstant 2 1 * cot W μ (.ofReal q) (.ofReal q) *
        latticeSquareBound L.modulus M.modulus S := by
  grw [familyBound_mono_exponent hsq hp]
  exact (familyBound_le_mul_squareBound_mul
    (QX := fun {_} x ↦ latticePowerENorm 2 fun i ↦ L.modulus (x i))
    (QY := fun {_} y ↦ latticePowerENorm 2 fun i ↦ M.modulus (y i))
    (a := ENNReal.ofReal (5 * √q) * cot W μ (.ofReal q) (.ofReal q)) (b := bestSignConstant 2 1)
    L.latticePowerENorm_modulus_eq_zero_iff.1
    (L.latticePowerENorm_two_modulus_le_bestSignConstant_mul_lawNorm_one hν)
    (M.lawNorm_le_five_mul_sqrt_mul_cot_mul_latticePowerENorm_two_modulus hν hμ hq
      le_rfl)).trans_eq (by rw [latticeSquareBound]; ring)

/-- **Square boundedness and random boundedness in complex Banach lattices of finite cotype.** If
the input lattice has finite cotype `q` and the output lattice finite cotype `q'`, with
`1 ≤ q, q' < ∞` and probability laws `μ` and `μ'` on the closed unit disc that may be different,
then the lattice square bound of a family is finite if and only if its bound for uniform phases is
finite, and likewise for standard complex Gaussian coefficients. The output and input moments of the
random sums are arbitrary in `(0, ∞)`. -/
theorem latticeSquareBound_modulus_lt_top_iff_familyBound_lt_top {μ' : Measure ℂ}
    [IsProbabilityMeasure μ'] (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hμ' : ∀ᵐ z ∂μ', ‖z‖ ≤ 1) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hV : cot V μ (.ofReal q) (.ofReal q) ≠ ∞) (hW : cot W μ' (.ofReal q') (.ofReal q') ≠ ∞)
    (hs : s ≠ 0) (hs' : s ≠ ∞) (hp : p ≠ 0) (hp' : p ≠ ∞) :
    latticeSquareBound L.modulus M.modulus S < ∞ ↔ familyBound ν s p S < ∞ := by
  obtain ⟨a, ha⟩ := M.exists_latticePowerENorm_two_modulus_le_mul_lawNorm hν hs
  obtain ⟨b, hb⟩ := L.exists_lawNorm_le_mul_latticePowerENorm_two_modulus hν hμ hq hV hp'
  obtain ⟨c, hc⟩ := M.exists_lawNorm_le_mul_latticePowerENorm_two_modulus hν hμ' hq' hW hs'
  obtain ⟨d, hd⟩ := L.exists_latticePowerENorm_two_modulus_le_mul_lawNorm hν hp
  exact squareBound_lt_top_iff_familyBound_lt_top (a := a) (b := b) (c := c) (d := d)
    (fun x ↦ hb _ x) (fun y ↦ ha _ y) (fun x ↦ hd _ x) (fun y ↦ hc _ y)

end Complex

end TauCeti.RBounded
