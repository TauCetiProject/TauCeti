/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Hopf

import TauCeti.QuantumGroups.HalfAlgebra.Grading
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Comparison
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Pairing
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing

/-!
# Degrees of primitive elements of the Serre half algebra

Let `H = T / I_S` be the Serre presentation of the positive half of a quantized enveloping algebra,
with its braided coproduct and antipode `S`. On the piece of degree `ν = Σ nᵢαᵢ` the square `S²` is
the scalar `q^e(ν)` with `e(ν) = (ν, ν) - Σᵢ 2dᵢnᵢ`
(`TauCeti.SymmetrizableDatum.braidedAntipodeSquareExponent`). A primitive element `x` has
`S x = -x`, so `S² x = x`. Hence for generic `q` a nonzero homogeneous primitive element has a
degree with `e(ν) = 0`, and there is none in a degree `ν` with `(ν, ν) ≤ 0`, in particular none in
an isotropic degree. This holds over fields of every characteristic.

The simple roots satisfy `e(αᵢ) = 0`, and so do the degrees `(1 - aᵢⱼ)αᵢ + αⱼ` of the quantum Serre
elements. More precisely `e(mαᵢ + αⱼ) = 2dᵢm(m - 1 + aᵢⱼ)`, so that among the degrees `mαᵢ + αⱼ`
only `αⱼ` and the degree of the Serre element have `e = 0`, for `i ≠ j`. So `e(ν) = 0` is a
necessary condition, not a sufficient one. The comparison of `H` with Lusztig's algebra `f`, whose
form is nondegenerate, gives the exact answer: for generic `q` the degree of a nonzero homogeneous
primitive element is a simple root. The proof of this comparison uses the antipode.

The two instances at the end are checks of §1.3a of the roadmap QuantumEnvelopingAlgebras: in type
`A₁^(1)` the degree `δ = α₀ + α₁` has `(δ, δ) = 0` and `e(δ) = -4d₀`, so there is no nonzero
primitive element of degree `δ`; and in type `B₂` the two Serre degrees are `3α₀ + α₁` and
`α₀ + 2α₁`.

## Main results

* `TauCeti.halfSerreAntipode_halfSerreAntipode_eq_self_iff`: the degrees in which `S²` has a nonzero
  fixed vector.
* `TauCeti.braidedAntipodeSquareExponent_eq_zero_of_isSkewPrimitiveElem`: the degree of a nonzero
  primitive element.
* `TauCeti.eq_zero_of_isSkewPrimitiveElem_of_norm_nonpos`: no nonzero primitive elements in degrees
  of nonpositive norm.
* `TauCeti.exists_eq_single_of_isSkewPrimitiveElem`: the degree of a nonzero homogeneous primitive
  element is a simple root.
* `TauCeti.serreSum_mem_wordSpan`: the degree of the quantum Serre element.
* `TauCeti.SymmetrizableDatum.braidedAntipodeSquareExponent_nsmul_single_add_single`: the exponent
  in degree `mαᵢ + αⱼ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§1.2 and 1.4.
-/

public section

local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

/-- In a nonzero degree `ν` with `(ν, ν) ≤ 0` the exponent of the antipode square is negative. -/
theorem braidedAntipodeSquareExponent_neg_of_norm_nonpos {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (h : A.symmetrizedMatrix.finsuppBilinForm (toRootLattice ν) (toRootLattice ν) ≤ 0) :
    A.braidedAntipodeSquareExponent (toRootLattice ν) < 0 := by
  have hweight : 0 < Finsupp.weight (fun i => (A.symmetrizer i : ℤ)) (toRootLattice ν) := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hν
    rw [Finsupp.weight_apply, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.sum_mapRange_index (by simp)]
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      ⟨i, hi, mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
        (Int.natCast_pos.mpr (A.symmetrizer_pos i))⟩
  rw [braidedAntipodeSquareExponent_def]
  omega

/-- The exponent of the antipode square in degree `mαᵢ + αⱼ` is `2dᵢm(m - 1 + aᵢⱼ)`. For `i ≠ j` it
vanishes exactly for `m = 0` and for `m = 1 - aᵢⱼ`, the degree of the quantum Serre element. -/
theorem braidedAntipodeSquareExponent_nsmul_single_add_single (i j : I) (m : ℕ) :
    A.braidedAntipodeSquareExponent
        (toRootLattice (m • Finsupp.single i 1 + Finsupp.single j 1)) =
      2 * A.symmetrizer i * m * (m - 1 + A.cartan i j) := by
  have h (n : ℕ) (k : I) : toRootLattice (Finsupp.single k n) = Finsupp.single k (n : ℤ) := by
    simp [Finsupp.mapRange.addMonoidHom_apply]
  have hm : A.braidedAntipodeSquareExponent (Finsupp.single i (m : ℤ)) =
      2 * A.symmetrizer i * m * (m - 1) := by
    rw [braidedAntipodeSquareExponent_def, Matrix.finsuppBilinForm_single_single,
      A.symmetrizedMatrix_apply_self]
    simp only [Finsupp.weight_single, smul_eq_mul]
    ring
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, map_add, h, h, Nat.cast_one,
    braidedAntipodeSquareExponent_add, braidedAntipodeSquareExponent_single, hm,
    Matrix.finsuppBilinForm_single_single, symmetrizedMatrix_apply]
  ring

end TauCeti.SymmetrizableDatum

namespace TauCeti

open QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
  {D : CartanDatum I X Y} {q : K}

local notation "E" => D.toSymmetrizableDatum.braidedAntipodeSquareExponent

/-- For generic `q`, the antipode square fixes a nonzero element of degree `ν` exactly when the
exponent `(ν, ν) - Σᵢ 2dᵢνᵢ` vanishes. -/
theorem halfSerreAntipode_halfSerreAntipode_eq_self_iff (hq : IsGenericQuantumParameter q)
    {ν : I →₀ ℕ} {x : HalfSerre D q} (hx : x ∈ halfSerreGradedPiece D q ν) (hx0 : x ≠ 0) :
    halfSerreAntipode D q (halfSerreAntipode D q x) = x ↔ E (toRootLattice ν) = 0 := by
  rw [halfSerreAntipode_halfSerreAntipode_of_mem D q hx]
  refine ⟨fun h => hq.zpow_injective ?_, fun h => by rw [h, zpow_zero, one_smul]⟩
  exact smul_left_injective K hx0 (by simpa using h)

variable (hq : q ≠ 0)
  (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-- The braided antipode negates primitive elements of the Serre half algebra. -/
theorem halfSerreAntipode_eq_neg_of_isSkewPrimitiveElem {x : HalfSerre D q}
    (hx : let := halfSerreCoalgebra D q hq hfac; Coalgebra.IsSkewPrimitiveElem K 1 1 x) :
    halfSerreAntipode D q x = -x := by
  let := halfSerreCoalgebra D q hq hfac
  have hε : halfSerreAugmentation D q x = 0 := by
    rw [← halfSerreCoalgebra_counit D q hq hfac x]
    exact hx.counit_eq_zero
  have h := halfSerreAntipode_rTensor_comul D q hq hfac x
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa [hx.comul_eq_tmul_add_tmul, hε] using h

/-- For generic `q`, the degree `ν` of a nonzero homogeneous primitive element of the Serre half
algebra satisfies `(ν, ν) = Σᵢ 2dᵢνᵢ`. -/
theorem braidedAntipodeSquareExponent_eq_zero_of_isSkewPrimitiveElem
    (hgen : IsGenericQuantumParameter q) {ν : I →₀ ℕ} {x : HalfSerre D q}
    (hν : x ∈ halfSerreGradedPiece D q ν)
    (hx : let := halfSerreCoalgebra D q hq hfac; Coalgebra.IsSkewPrimitiveElem K 1 1 x)
    (hx0 : x ≠ 0) : E (toRootLattice ν) = 0 := by
  rw [← halfSerreAntipode_halfSerreAntipode_eq_self_iff hgen hν hx0]
  have h := halfSerreAntipode_eq_neg_of_isSkewPrimitiveElem hq hfac hx
  rw [h, map_neg, h, neg_neg]

/-- For generic `q`, a primitive element of the Serre half algebra whose degree `ν` satisfies
`(ν, ν) ≤ 0` is zero. -/
theorem eq_zero_of_isSkewPrimitiveElem_of_norm_nonpos
    (hgen : IsGenericQuantumParameter q) {ν : I →₀ ℕ} {x : HalfSerre D q}
    (hν : x ∈ halfSerreGradedPiece D q ν)
    (hx : let := halfSerreCoalgebra D q hq hfac; Coalgebra.IsSkewPrimitiveElem K 1 1 x)
    (hnorm : D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm
      (toRootLattice ν) (toRootLattice ν) ≤ 0) : x = 0 := by
  by_contra hx0
  have h0 := braidedAntipodeSquareExponent_eq_zero_of_isSkewPrimitiveElem hq hfac hgen hν hx hx0
  rcases eq_or_ne ν 0 with rfl | hν0
  · -- In degree zero `x` is a scalar, and its counit vanishes.
    let := halfSerreCoalgebra D q hq hfac
    rw [halfSerreGradedPiece_zero, Submodule.mem_span_singleton] at hν
    obtain ⟨c, rfl⟩ := hν
    have hc := (halfSerreCoalgebra_counit D q hq hfac _).symm.trans hx.counit_eq_zero
    rw [map_smul, map_one, smul_eq_mul, mul_one] at hc
    exact hx0 (by rw [hc, zero_smul])
  · exact (D.toSymmetrizableDatum.braidedAntipodeSquareExponent_neg_of_norm_nonpos hν0 hnorm).ne h0

/-- A simple generator is orthogonal to the image in `f` of every degree other than its own. -/
private theorem halfPairing_generator_halfSerreToHalf_eq_zero {i : I} {ν : I →₀ ℕ}
    (hi : ν ≠ Finsupp.single i 1) {x : HalfSerre D q} (hx : x ∈ halfSerreGradedPiece D q ν) :
    halfPairing _ (cartanBraiding_symm D q) (halfGenerator _ _ i) (halfSerreToHalf D q hfac x) =
      0 := by
  induction hx using GradedAlgebra.wordSpan_induction with
  | word w hw =>
    have h := halfPairing_list_prod_map_halfGenerator _ (cartanBraiding_symm D q) [i] w
    rw [freePairing_list_prod_map_ι_eq_zero_of_multidegree_ne _
      (by simpa [hw] using hi.symm)] at h
    rw [map_list_prod, List.map_map]
    simpa [Function.comp_def] using h
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- **For generic `q`, the degree of a nonzero homogeneous primitive element of the Serre half
algebra is a simple root.** -/
theorem exists_eq_single_of_isSkewPrimitiveElem
    (hgen : IsGenericQuantumParameter q) {ν : I →₀ ℕ} {x : HalfSerre D q}
    (hν : x ∈ halfSerreGradedPiece D q ν)
    (hx : let := halfSerreCoalgebra D q hq hfac; Coalgebra.IsSkewPrimitiveElem K 1 1 x)
    (hx0 : x ≠ 0) : ∃ i, ν = Finsupp.single i 1 := by
  by_contra! hi
  let := halfSerreCoalgebra D q hq hfac
  have hε : halfSerreAugmentation D q x = 0 := by
    rw [← halfSerreCoalgebra_counit D q hq hfac x]
    exact hx.counit_eq_zero
  -- Every left skew derivative of the image of `x` in `f` is orthogonal to `f`, so it vanishes.
  have hrem (i : I) :
      halfRemove _ (cartanBraiding_symm D q) i (halfSerreToHalf D q hfac x) = 0 := by
    refine (halfPairing_nondegenerate _ (cartanBraiding_symm D q)).2 _ fun y => ?_
    obtain ⟨y, rfl⟩ := halfSerreToHalf_surjective D q hfac y
    rw [← halfPairing_generator_mul_left, ← halfSerreToHalf_generator D q hfac, ← map_mul,
      halfPairing_halfSerreToHalf_mul D q hq hfac, hx.comul_eq_tmul_add_tmul]
    simp [halfPairing_generator_halfSerreToHalf_eq_zero hfac (hi i) hν]
  apply hx0
  apply halfSerreToHalf_injective D q hfac fun i => hgen.pow (D.symmetrizer_pos i)
  rw [(forall_halfRemove_eq_zero_iff _ _ _).1 hrem, halfAugmentation_halfSerreToHalf, hε, map_zero,
    map_zero]

/-! ### Type `A₁^(1)` -/

section AffineA₁

variable {D : CartanDatum (Fin 2) X Y}

/-- The null root `δ = α₀ + α₁` of a datum of type `A₁^(1)` is isotropic. -/
theorem norm_delta_eq_zero_of_cartan_eq (hD : D.cartan = !![2, -2; -2, 2]) :
    D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm
      (toRootLattice (Finsupp.single 0 1 + Finsupp.single 1 1))
      (toRootLattice (Finsupp.single 0 1 + Finsupp.single 1 1)) = 0 := by
  rw [SymmetrizableDatum.finsuppBilinForm_symmetrizedMatrix_mapRange_natCast]
  simp [Finsupp.weight_single, hD]

/-- In type `A₁^(1)` the antipode square is the scalar `q^(-4d₀)` in degree `δ = α₀ + α₁`, for every
`q`. -/
theorem halfSerreAntipode_halfSerreAntipode_delta (hD : D.cartan = !![2, -2; -2, 2])
    {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q (Finsupp.single 0 1 + Finsupp.single 1 1)) :
    halfSerreAntipode D q (halfSerreAntipode D q x) = q ^ (-4 * D.symmetrizer 0 : ℤ) • x := by
  rw [halfSerreAntipode_halfSerreAntipode_of_mem D q hx]
  have h := D.toSymmetrizableDatum.braidedAntipodeSquareExponent_nsmul_single_add_single 0 1 1
  rw [one_smul] at h
  rw [h, D.toSymmetrizableDatum_cartan, hD, D.toSymmetrizableDatum_symmetrizer]
  congr 2
  simp
  ring

/-- For generic `q`, for instance `q = t` in `𝔽₂(t)`, the Serre half algebra of type `A₁^(1)` has no
nonzero primitive element of degree `δ = α₀ + α₁`. -/
theorem eq_zero_of_isSkewPrimitiveElem_delta (hD : D.cartan = !![2, -2; -2, 2])
    (hgen : IsGenericQuantumParameter q) {x : HalfSerre D q}
    (hδ : x ∈ halfSerreGradedPiece D q (Finsupp.single 0 1 + Finsupp.single 1 1))
    (hx : let := halfSerreCoalgebra D q hgen.ne_zero
            fun i _ _ => quantumFactorial_ne_zero (hgen.pow (D.symmetrizer_pos i)) _
          Coalgebra.IsSkewPrimitiveElem K 1 1 x) : x = 0 :=
  eq_zero_of_isSkewPrimitiveElem_of_norm_nonpos _ _ hgen hδ hx
    (norm_delta_eq_zero_of_cartan_eq hD).le

end AffineA₁

/-! ### The degree of the Serre elements and type `B₂` -/

omit [DecidableEq I] in
/-- The quantum Serre element of the free algebra for `(i, j)` has degree `(1 - aᵢⱼ)αᵢ + αⱼ`, where
`1 - aᵢⱼ` is the natural number `D.serreLength i j`, which is zero for `i = j`. -/
theorem serreSum_mem_wordSpan (D : CartanDatum I X Y) (q : K) (i j : I) :
    serreSum D q (FreeAlgebra.ι K) i j ∈ GradedAlgebra.wordSpan K (FreeAlgebra.ι K)
      (fun i => Finsupp.single i 1)
      (D.serreLength i j • Finsupp.single i 1 + Finsupp.single j 1) := by
  rw [serreSum_eq_serreSumWithCoefficients]
  exact serreSumWithCoefficients_mem_graded D _
    (GradedAlgebra.mem_wordSpan_self (FreeAlgebra.ι K) (fun i => Finsupp.single i 1) i)
    (GradedAlgebra.mem_wordSpan_self (FreeAlgebra.ι K) (fun i => Finsupp.single i 1) j)

/-- In type `B₂`, with `α₀` short and `α₁` long, the degrees of the two quantum Serre elements are
`3α₀ + α₁` and `α₀ + 2α₁`. -/
theorem serreSum_mem_wordSpan_of_cartan_eq_B₂ {D : CartanDatum (Fin 2) X Y}
    (hD : D.cartan = !![2, -2; -1, 2]) (q : K) :
    serreSum D q (FreeAlgebra.ι K) 0 1 ∈ GradedAlgebra.wordSpan K (FreeAlgebra.ι K)
        (fun i => Finsupp.single i 1) (3 • Finsupp.single 0 1 + Finsupp.single 1 1) ∧
      serreSum D q (FreeAlgebra.ι K) 1 0 ∈ GradedAlgebra.wordSpan K (FreeAlgebra.ι K)
        (fun i => Finsupp.single i 1) (Finsupp.single 0 1 + 2 • Finsupp.single 1 1) := by
  have h₁ := serreSum_mem_wordSpan D q 0 1
  have h₂ := serreSum_mem_wordSpan D q 1 0
  rw [show D.serreLength 0 1 = 3 by simp [CartanDatum.serreLength_def, hD]] at h₁
  rw [show D.serreLength 1 0 = 2 by simp [CartanDatum.serreLength_def, hD]] at h₂
  exact ⟨h₁, by rwa [add_comm]⟩

end TauCeti
