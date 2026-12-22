/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Hopf

import TauCeti.QuantumGroups.HalfAlgebra.Grading
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Comparison
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Pairing
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing

/-!
# Degrees of primitive elements of the Serre half algebra

Let `H = T / I_S` be the Serre presentation of the positive half of a quantized enveloping algebra,
with its braided coproduct and antipode `S`. For generic `q`, over a field of any characteristic,
the degree of a nonzero homogeneous primitive element of `H` is a simple root. The proof compares
`H` with Lusztig's algebra `f`, whose form is nondegenerate: a primitive element whose degree is not
a simple root has an image in `f` which is orthogonal to `1`, to the generators and to all products
of elements without constant term.

On the piece of degree `ν = Σ nᵢαᵢ` the square `S²` is the scalar `q^e(ν)` with
`e(ν) = (ν, ν) - Σᵢ 2dᵢnᵢ`
(`TauCeti.SymmetrizableDatum.braidedAntipodeSquareExponent`). The antipode negates primitive
elements, so that `S²` fixes them and `e(ν) = 0` in the degree of a nonzero one. This condition is
necessary but not sufficient: `e` also vanishes in the degrees `(1 - aᵢⱼ)αᵢ + αⱼ` of the quantum
Serre elements
(`TauCeti.SymmetrizableDatum.braidedAntipodeSquareExponent_nsmul_single_add_single`).

Two examples follow. In type `A₁^(1)` the degree `δ = α₀ + α₁` has `(δ, δ) = 0` and `e(δ) = -4d₀`,
so there is no nonzero primitive element of degree `δ`. In type `B₂` the two Serre degrees are
`3α₀ + α₁` and `α₀ + 2α₁`.

## Main results

* `TauCeti.exists_eq_single_of_isSkewPrimitiveElem`: the degree of a nonzero homogeneous primitive
  element is a simple root.
* `TauCeti.braidedAntipodeSquareExponent_eq_zero_of_isSkewPrimitiveElem`: the exponent `e` vanishes
  in the degree of a nonzero homogeneous primitive element.
* `TauCeti.eq_zero_of_isSkewPrimitiveElem_of_norm_nonpos`: no nonzero primitive elements in degrees
  of nonpositive norm.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§1.2 and 1.4.
-/

public section

local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

namespace TauCeti

open QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
  {D : CartanDatum I X Y} {q : K}

local notation "E" => D.toSymmetrizableDatum.braidedAntipodeSquareExponent

/-- A simple generator is orthogonal to the image in `f` of every degree other than its own. -/
private theorem halfPairing_generator_halfSerreToHalf_eq_zero
    (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    {i : I} {ν : I →₀ ℕ}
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
    (hx : let := halfSerreCoalgebra D q hgen.ne_zero
            fun i _ _ => quantumFactorial_ne_zero (hgen.pow (D.symmetrizer_pos i)) _
          Coalgebra.IsSkewPrimitiveElem K 1 1 x)
    (hx0 : x ≠ 0) : ∃ i, ν = Finsupp.single i 1 := by
  by_contra! hi
  have hq := hgen.ne_zero
  have hfac (i j : I) (_ : i ≠ j) :
      quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0 :=
    quantumFactorial_ne_zero (hgen.pow (D.symmetrizer_pos i)) _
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

/-- For generic `q`, the degree `ν` of a nonzero homogeneous primitive element of the Serre half
algebra satisfies `(ν, ν) = Σᵢ 2dᵢνᵢ`. -/
theorem braidedAntipodeSquareExponent_eq_zero_of_isSkewPrimitiveElem
    (hgen : IsGenericQuantumParameter q) {ν : I →₀ ℕ} {x : HalfSerre D q}
    (hν : x ∈ halfSerreGradedPiece D q ν)
    (hx : let := halfSerreCoalgebra D q hgen.ne_zero
            fun i _ _ => quantumFactorial_ne_zero (hgen.pow (D.symmetrizer_pos i)) _
          Coalgebra.IsSkewPrimitiveElem K 1 1 x)
    (hx0 : x ≠ 0) : E (toRootLattice ν) = 0 := by
  obtain ⟨i, rfl⟩ := exists_eq_single_of_isSkewPrimitiveElem hgen hν hx hx0
  simp [Finsupp.mapRange.addMonoidHom_apply]

/-- For generic `q`, a primitive element of the Serre half algebra whose degree `ν` satisfies
`(ν, ν) ≤ 0` is zero. -/
theorem eq_zero_of_isSkewPrimitiveElem_of_norm_nonpos
    (hgen : IsGenericQuantumParameter q) {ν : I →₀ ℕ} {x : HalfSerre D q}
    (hν : x ∈ halfSerreGradedPiece D q ν)
    (hx : let := halfSerreCoalgebra D q hgen.ne_zero
            fun i _ _ => quantumFactorial_ne_zero (hgen.pow (D.symmetrizer_pos i)) _
          Coalgebra.IsSkewPrimitiveElem K 1 1 x)
    (hnorm : D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm
      (toRootLattice ν) (toRootLattice ν) ≤ 0) : x = 0 := by
  by_contra hx0
  obtain ⟨i, rfl⟩ := exists_eq_single_of_isSkewPrimitiveElem hgen hν hx hx0
  refine hnorm.not_gt ?_
  simpa [Finsupp.mapRange.addMonoidHom_apply, Matrix.finsuppBilinForm_single_single,
    SymmetrizableDatum.symmetrizedMatrix_apply_self] using D.symmetrizer_pos i

/-! ### Type `A₁^(1)` -/

section AffineA₁

variable {D : CartanDatum (Fin 2) X Y}

/-- The null root `δ = α₀ + α₁` of a datum of type `A₁^(1)` is isotropic. -/
theorem norm_delta_eq_zero_of_cartan_eq_affineA₁ (hD : D.cartan = !![2, -2; -2, 2]) :
    D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm
      (toRootLattice (Finsupp.single 0 1 + Finsupp.single 1 1))
      (toRootLattice (Finsupp.single 0 1 + Finsupp.single 1 1)) = 0 := by
  rw [SymmetrizableDatum.finsuppBilinForm_symmetrizedMatrix_mapRange_natCast]
  simp [Finsupp.weight_single, hD]

/-- In type `A₁^(1)` the antipode square is the scalar `q^(-4d₀)` in degree `δ = α₀ + α₁`, for every
`q`. -/
theorem halfSerreAntipode_halfSerreAntipode_delta_of_cartan_eq_affineA₁
    (hD : D.cartan = !![2, -2; -2, 2])
    {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q (Finsupp.single 0 1 + Finsupp.single 1 1)) :
    halfSerreAntipode D q (halfSerreAntipode D q x) = q ^ (-4 * D.symmetrizer 0 : ℤ) • x := by
  have h := D.toSymmetrizableDatum.braidedAntipodeSquareExponent_nsmul_single_add_single 0 1 1
  have h01 : D.toSymmetrizableDatum.cartan 0 1 = -2 := by simp [hD]
  have hE : D.toSymmetrizableDatum.braidedAntipodeSquareExponent
      (toRootLattice (Finsupp.single 0 1 + Finsupp.single 1 1)) = -4 * D.symmetrizer 0 := by
    rw [one_smul, h01, D.toSymmetrizableDatum_symmetrizer] at h
    rw [h]
    push_cast
    ring
  rw [halfSerreAntipode_halfSerreAntipode_of_mem D q hx, hE]

/-- For generic `q`, for instance `q = t` in `𝔽₂(t)`, the Serre half algebra of type `A₁^(1)` has no
nonzero primitive element of degree `δ = α₀ + α₁`. -/
theorem eq_zero_of_isSkewPrimitiveElem_delta_of_cartan_eq_affineA₁
    (hD : D.cartan = !![2, -2; -2, 2])
    (hgen : IsGenericQuantumParameter q) {x : HalfSerre D q}
    (hδ : x ∈ halfSerreGradedPiece D q (Finsupp.single 0 1 + Finsupp.single 1 1))
    (hx : let := halfSerreCoalgebra D q hgen.ne_zero
            fun i _ _ => quantumFactorial_ne_zero (hgen.pow (D.symmetrizer_pos i)) _
          Coalgebra.IsSkewPrimitiveElem K 1 1 x) : x = 0 :=
  eq_zero_of_isSkewPrimitiveElem_of_norm_nonpos hgen hδ hx
    (norm_delta_eq_zero_of_cartan_eq_affineA₁ hD).le

end AffineA₁

/-! ### The Serre degrees in type `B₂` -/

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
