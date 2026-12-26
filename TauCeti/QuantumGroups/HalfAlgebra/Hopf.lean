/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Antipode
public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.Reversal
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Flip
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Hopf

import TauCeti.Algebra.Group.AddChar.Nat
import TauCeti.QuantumGroups.QuantumInteger.BraidedTensorProduct

/-!
# The braided bialgebra structure of Lusztig's half

Let `ψ` be a bicharacter on multidegrees whose values on pairs of simple degrees are the
symmetric generator braiding `χ`. When the half algebra `f` is projective over the base ring,
for instance over a field, the radical of Lusztig's form is a coideal for the free braided
coproduct. The free coproduct therefore descends to a graded algebra map
`r : f → f ⊗_ψ f` into the braided tensor square, sending each generator to the sum of its two
tensor inclusions. It is coassociative, and the augmentation is a counit on both sides, so `f`
is a coalgebra over the base ring.

The word reversal `σ` turns `r` into the opposite coproduct: `r (σ x)` is the image of `r x` under
`a ⊗ b ↦ σ b ⊗ σ a` (`TauCeti.halfComul_halfReverse`).

Over a field, `TauCeti.halfComul_quantumDividedPower` gives the coproduct of the divided powers of a
simple generator.

For a symmetric matrix of braiding units, the signed braided reversal `S` satisfies both
convolution identities `m ∘ (S ⊗ id) ∘ r = η ∘ ε` and `m ∘ (id ⊗ S) ∘ r = η ∘ ε`, so it is
the braided antipode of `f`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2, in particular §1.2.8 for the reversal.
* M. Graña and I. Heckenberger, *On a factorization of graded Hopf algebras using Lyndon
  words*, J. Algebra 314 (2007), Remark 3.10.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

open BraidedTensorProduct FreeAlgebra

section Coproduct

variable {R I : Type*} [CommRing R] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)
variable (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
variable [Module.Projective R (Half χ hχ)]

local notation "𝒯" =>
  GradedAlgebra.wordSpan R (ι R : I → FreeAlgebra R I) (fun i => Finsupp.single i 1)
local notation "ℋ" => halfGradedPiece χ hχ
local notation "H" => Half χ hχ
local notation "θ" => halfGenerator χ hχ
local notation "hgen" =>
  GradedAlgebra.mem_wordSpan_self (R := R) (ι R) (fun i : I => Finsupp.single i (1 : ℕ))
local notation "Δ₀" =>
  GradedAlgHom.comp (mapGraded ψ (halfMkGraded χ hχ) (halfMkGraded χ hχ))
    (freeBraidedComul 𝒯 hgen ψ)

include hψ in
/-- The free braided coproduct, followed by the projection to the half algebra in both
factors, vanishes on the radical. -/
theorem mapGraded_halfMkGraded_freeBraidedComul_eq_zero {x : FreeAlgebra R I}
    (hx : x ∈ halfRadical χ) : Δ₀ x = 0 := by
  obtain rfl : χ = fun i j => ψ (Finsupp.single i 1) (Finsupp.single j 1) :=
    funext₂ fun i j => (hψ i j).symm
  have hmk : (GradedAlgHom.toAlgHom (halfMkGraded _ hχ)).toLinearMap = (halfMk _ hχ).toLinearMap :=
    LinearMap.ext fun y => by simp
  ext
  rw [GradedAlgHom.comp_apply, toTensorProduct_mapGraded, toTensorProduct_zero, hmk]
  exact map_halfMk_freeBraidedComul_eq_zero 𝒯 hgen ψ hχ hx

/-- **The braided coproduct of Lusztig's half**, obtained by descending the free braided
coproduct along the projection to the half algebra. It preserves the multidegree and sends
each simple generator to the sum of its two tensor inclusions. -/
def halfComul : ℋ →ₐᵍ[R] grading ℋ ℋ ψ :=
  GradedAlgHom.ofAdjoinRangeEqTop
    (halfLift χ hχ (GradedAlgHom.toAlgHom Δ₀)
      fun _ hx => mapGraded_halfMkGraded_freeBraidedComul_eq_zero χ hχ ψ hψ hx)
    (adjoin_range_halfGenerator χ hχ) (halfGenerator_mem_halfGradedPiece χ hχ) fun i => by
      rw [← halfMk_ι, halfLift_halfMk]
      exact Graded.map_mem Δ₀ (hgen i)

/-- On a free representative, the coproduct is the free braided coproduct followed by the
projection in both factors. -/
@[simp]
theorem halfComul_halfMk (x : FreeAlgebra R I) :
    halfComul χ hχ ψ hψ (halfMk χ hχ x) =
      mapGraded ψ (halfMkGraded χ hχ) (halfMkGraded χ hχ) (freeBraidedComul 𝒯 hgen ψ x) := by
  rw [halfComul, GradedAlgHom.coe_ofAdjoinRangeEqTop, halfLift_halfMk, GradedAlgHom.coe_toAlgHom,
    GradedAlgHom.comp_apply]

/-- Each simple generator is primitive for the coproduct. -/
@[simp]
theorem halfComul_generator (i : I) :
    halfComul χ hχ ψ hψ (θ i) = tmul ℋ ℋ ψ (θ i) 1 + tmul ℋ ℋ ψ 1 (θ i) := by
  rw [← halfMk_ι, halfComul_halfMk, freeBraidedComul_ι, map_add, mapGraded_tmul, mapGraded_tmul]
  simp

/-- **The reversal turns the coproduct into the opposite one.** For the word reversal `σ` of the
half algebra, `r (σ x)` is the image of `r x` under `a ⊗ b ↦ σ b ⊗ σ a`. -/
theorem halfComul_halfReverse (x : H) :
    halfComul χ hχ ψ hψ (halfReverse χ hχ x) =
      flipMap (halfReverse χ hχ).toLinearMap (halfReverse χ hχ).toLinearMap
        (halfComul χ hχ ψ hψ x) := by
  have h := apply_eq_flipMap_of_adjoin_eq_top (Δ := (halfComul χ hχ ψ hψ).toAlgHom)
    (Δ' := (halfComul χ hχ ψ hψ).toAlgHom) (τ := (halfReverse χ hχ).toLinearMap)
    (fun m n => AddChar.apply_swap_of_single (fun i j => by rw [hψ, hψ, hχ]) n m)
    (by simp) (by simp) (fun _ _ hx => by simpa using hx) (adjoin_range_halfGenerator χ hχ) ?_ x
  · simpa only [LinearEquiv.coe_toLinearMap, GradedAlgHom.coe_toAlgHom] using h
  rintro _ ⟨i, rfl⟩
  simp [add_comm]

/-- The braided coproduct of a divided power of a simple generator, over a field `K`:
`r (θᵢ^(n)) = ∑ a + b = n, q^(a * b) • θᵢ^(a) ⊗ θᵢ^(b)` for the divided powers in `q`, if
`χ i i = q²` and `[n]_q! ≠ 0`. -/
theorem halfComul_quantumDividedPower {K : Type*} [Field K] (χ : I → I → K)
    (hχ : ∀ i j, χ i j = χ j i) (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) K))
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j) {i : I} {q : K}
    (hq : χ i i = q ^ 2) {n : ℕ} (hn : quantumFactorial q n ≠ 0) :
    halfComul χ hχ ψ hψ (quantumDividedPower q (halfGenerator χ hχ i) n) =
      ∑ p ∈ Finset.antidiagonal n, q ^ (p.1 * p.2) •
        tmul (halfGradedPiece χ hχ) (halfGradedPiece χ hχ) ψ
          (quantumDividedPower q (halfGenerator χ hχ i) p.1)
          (quantumDividedPower q (halfGenerator χ hχ i) p.2) := by
  rw [map_quantumDividedPower, halfComul_generator]
  exact quantumDividedPower_tmul_one_add_one_tmul _ _ _
    (halfGenerator_mem_halfGradedPiece χ hχ i) (halfGenerator_mem_halfGradedPiece χ hχ i)
    ((hψ i i).trans hq) hn

/-- The two iterates of the coproduct agree after reassociating the braided tensor factors. -/
theorem halfComul_coassoc :
    ((assocGraded ℋ ℋ ℋ ψ).comp (mapGraded ψ (halfComul χ hχ ψ hψ) (.id R ℋ))).comp
        (halfComul χ hχ ψ hψ) =
      (mapGraded ψ (.id R ℋ) (halfComul χ hχ ψ hψ)).comp (halfComul χ hχ ψ hψ) :=
  coassoc_of_primitive (adjoin_range_halfGenerator χ hχ) (halfComul_generator χ hχ ψ hψ)

/-- The augmentation on the left tensor factor is a left counit for the coproduct. -/
@[simp]
theorem augmentLeft_comp_halfComul :
    (augmentLeft ℋ ℋ ψ (halfAugmentation χ hχ)
        (fun _ _ hν hx => halfAugmentation_eq_zero_of_mem χ hχ hν hx)).comp
        (halfComul χ hχ ψ hψ).toAlgHom = AlgHom.id R H :=
  augmentLeft_comp_eq_id_of_primitive (adjoin_range_halfGenerator χ hχ)
    (halfComul_generator χ hχ ψ hψ)
    (fun _ _ hν hx => halfAugmentation_eq_zero_of_mem χ hχ hν hx) (by simp)

/-- The augmentation on the right tensor factor is a right counit for the coproduct. -/
@[simp]
theorem augmentRight_comp_halfComul :
    (augmentRight ℋ ℋ ψ (halfAugmentation χ hχ)
        (fun _ _ hν hx => halfAugmentation_eq_zero_of_mem χ hχ hν hx)).comp
        (halfComul χ hχ ψ hψ).toAlgHom = AlgHom.id R H :=
  augmentRight_comp_eq_id_of_primitive (adjoin_range_halfGenerator χ hχ)
    (halfComul_generator χ hχ ψ hψ)
    (fun _ _ hν hx => halfAugmentation_eq_zero_of_mem χ hχ hν hx) (by simp)

local notation "hε" => fun _ _ hν hx => halfAugmentation_eq_zero_of_mem χ hχ hν hx

/-- The coalgebra underlying the braided coproduct of Lusztig's half, with counit the
augmentation. -/
@[instance_reducible]
def halfCoalgebra : Coalgebra R H :=
  coalgebraOfCoassoc (halfComul χ hχ ψ hψ) (halfAugmentation χ hχ) hε
    (halfComul_coassoc χ hχ ψ hψ) (augmentLeft_comp_halfComul χ hχ ψ hψ)
    (augmentRight_comp_halfComul χ hχ ψ hψ)

/-- The underlying comultiplication is obtained by forgetting the twist on the tensor square. -/
theorem halfCoalgebra_comul (x : H) :
    let := halfCoalgebra χ hχ ψ hψ
    Coalgebra.comul (R := R) x = (halfComul χ hχ ψ hψ x).toTensorProduct :=
  coalgebraOfCoassoc_comul _ _ _ _ _ _ x

/-- The counit of the coalgebra is the augmentation. -/
@[simp]
theorem halfCoalgebra_counit (x : H) :
    let := halfCoalgebra χ hχ ψ hψ
    Coalgebra.counit (R := R) x = halfAugmentation χ hχ x :=
  coalgebraOfCoassoc_counit _ _ _ _ _ _ x

end Coproduct

section Antipode

variable {R I : Type*} [CommRing R] [DecidableEq I]
variable (χ : I → I → Rˣ) (hχ : ∀ i j, χ i j = χ j i)
variable (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)

local notation "χ₊" => fun i j => (χ i j : R)
local notation "symm₊" => fun i j => congrArg ((↑) : Rˣ → R) (hχ i j)
local notation "H" => Half χ₊ symm₊
local notation "ℋ" => halfGradedPiece χ₊ symm₊
local notation "S" => halfBraidedReverse χ hχ
local notation "ε" => halfAugmentation χ₊ symm₊
local notation "deg" => fun i : I => Finsupp.single i (1 : ℕ)

include hψ in
/-- On homogeneous elements of the half algebra, the braided reversal is antimultiplicative
with the bicharacter of the two multidegrees. -/
theorem halfBraidedReverse_mul_of_mem_halfGradedPiece {m n : I →₀ ℕ} {x y : H}
    (hx : x ∈ ℋ m) (hy : y ∈ ℋ n) : S (x * y) = ψ m n • (S y * S x) := by
  rw [halfGradedPiece_eq_wordSpan] at hx hy
  exact halfBraidedReverse_mul_of_mem_wordSpan χ hχ deg ψ hψ hx hy

variable [Module.Projective R (Half (fun i j => (χ i j : R)) fun i j => congrArg _ (hχ i j))]

/-- Multiplication after applying the braided antipode to the first coproduct factor is the
counit followed by the unit. -/
theorem halfBraidedReverse_rTensor_comul (x : H) :
    let := halfCoalgebra χ₊ symm₊ ψ hψ
    TensorProduct.lift (LinearMap.mul R H)
        ((S).toLinearMap.rTensor H (Coalgebra.comul (R := R) x)) = ε x • (1 : H) := by
  simp only [halfCoalgebra_comul]
  exact lift_mul_rTensor_toTensorProduct_of_primitive
    (halfGenerator_mem_halfGradedPiece χ₊ symm₊) (halfBraidedReverse_generator χ hχ)
    (fun _ _ _ _ => halfBraidedReverse_mul_of_mem_halfGradedPiece χ hχ ψ hψ)
    (adjoin_range_halfGenerator χ₊ symm₊) (halfComul_generator χ₊ symm₊ ψ hψ)
    (halfBraidedReverse_one χ hχ) (halfAugmentation_generator χ₊ symm₊) x

/-- Multiplication after applying the braided antipode to the second coproduct factor is the
counit followed by the unit. -/
theorem halfBraidedReverse_lTensor_comul (x : H) :
    let := halfCoalgebra χ₊ symm₊ ψ hψ
    TensorProduct.lift (LinearMap.mul R H)
        ((S).toLinearMap.lTensor H (Coalgebra.comul (R := R) x)) = ε x • (1 : H) := by
  simp only [halfCoalgebra_comul]
  exact lift_mul_lTensor_toTensorProduct_of_primitive
    (halfGenerator_mem_halfGradedPiece χ₊ symm₊) (halfBraidedReverse_generator χ hχ)
    (fun _ _ _ _ => halfBraidedReverse_mul_of_mem_halfGradedPiece χ hχ ψ hψ)
    (adjoin_range_halfGenerator χ₊ symm₊) (halfComul_generator χ₊ symm₊ ψ hψ)
    (halfBraidedReverse_one χ hχ) (halfAugmentation_generator χ₊ symm₊) x

end Antipode

end TauCeti
