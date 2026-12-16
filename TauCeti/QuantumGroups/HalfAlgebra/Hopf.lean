/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Antipode
public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct
public import TauCeti.QuantumGroups.HalfAlgebra.Grading

import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Primitive

/-!
# The braided bialgebra structure of Lusztig's half

Let `ψ` be a bicharacter on multidegrees whose values on pairs of simple degrees are the
symmetric generator braiding `χ`. When the half algebra `f` is projective over the base ring,
for instance over a field, the radical of Lusztig's form is a coideal for the free braided
coproduct. The free coproduct therefore descends to a graded algebra map
`r : f → f ⊗_ψ f` into the braided tensor square, sending each generator to the sum of its two
tensor inclusions. It is coassociative, and the augmentation is a counit on both sides, so `f`
is a coalgebra over the base ring.

For a symmetric matrix of braiding units, the signed braided reversal `S` satisfies both
convolution identities `m ∘ (S ⊗ id) ∘ r = η ∘ ε` and `m ∘ (id ⊗ S) ∘ r = η ∘ ε`, so it is
the braided antipode of `f`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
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
  rw [halfComul, GradedAlgHom.coe_ofAdjoinRangeEqTop, halfLift_halfMk]
  rfl

/-- Each simple generator is primitive for the coproduct. -/
@[simp]
theorem halfComul_generator (i : I) :
    halfComul χ hχ ψ hψ (θ i) = tmul ℋ ℋ ψ (θ i) 1 + tmul ℋ ℋ ψ 1 (θ i) := by
  rw [← halfMk_ι, halfComul_halfMk, freeBraidedComul_ι, map_add, mapGraded_tmul, mapGraded_tmul]
  simp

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

local notation "C" => halfComul χ hχ ψ hψ
local notation "Δ" =>
  LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm (ofLinearEquiv ℋ ℋ ψ)))
    (AlgHom.toLinearMap (GradedAlgHom.toAlgHom C))
local notation "ε" => halfAugmentation χ hχ

private theorem halfCoalgebra_coassoc (x : H) :
    TensorProduct.assoc R H H H ((Δ).rTensor H (Δ x)) = (Δ).lTensor H (Δ x) := by
  simpa only [ofLinearEquiv_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom] using
    coassoc_toTensorProduct_of_coassoc (halfComul_coassoc χ hχ ψ hψ) x

private theorem halfCoalgebra_counit_left (x : H) :
    TensorProduct.lid R H ((ε).toLinearMap.rTensor H (Δ x)) = x := by
  let f := augmentLeft ℋ ℋ ψ ε (fun _ _ hν hx => halfAugmentation_eq_zero_of_mem χ hχ hν hx)
  have he (z : BraidedTensorProduct R ℋ ℋ ψ) :
      TensorProduct.lid R H ((ε).toLinearMap.rTensor H z.toTensorProduct) = f z := by
    induction z using BraidedTensorProduct.inductionOn with
    | tmul a b => simp [f]
    | add z w hz hw => simp [hz, hw]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ofLinearEquiv_symm_apply, he]
  exact DFunLike.congr_fun (augmentLeft_comp_halfComul χ hχ ψ hψ) x

private theorem halfCoalgebra_counit_right (x : H) :
    TensorProduct.rid R H ((ε).toLinearMap.lTensor H (Δ x)) = x := by
  let f := augmentRight ℋ ℋ ψ ε (fun _ _ hν hx => halfAugmentation_eq_zero_of_mem χ hχ hν hx)
  have he (z : BraidedTensorProduct R ℋ ℋ ψ) :
      TensorProduct.rid R H ((ε).toLinearMap.lTensor H z.toTensorProduct) = f z := by
    induction z using BraidedTensorProduct.inductionOn with
    | tmul a b => simp [f]
    | add z w hz hw => simp [hz, hw]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ofLinearEquiv_symm_apply, he]
  exact DFunLike.congr_fun (augmentRight_comp_halfComul χ hχ ψ hψ) x

/-- The coalgebra underlying the braided coproduct of Lusztig's half, with counit the
augmentation. -/
@[instance_reducible]
def halfCoalgebra : Coalgebra R H where
  comul := Δ
  counit := (ε).toLinearMap
  coassoc := LinearMap.ext (halfCoalgebra_coassoc χ hχ ψ hψ)
  rTensor_counit_comp_comul := LinearMap.ext fun x => (TensorProduct.lid R H).injective <| by
    simpa using halfCoalgebra_counit_left χ hχ ψ hψ x
  lTensor_counit_comp_comul := LinearMap.ext fun x => (TensorProduct.rid R H).injective <| by
    simpa using halfCoalgebra_counit_right χ hχ ψ hψ x

/-- The underlying comultiplication is obtained by forgetting the twist on the tensor square. -/
theorem halfCoalgebra_comul (x : H) :
    let := halfCoalgebra χ hχ ψ hψ
    Coalgebra.comul (R := R) x = (C x).toTensorProduct :=
  ofLinearEquiv_symm_apply ℋ ℋ ψ (C x)

/-- The counit of the coalgebra is the augmentation. -/
@[simp]
theorem halfCoalgebra_counit (x : H) :
    let := halfCoalgebra χ hχ ψ hψ
    Coalgebra.counit (R := R) x = ε x := (rfl)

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
local notation "θ" => halfGenerator χ₊ symm₊
local notation "S" => halfBraidedReverse χ hχ
local notation "ε" => halfAugmentation χ₊ symm₊
local notation "deg" => fun i : I => Finsupp.single i (1 : ℕ)

local notation "C" => halfComul χ₊ symm₊ ψ hψ

include hψ in
private theorem halfBraidedReverse_mul_of_mem {m n : I →₀ ℕ} {x y : H} (hx : x ∈ ℋ m)
    (hy : y ∈ ℋ n) : S (x * y) = ψ m n • (S y * S x) := by
  rw [halfGradedPiece_eq_wordSpan] at hx hy
  exact halfBraidedReverse_mul_of_mem_wordSpan χ hχ deg ψ hψ hx hy

include hψ in
private theorem halfBraidedReverse_mul_generator_left (i : I)
    (z : BraidedTensorProduct R ℋ ℋ ψ) :
    TensorProduct.lift (LinearMap.mul R H) ((S).toLinearMap.rTensor H
      (((tmul ℋ ℋ ψ (θ i) 1 + tmul ℋ ℋ ψ 1 (θ i)) * z).toTensorProduct)) = 0 := by
  induction z using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn ℋ with
    | zero => simp
    | add a a' ha ha' => simp [add_tmul, mul_add, ha, ha']
    | @homogeneous μ a =>
      have hi := halfGenerator_mem_halfGradedPiece χ₊ symm₊ i
      rw [add_mul, tmul_mul_tmul_of_mem ℋ ℋ ψ _ (SetLike.one_mem_graded ℋ) a.property,
        tmul_mul_tmul_of_mem ℋ ℋ ψ _ hi a.property]
      simp [halfBraidedReverse_mul_of_mem χ hχ ψ hψ hi a.property, mul_assoc]
  | add z w hz hw => simp [mul_add, hz, hw]

include hψ in
private theorem halfBraidedReverse_mul_generator_right (i : I)
    (z : BraidedTensorProduct R ℋ ℋ ψ) :
    TensorProduct.lift (LinearMap.mul R H) ((S).toLinearMap.lTensor H
      ((z * (tmul ℋ ℋ ψ (θ i) 1 + tmul ℋ ℋ ψ 1 (θ i))).toTensorProduct)) = 0 := by
  induction z using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    induction b using DirectSum.Decomposition.inductionOn ℋ with
    | zero => simp
    | add b b' hb hb' => simp [tmul_add, add_mul, hb, hb']
    | @homogeneous μ b =>
      have hi := halfGenerator_mem_halfGradedPiece χ₊ symm₊ i
      rw [mul_add, tmul_mul_tmul_of_mem ℋ ℋ ψ _ b.property hi,
        tmul_mul_tmul_of_mem ℋ ℋ ψ _ b.property (SetLike.one_mem_graded ℋ)]
      simp [halfBraidedReverse_mul_of_mem χ hχ ψ hψ b.property hi, mul_assoc]
  | add z w hz hw => simp [add_mul, hz, hw]

variable [Module.Projective R (Half (fun i j => (χ i j : R)) fun i j => congrArg _ (hχ i j))]

/-- Multiplication after applying the braided antipode to the first coproduct factor is the
counit followed by the unit. -/
theorem halfBraidedReverse_rTensor_comul (x : H) :
    let := halfCoalgebra χ₊ symm₊ ψ hψ
    TensorProduct.lift (LinearMap.mul R H)
        ((S).toLinearMap.rTensor H (Coalgebra.comul (R := R) x)) = ε x • (1 : H) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ₊ symm₊ x
  simp only [halfCoalgebra_comul]
  induction x using FreeAlgebra.induction_ι_mul with
  | one =>
    simp only [map_one, toTensorProduct_one_eq_tmul, LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap, halfBraidedReverse_one, TensorProduct.lift.tmul, one_smul]
    exact one_mul (1 : H)
  | smul a x hx => simp only [map_smul, toTensorProduct_smul, hx, smul_smul, smul_eq_mul]
  | add x y hx hy => simp only [map_add, toTensorProduct_add, hx, hy, add_smul]
  | ι_mul i x _ =>
    simpa using halfBraidedReverse_mul_generator_left χ hχ ψ hψ i (C (halfMk χ₊ symm₊ x))

/-- Multiplication after applying the braided antipode to the second coproduct factor is the
counit followed by the unit. -/
theorem halfBraidedReverse_lTensor_comul (x : H) :
    let := halfCoalgebra χ₊ symm₊ ψ hψ
    TensorProduct.lift (LinearMap.mul R H)
        ((S).toLinearMap.lTensor H (Coalgebra.comul (R := R) x)) = ε x • (1 : H) := by
  simp only [halfCoalgebra_comul]
  have hword (w : List I) :
      TensorProduct.lift (LinearMap.mul R H) ((S).toLinearMap.lTensor H
        ((C ((w.map θ).prod)).toTensorProduct)) = ε ((w.map θ).prod) • (1 : H) := by
    rcases w.eq_nil_or_concat' with rfl | ⟨w, i, rfl⟩
    · simp only [List.map_nil, List.prod_nil, map_one, toTensorProduct_one_eq_tmul,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, halfBraidedReverse_one,
        TensorProduct.lift.tmul, one_smul]
      exact one_mul (1 : H)
    · simpa using halfBraidedReverse_mul_generator_right χ hχ ψ hψ i (C ((w.map θ).prod))
  induction x using DirectSum.Decomposition.inductionOn ℋ with
  | zero => simp
  | add x y hx hy => simp only [map_add, toTensorProduct_add, hx, hy, add_smul]
  | @homogeneous μ x =>
    obtain ⟨x, hx⟩ := x
    dsimp only
    rw [halfGradedPiece_eq_wordSpan] at hx
    induction hx using GradedAlgebra.wordSpan_induction with
    | word w _ => exact hword w
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, toTensorProduct_add, hx, hy, add_smul]
    | smul a x _ hx => simp only [map_smul, toTensorProduct_smul, hx, smul_smul, smul_eq_mul]

end Antipode

end TauCeti
