/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.CanonicalElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.InverseHalves
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.TensorPositivePiece
import TauCeti.Algebra.OreExtension.TensorProduct
import TauCeti.Data.Finsupp.Antidiagonal
import TauCeti.QuantumGroups.HalfAlgebra.Braiding
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Separation
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.SecondFactor

/-!
# The quasi-R-matrix

Let `U = QuantizedEnvelopingAlgebra D q` over a field, with `q ≠ 0` and no `qᵢ² = 1`. For a degree
`ν = ∑ nᵢ αᵢ` this file defines the components in `U⁻_(-ν) ⊗ U⁺_ν` of two families, whose sums over
`ν` are inverse to each other (`sum_lusztigQuasiRComponent_mul_quasiRComponent`, proved in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Inverse`).

* `Θ^L_ν`, the component of Lusztig's quasi-R-matrix, with
  `Θ^L_(αᵢ) = -(qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ`. It is the image of the canonical element of Lusztig's form for
  the braiding of `D`, with generator norms `-(qᵢ - qᵢ⁻¹)⁻¹`.
* `Θ_ν`, with `Θ_(αᵢ) = (qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ`. It is the image of the canonical element for the
  inverse braiding, with generator norms `(qᵢ - qᵢ⁻¹)⁻¹`. This is the normalization used for the
  braiding of modules.

The sums are infinite in general, so their properties are stated degree by degree in the second
factor. Let `Δ'` be given on generators by `Δ'(Eᵢ) = Eᵢ ⊗ 1 + Kᵢ⁻¹ ⊗ Eᵢ`,
`Δ'(Fᵢ) = Fᵢ ⊗ Kᵢ + 1 ⊗ Fᵢ` and `Δ'(K_y) = K_y ⊗ K_y`. We prove `Δ(u) Θ^L = Θ^L Δ'(u)` and
`Θ Δ(u) = Δ'(u) Θ` for each generator `u`, and the formulas for `(1 ⊗ Δ) Θ` and `(Δ ⊗ 1) Θ` used for
the hexagon identities of the braiding built from `Θ`. The Cartan datum is arbitrary.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiRComponent`: the component `Θ^L_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent`: the component `Θ_ν`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiRComponent_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiRComponent_single`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_single`: the components of degree `0` and
  `αᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiRComponent_mem_range`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_mem_range`: they lie in `U_(-ν) ⊗ U_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiRComponent_mem_range_negativeHalf_positiveHalf`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_mem_range_negativeHalf_positiveHalf`,
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiRComponent_mem_tensorHalfPiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_mem_tensorHalfPiece`: they lie in
  `U⁻_(-ν) ⊗ U⁺_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiRComponent_mem_tensorPositivePiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_mem_tensorPositivePiece`: they lie in
  `U ⊗ U⁺_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.e_tmul_one_mul_lusztigQuasiRComponent_add_single_add`,
  `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_f_mul_lusztigQuasiRComponent_add_single_add`,
  `TauCeti.QuantizedEnvelopingAlgebra.commute_k_tmul_k_lusztigQuasiRComponent`: the identity
  `Δ(u) Θ^L = Θ^L Δ'(u)` for `u = Eᵢ, Fᵢ, K_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_add_single_mul_e_tmul_one_add`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_add_single_mul_one_tmul_f_add`,
  `TauCeti.QuantizedEnvelopingAlgebra.commute_k_tmul_k_quasiRComponent`: the identity
  `Θ Δ(u) = Δ'(u) Θ` for `u = Eᵢ, Fᵢ, K_y`.
* The degrees in which `αᵢ` does not occur are treated by
  `TauCeti.QuantizedEnvelopingAlgebra.commute_e_tmul_one_lusztigQuasiRComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.commute_one_tmul_f_lusztigQuasiRComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.commute_e_tmul_one_quasiRComponent` and
  `TauCeti.QuantizedEnvelopingAlgebra.commute_one_tmul_f_quasiRComponent`.
* `TauCeti.QuantizedEnvelopingAlgebra.lTensor_comul_quasiRComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.rTensor_comul_quasiRComponent`: the coproduct formulas.

## Implementation notes

All four intertwining identities are instances of `map_halfCanonicalElement_mul` below, about the
image of a canonical element under two algebra maps `f → A`. It needs only the commutator of an
element of `A` with the image of the first map, in terms of the skew derivatives.

Let `f` be the half algebra for the inverse braiding, with generators `θᵢ`, and let `V` be a
`K`-algebra. An element of `f ⊗ V` is zero if the augmentation and every skew derivative `Lᵢ`,
applied to its first factor, give zero. Write `Θ_ν` also for the canonical element in `f ⊗ f` whose
image is `Θ_ν`. Then `(Lᵢ ⊗ 1) Θ_ν = (qᵢ - qᵢ⁻¹) (1 ⊗ θᵢ) Θ_(ν - αᵢ)` if `αᵢ` occurs in `ν`, and
`(Lᵢ ⊗ 1) Θ_ν = 0` otherwise. The two coproduct formulas therefore follow by induction on `ν`, by
comparing the skew derivatives of the two sides (`place_eq_sum`). The coproduct of the half algebra
is not used.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 4.
-/

public section

open Finset TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

/-! ### Images of canonical elements -/

section Canonical

variable {ι K : Type*} [Field K] [DecidableEq ι] {χ : ι → ι → K} {hχ : ∀ i j, χ i j = χ j i}
  {n : ι → K} (hn : ∀ i, IsUnit (n i)) {A : Type*} [Ring A] [Algebra K A]
  (a b : Half χ hχ →ₐ[K] A)

local notation "Θ₀" => halfCanonicalElement χ hχ n hn
local notation "L₀" => halfRemove χ hχ
local notation "R₀" => halfRemoveRight χ hχ

/-- `map_halfCanonicalElement_mem_range` for two algebra maps. -/
private theorem algHom_map_halfCanonicalElement_mem_range {ν : ι →₀ ℕ} {S T : Submodule K A}
    (ha : ∀ z ∈ halfGradedPiece χ hχ ν, a z ∈ S) (hb : ∀ z ∈ halfGradedPiece χ hχ ν, b z ∈ T) :
    Algebra.TensorProduct.map a b (Θ₀ ν) ∈
      LinearMap.range (TensorProduct.map S.subtype T.subtype) := by
  rw [← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq]
  exact map_halfCanonicalElement_mem_range hn _ _
    (by simpa only [AlgHom.toLinearMap_apply] using ha)
    (by simpa only [AlgHom.toLinearMap_apply] using hb)

variable {a} {i : ι} {x y y' : A}

private theorem tmul_one_mul_map
    (h : ∀ z, x * a z = a z * x - n i • (y * a (L₀ i z) - a (R₀ i z) * y'))
    (t : Half χ hχ ⊗[K] Half χ hχ) :
    (x ⊗ₜ[K] 1) * Algebra.TensorProduct.map a b t =
      Algebra.TensorProduct.map a b t * (x ⊗ₜ[K] 1) -
        ((y ⊗ₜ[K] 1) * Algebra.TensorProduct.map a b (n i • (L₀ i).toLinearMap.rTensor _ t) -
          Algebra.TensorProduct.map a b (n i • (R₀ i).rTensor _ t) * (y' ⊗ₜ[K] 1)) := by
  induction t with
  | add s t hs ht => simp only [mul_add, add_mul, map_add, hs, ht, smul_add]; abel
  | tmul u w =>
    simp only [LinearMap.rTensor_tmul, SigmaDerivation.coe_toLinearMap, map_smul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h,
      TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', smul_mul_assoc, mul_smul_comm, smul_sub]

/-- **The intertwining identity.** If the commutators of `x` with the image of `a` are given by the
skew derivatives and `y`, `y'`, then the images `Θ_ν` of the canonical elements satisfy
`Θ_(ν + αᵢ) (x ⊗ 1) + Θ_ν (y' ⊗ b(θᵢ)) = (x ⊗ 1) Θ_(ν + αᵢ) + (y ⊗ b(θᵢ)) Θ_ν`. -/
private theorem map_halfCanonicalElement_mul
    (h : ∀ z, x * a z = a z * x - n i • (y * a (L₀ i z) - a (R₀ i z) * y')) (ν : ι →₀ ℕ) :
    Algebra.TensorProduct.map a b (Θ₀ (ν + Finsupp.single i 1)) * (x ⊗ₜ[K] 1) +
        Algebra.TensorProduct.map a b (Θ₀ ν) * (y' ⊗ₜ[K] b (halfGenerator χ hχ i)) =
      (x ⊗ₜ[K] 1) * Algebra.TensorProduct.map a b (Θ₀ (ν + Finsupp.single i 1)) +
        (y ⊗ₜ[K] b (halfGenerator χ hχ i)) * Algebra.TensorProduct.map a b (Θ₀ ν) := by
  rw [tmul_one_mul_map b h, rTensor_halfRemove_halfCanonicalElement,
    rTensor_halfRemoveRight_halfCanonicalElement, Algebra.TensorProduct.map_lTensor_mulLeft,
    Algebra.TensorProduct.map_lTensor_mulRight,
    mul_assoc _ _ (y' ⊗ₜ[K] (1 : A)), ← mul_assoc (y ⊗ₜ[K] (1 : A))]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

private theorem commute_map_halfCanonicalElement
    (h : ∀ z, x * a z = a z * x - n i • (y * a (L₀ i z) - a (R₀ i z) * y')) {ν : ι →₀ ℕ}
    (hν : ν i = 0) : Commute (x ⊗ₜ[K] 1) (Algebra.TensorProduct.map a b (Θ₀ ν)) := by
  simpa [Commute, SemiconjBy, hν] using tmul_one_mul_map b h (Θ₀ ν)

/-- The canonical element is symmetric, so exchanging the two maps exchanges the two factors. -/
private theorem comm_map_halfCanonicalElement {A' : Type*} [Ring A'] [Algebra K A']
    (a : Half χ hχ →ₐ[K] A) (b : Half χ hχ →ₐ[K] A') (ν : ι →₀ ℕ) :
    Algebra.TensorProduct.comm K A A' (Algebra.TensorProduct.map a b (Θ₀ ν)) =
      Algebra.TensorProduct.map b a (Θ₀ ν) := by
  rw [Algebra.TensorProduct.comm_comp_map_apply, ← AlgEquiv.toLinearEquiv_apply,
    Algebra.TensorProduct.comm_toLinearEquiv, comm_halfCanonicalElement]

/-- `map_halfCanonicalElement_mul` for the second factor. -/
private theorem map_halfCanonicalElement_mul_snd {b : Half χ hχ →ₐ[K] A}
    (h : ∀ z, x * b z = b z * x - n i • (y * b (L₀ i z) - b (R₀ i z) * y')) (ν : ι →₀ ℕ) :
    Algebra.TensorProduct.map a b (Θ₀ (ν + Finsupp.single i 1)) * (1 ⊗ₜ[K] x) +
        Algebra.TensorProduct.map a b (Θ₀ ν) * (a (halfGenerator χ hχ i) ⊗ₜ[K] y') =
      (1 ⊗ₜ[K] x) * Algebra.TensorProduct.map a b (Θ₀ (ν + Finsupp.single i 1)) +
        (a (halfGenerator χ hχ i) ⊗ₜ[K] y) * Algebra.TensorProduct.map a b (Θ₀ ν) := by
  simpa [comm_map_halfCanonicalElement] using
    congrArg (Algebra.TensorProduct.comm K A A) (map_halfCanonicalElement_mul hn a h ν)

private theorem commute_map_halfCanonicalElement_snd {b : Half χ hχ →ₐ[K] A}
    (h : ∀ z, x * b z = b z * x - n i • (y * b (L₀ i z) - b (R₀ i z) * y')) {ν : ι →₀ ℕ}
    (hν : ν i = 0) : Commute (1 ⊗ₜ[K] x) (Algebra.TensorProduct.map a b (Θ₀ ν)) := by
  simpa [Commute, SemiconjBy, comm_map_halfCanonicalElement] using
    congrArg (Algebra.TensorProduct.comm K A A) (commute_map_halfCanonicalElement hn a h hν).eq

end Canonical

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "H" => Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "θ" => halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "L" => halfRemove (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "σ" i => halfScale (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
  (cartanBraiding D q⁻¹ i)
local notation "aug" => halfAugmentation (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "c" i => (q ^ CartanDatum.symmetrizer D i - (q ^ CartanDatum.symmetrizer D i)⁻¹)⁻¹

/-! ### Lusztig's normalization -/

/-- The component `Θ^L_ν ∈ U⁻_(-ν) ⊗ U⁺_ν` of **Lusztig's quasi-R-matrix** `Θ^L`, normalized by
`Θ^L_(αᵢ) = -(qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ` and `Δ(u) Θ^L = Θ^L Δ'(u)`. It is the image of the canonical
element of the form for the braiding of `D` with generator norms `-(qᵢ - qᵢ⁻¹)⁻¹`. -/
noncomputable def lusztigQuasiRComponent (ν : ι →₀ ℕ) : U ⊗[K] U :=
  Algebra.TensorProduct.map (negativeHalf D q) (positiveHalf D q)
    (halfCanonicalElement (cartanBraiding D q) (cartanBraiding_symm D q) (fun i => -(c i))
      (fun i => (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 i).neg) ν)

/-- `Θ^L_ν` is the image of the canonical element of the form for the braiding of `D` with generator
norms `-(qᵢ - qᵢ⁻¹)⁻¹`, which are units by `isUnit_inv_pow_symmetrizer_sub_inv`. -/
theorem lusztigQuasiRComponent_def (hc : ∀ i, IsUnit (-(c i))) (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν = Algebra.TensorProduct.map (negativeHalf D q)
      (positiveHalf D q) (halfCanonicalElement (cartanBraiding D q) (cartanBraiding_symm D q)
        (fun i => -(c i)) hc ν) := (rfl)

/-- In degree zero, `Θ^L_0 = 1 ⊗ 1`. -/
@[simp]
theorem lusztigQuasiRComponent_zero : lusztigQuasiRComponent hq hq2 0 = 1 := by
  rw [lusztigQuasiRComponent, halfCanonicalElement_zero, ← Algebra.TensorProduct.one_def, map_one]

/-- `Θ^L_(αᵢ) = -(qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ`. -/
@[simp]
theorem lusztigQuasiRComponent_single (i : ι) :
    lusztigQuasiRComponent hq hq2 (Finsupp.single i 1) =
      -(q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) • (f D q i ⊗ₜ[K] e D q i) := by
  rw [lusztigQuasiRComponent, halfCanonicalElement_single, map_smul, inv_neg, inv_inv]
  simp

/-- `Θ^L_ν` lies in the tensor product of the pieces of degree `-ν` and `ν`. -/
theorem lusztigQuasiRComponent_mem_range (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν ∈ LinearMap.range (TensorProduct.map
      (gradedPiece D q (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype
      (gradedPiece D q (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype) :=
  algHom_map_halfCanonicalElement_mem_range _ _ _ (fun _ hz => negativeHalf_mem_gradedPiece hz)
    fun _ hz => positiveHalf_mem_gradedPiece hz

/-- `Θ^L_ν ∈ U⁻_(-ν) ⊗ U⁺_ν`, where `U⁻_(-ν)` and `U⁺_ν` are the images of the elements of degree
`ν` of the half algebra in the two halves of `U`. -/
theorem lusztigQuasiRComponent_mem_range_negativeHalf_positiveHalf (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν ∈ LinearMap.range (TensorProduct.map
      ((halfGradedPiece _ (cartanBraiding_symm D q) ν).map
        (negativeHalf D q).toLinearMap).subtype
      ((halfGradedPiece _ (cartanBraiding_symm D q) ν).map
        (positiveHalf D q).toLinearMap).subtype) :=
  algHom_map_halfCanonicalElement_mem_range _ _ _
    (fun z hz => Submodule.mem_map.2 ⟨z, hz, AlgHom.toLinearMap_apply _ _⟩)
    fun z hz => Submodule.mem_map.2 ⟨z, hz, AlgHom.toLinearMap_apply _ _⟩

/-- `Θ^L_ν ∈ U⁻_(-ν) ⊗ U⁺_ν`, as a member of `tensorHalfPiece`. -/
theorem lusztigQuasiRComponent_mem_tensorHalfPiece (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν ∈ tensorHalfPiece D q ν := by
  rw [tensorHalfPiece_eq_map₂, ← TensorProduct.range_mapIncl]
  exact lusztigQuasiRComponent_mem_range_negativeHalf_positiveHalf hq hq2 ν

/-- `Θ^L_ν ∈ U ⊗ U⁺_ν`, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem lusztigQuasiRComponent_mem_tensorPositivePiece (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν ∈ tensorPositivePiece D q ν :=
  mem_tensorPositivePiece_of_mem_range
    (lusztigQuasiRComponent_mem_range_negativeHalf_positiveHalf hq hq2 ν)

private theorem e_mul_negativeHalf (i : ι)
    (z : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    e D q i * negativeHalf D q z = negativeHalf D q z * e D q i -
      (-(c i)) • (simpleK D q i * negativeHalf D q (halfRemove _ (cartanBraiding_symm D q) i z) -
        negativeHalf D q (halfRemoveRight _ (cartanBraiding_symm D q) i z) *
          simpleKInv D q i) := by
  rw [neg_smul, sub_neg_eq_add, ← e_mul_negativeHalf_sub_negativeHalf_mul_e, add_sub_cancel]

private theorem f_mul_positiveHalf (i : ι)
    (z : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    f D q i * positiveHalf D q z = positiveHalf D q z * f D q i -
      (-(c i)) • (simpleKInv D q i * positiveHalf D q (halfRemove _ (cartanBraiding_symm D q) i z) -
        positiveHalf D q (halfRemoveRight _ (cartanBraiding_symm D q) i z) * simpleK D q i) := by
  rw [neg_smul, ← smul_neg, neg_sub, ← positiveHalf_mul_f_sub_f_mul_positiveHalf, sub_sub_cancel]

/-- **`Δ(Eᵢ) Θ^L = Θ^L Δ'(Eᵢ)`**, in degree `ν + αᵢ` of the second factor. -/
theorem e_tmul_one_mul_lusztigQuasiRComponent_add_single_add (ν : ι →₀ ℕ) (i : ι) :
    (e D q i ⊗ₜ[K] 1) * lusztigQuasiRComponent hq hq2 (ν + Finsupp.single i 1) +
        (simpleK D q i ⊗ₜ[K] e D q i) * lusztigQuasiRComponent hq hq2 ν =
      lusztigQuasiRComponent hq hq2 (ν + Finsupp.single i 1) * (e D q i ⊗ₜ[K] 1) +
        lusztigQuasiRComponent hq hq2 ν * (simpleKInv D q i ⊗ₜ[K] e D q i) := by
  simpa only [lusztigQuasiRComponent, positiveHalf_generator] using
    (map_halfCanonicalElement_mul
      (fun i => (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 i).neg) (positiveHalf D q)
      (e_mul_negativeHalf i) ν).symm

/-- `Θ^L_ν` commutes with `Eᵢ ⊗ 1` if `αᵢ` does not occur in `ν`. -/
theorem commute_e_tmul_one_lusztigQuasiRComponent {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0) :
    Commute (e D q i ⊗ₜ[K] 1) (lusztigQuasiRComponent hq hq2 ν) :=
  commute_map_halfCanonicalElement _ _ (e_mul_negativeHalf i) hν

/-- **`Δ(Fᵢ) Θ^L = Θ^L Δ'(Fᵢ)`**, in degree `ν` of the second factor. -/
theorem one_tmul_f_mul_lusztigQuasiRComponent_add_single_add (ν : ι →₀ ℕ) (i : ι) :
    (1 ⊗ₜ[K] f D q i) * lusztigQuasiRComponent hq hq2 (ν + Finsupp.single i 1) +
        (f D q i ⊗ₜ[K] simpleKInv D q i) * lusztigQuasiRComponent hq hq2 ν =
      lusztigQuasiRComponent hq hq2 (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) +
        lusztigQuasiRComponent hq hq2 ν * (f D q i ⊗ₜ[K] simpleK D q i) := by
  simpa only [lusztigQuasiRComponent, negativeHalf_generator] using
    (map_halfCanonicalElement_mul_snd (a := negativeHalf D q)
      (fun i => (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 i).neg)
      (f_mul_positiveHalf i) ν).symm

/-- `Θ^L_ν` commutes with `1 ⊗ Fᵢ` if `αᵢ` does not occur in `ν`. -/
theorem commute_one_tmul_f_lusztigQuasiRComponent {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0) :
    Commute (1 ⊗ₜ[K] f D q i) (lusztigQuasiRComponent hq hq2 ν) :=
  commute_map_halfCanonicalElement_snd _ (f_mul_positiveHalf i) hν

include hq in
private theorem commute_k_of_mem {ν : ι →₀ ℕ} {x : U ⊗[K] U}
    (hx : x ∈ LinearMap.range (TensorProduct.map
      (gradedPiece D q (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype
      (gradedPiece D q (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype))
    (y : Y) : Commute (k D q y ⊗ₜ[K] k D q y) x := by
  obtain ⟨t, rfl⟩ := hx
  induction t with
  | add s t hs ht => rw [map_add]; exact hs.add_right ht
  | tmul a b =>
    simp only [Commute, SemiconjBy, TensorProduct.map_tmul, Submodule.subtype_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
    rw [k_mul_of_mem_gradedPiece y a.property, k_mul_of_mem_gradedPiece y b.property,
      TensorProduct.smul_tmul_smul, ← zpow_add₀ hq]
    simp

/-- `Θ^L_ν` commutes with the torus elements `K_y ⊗ K_y`. -/
theorem commute_k_tmul_k_lusztigQuasiRComponent (ν : ι →₀ ℕ) (y : Y) :
    Commute (k D q y ⊗ₜ[K] k D q y) (lusztigQuasiRComponent hq hq2 ν) :=
  commute_k_of_mem hq (lusztigQuasiRComponent_mem_range hq hq2 ν) y

/-! ### The inverse normalization -/

local notation "Θ₀" => halfCanonicalElement (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
  (fun i => c i) (isUnit_inv_pow_symmetrizer_sub_inv hq hq2)

/-- The component `Θ_ν ∈ U⁻_(-ν) ⊗ U⁺_ν` of the quasi-R-matrix `Θ` in the normalization
`Θ_(αᵢ) = (qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ` and `Θ Δ(u) = Δ'(u) Θ`. This is the convention for the inverse of
Lusztig's `Θ^L`, whose components are `lusztigQuasiRComponent`. It is the image of the canonical
element of the form for the inverse braiding with generator norms `(qᵢ - qᵢ⁻¹)⁻¹`. -/
noncomputable def quasiRComponent (ν : ι →₀ ℕ) : U ⊗[K] U :=
  Algebra.TensorProduct.map (negativeHalfInv D hq) (positiveHalfInv D hq) (Θ₀ ν)

/-- `Θ_ν` is the image of the canonical element of the form for the inverse braiding with generator
norms `(qᵢ - qᵢ⁻¹)⁻¹`, which are units by `isUnit_inv_pow_symmetrizer_sub_inv`. -/
theorem quasiRComponent_def (hc : ∀ i, IsUnit (c i)) (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν = Algebra.TensorProduct.map (negativeHalfInv D hq)
      (positiveHalfInv D hq) (halfCanonicalElement (cartanBraiding D q⁻¹)
        (cartanBraiding_symm D q⁻¹) (fun i => c i) hc ν) := (rfl)

/-- In degree zero, `Θ_0 = 1 ⊗ 1`. -/
@[simp]
theorem quasiRComponent_zero : quasiRComponent hq hq2 0 = 1 := by
  rw [quasiRComponent, halfCanonicalElement_zero, ← Algebra.TensorProduct.one_def, map_one]

/-- `Θ_(αᵢ) = (qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ`. -/
@[simp]
theorem quasiRComponent_single (i : ι) : quasiRComponent hq hq2 (Finsupp.single i 1) =
    (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) • (f D q i ⊗ₜ[K] e D q i) := by
  rw [quasiRComponent, halfCanonicalElement_single, map_smul, inv_inv]
  simp

/-- `Θ_ν` lies in the tensor product of the pieces of degree `-ν` and `ν`. -/
theorem quasiRComponent_mem_range (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ LinearMap.range (TensorProduct.map
      (gradedPiece D q (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype
      (gradedPiece D q (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype) :=
  algHom_map_halfCanonicalElement_mem_range _ _ _
    (fun _ hz => negativeHalfInv_mem_gradedPiece hq hz)
    fun _ hz => positiveHalfInv_mem_gradedPiece hq hz

/-- `Θ_ν ∈ U⁻_(-ν) ⊗ U⁺_ν`, where `U⁻_(-ν)` and `U⁺_ν` are the images of the elements of degree
`ν` of the half algebra in the two halves of `U`. -/
theorem quasiRComponent_mem_range_negativeHalf_positiveHalf (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ LinearMap.range (TensorProduct.map
      ((halfGradedPiece _ (cartanBraiding_symm D q) ν).map
        (negativeHalf D q).toLinearMap).subtype
      ((halfGradedPiece _ (cartanBraiding_symm D q) ν).map
        (positiveHalf D q).toLinearMap).subtype) :=
  algHom_map_halfCanonicalElement_mem_range _ _ _
    (fun z hz => Submodule.mem_map.2 ⟨_, halfEquivInv_symm_mem_halfGradedPiece _ _ _ hz, by
      rw [AlgHom.toLinearMap_apply, negativeHalfInv_apply]⟩)
    fun z hz => Submodule.mem_map.2 ⟨_, halfEquivInv_symm_mem_halfGradedPiece _ _ _ hz, by
      rw [AlgHom.toLinearMap_apply, positiveHalfInv_apply]⟩

/-- `Θ_ν ∈ U⁻_(-ν) ⊗ U⁺_ν`, as a member of `tensorHalfPiece`. -/
theorem quasiRComponent_mem_tensorHalfPiece (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ tensorHalfPiece D q ν := by
  rw [tensorHalfPiece_eq_map₂, ← TensorProduct.range_mapIncl]
  exact quasiRComponent_mem_range_negativeHalf_positiveHalf hq hq2 ν

/-- `Θ_ν ∈ U ⊗ U⁺_ν`, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem quasiRComponent_mem_tensorPositivePiece (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ tensorPositivePiece D q ν :=
  mem_tensorPositivePiece_of_mem_range
    (quasiRComponent_mem_range_negativeHalf_positiveHalf hq hq2 ν)

/-- `Θ_ν` commutes with the torus elements `K_y ⊗ K_y`. -/
theorem commute_k_tmul_k_quasiRComponent (ν : ι →₀ ℕ) (y : Y) :
    Commute (k D q y ⊗ₜ[K] k D q y) (quasiRComponent hq hq2 ν) :=
  commute_k_of_mem hq (quasiRComponent_mem_range hq hq2 ν) y

private theorem e_mul_negativeHalfInv' (i : ι) (z : H) :
    e D q i * negativeHalfInv D hq z = negativeHalfInv D hq z * e D q i -
      (c i) • (simpleKInv D q i * negativeHalfInv D hq (L i z) -
        negativeHalfInv D hq (halfRemoveRight _ (cartanBraiding_symm D q⁻¹) i z) *
          simpleK D q i) := by
  rw [e_mul_negativeHalfInv, ← neg_sub (simpleKInv D q i * _), smul_neg, ← sub_eq_add_neg]

private theorem f_mul_positiveHalfInv (i : ι) (z : H) :
    f D q i * positiveHalfInv D hq z = positiveHalfInv D hq z * f D q i -
      (c i) • (simpleK D q i * positiveHalfInv D hq (L i z) -
        positiveHalfInv D hq (halfRemoveRight _ (cartanBraiding_symm D q⁻¹) i z) *
          simpleKInv D q i) := by
  rw [positiveHalfInv_mul_f, add_sub_cancel_right]

/-- **Intertwining with `Eᵢ`**, in degree `ν + αᵢ` of the second factor. -/
theorem quasiRComponent_add_single_mul_e_tmul_one_add (ν : ι →₀ ℕ) (i : ι) :
    quasiRComponent hq hq2 (ν + Finsupp.single i 1) * (e D q i ⊗ₜ[K] 1) +
        quasiRComponent hq hq2 ν * (simpleK D q i ⊗ₜ[K] e D q i) =
      (e D q i ⊗ₜ[K] 1) * quasiRComponent hq hq2 (ν + Finsupp.single i 1) +
        (simpleKInv D q i ⊗ₜ[K] e D q i) * quasiRComponent hq hq2 ν := by
  simpa only [quasiRComponent, positiveHalfInv_generator] using
    map_halfCanonicalElement_mul (isUnit_inv_pow_symmetrizer_sub_inv hq hq2) (positiveHalfInv D hq)
      (e_mul_negativeHalfInv' hq i) ν

/-- `Θ_ν` commutes with `Eᵢ ⊗ 1` if `αᵢ` does not occur in `ν`. -/
theorem commute_e_tmul_one_quasiRComponent {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0) :
    Commute (e D q i ⊗ₜ[K] 1) (quasiRComponent hq hq2 ν) :=
  commute_map_halfCanonicalElement _ _ (e_mul_negativeHalfInv' hq i) hν

/-- **Intertwining with `Fᵢ`**, in degree `ν` of the second factor. -/
theorem quasiRComponent_add_single_mul_one_tmul_f_add (ν : ι →₀ ℕ) (i : ι) :
    quasiRComponent hq hq2 (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) +
        quasiRComponent hq hq2 ν * (f D q i ⊗ₜ[K] simpleKInv D q i) =
      (1 ⊗ₜ[K] f D q i) * quasiRComponent hq hq2 (ν + Finsupp.single i 1) +
        (f D q i ⊗ₜ[K] simpleK D q i) * quasiRComponent hq hq2 ν := by
  simpa only [quasiRComponent, negativeHalfInv_generator] using
    map_halfCanonicalElement_mul_snd (a := negativeHalfInv D hq)
      (isUnit_inv_pow_symmetrizer_sub_inv hq hq2)
      (f_mul_positiveHalfInv hq i) ν

/-- `Θ_ν` commutes with `1 ⊗ Fᵢ` if `αᵢ` does not occur in `ν`. -/
theorem commute_one_tmul_f_quasiRComponent {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0) :
    Commute (1 ⊗ₜ[K] f D q i) (quasiRComponent hq hq2 ν) :=
  commute_map_halfCanonicalElement_snd _ (f_mul_positiveHalfInv hq i) hν

/-! ### The coproduct of a factor -/

section Coproduct

variable {V : Type*} [Ring V] [Algebra K V]

variable (V) in
/-- `Lᵢ` on the first factor. -/
private noncomputable abbrev del (i : ι) : H ⊗[K] V →ₗ[K] H ⊗[K] V :=
  (L i).toLinearMap.rTensor V

/-- Place the second factor by `g`. -/
private noncomputable abbrev place (g : H →ₐ[K] V) : H ⊗[K] H →ₐ[K] H ⊗[K] V :=
  Algebra.TensorProduct.map (.id K H) g

private theorem del_place (g : H →ₐ[K] V) (i : ι) (t : H ⊗[K] H) :
    del V i (place g t) = place g ((L i).toLinearMap.rTensor H t) := by
  simp only [← AlgHom.lTensor_toLinearMap_apply, LinearMap.lTensor_rTensor_comm]

private theorem smul_del_place (g : H →ₐ[K] V) (i : ι) (ν : ι →₀ ℕ) :
    (c i) • del V i (place g (Θ₀ (ν + Finsupp.single i 1))) =
      (1 ⊗ₜ[K] g (θ i)) * place g (Θ₀ ν) := by
  have h : (c i) • (L i).toLinearMap.rTensor H (Θ₀ (ν + Finsupp.single i 1)) =
      (LinearMap.mulLeft K (θ i)).lTensor H (Θ₀ ν) :=
    rTensor_halfRemove_halfCanonicalElement (isUnit_inv_pow_symmetrizer_sub_inv hq hq2) ν i
  rw [del_place, ← map_smul, h, Algebra.TensorProduct.map_lTensor_mulLeft]

private theorem del_place_eq_zero (g : H →ₐ[K] V) {i : ι} {ν : ι →₀ ℕ} (hν : ν i = 0) :
    del V i (place g (Θ₀ ν)) = 0 := by
  rw [del_place, rTensor_halfRemove_halfCanonicalElement_eq_zero _ hν, map_zero]

private theorem scale_place (g : H →ₐ[K] V) (i : ι) (ν : ι →₀ ℕ) :
    (σ i).toLinearMap.rTensor V (place g (Θ₀ ν)) =
      q ^ (-D.pairing (D.root i) (D.degreeTorus ν)) • place g (Θ₀ ν) := by
  rw [← AlgHom.lTensor_toLinearMap_apply, ← LinearMap.lTensor_rTensor_comm,
    rTensor_halfScale_halfCanonicalElement, map_smul,
    prod_cartanBraiding_pow D q⁻¹ (inv_ne_zero hq), inv_zpow']

private theorem aug_place (g : H →ₐ[K] V) {ν : ι →₀ ℕ} (hν : ν ≠ 0) :
    (aug).toLinearMap.rTensor V (place g (Θ₀ ν)) = 0 := by
  rw [← AlgHom.lTensor_toLinearMap_apply, ← LinearMap.lTensor_rTensor_comm,
    rTensor_halfAugmentation_halfCanonicalElement_eq_zero _ hν, map_zero]

private theorem del_place_mul (a b : H →ₐ[K] V) (v : V) (i : ι) (μ κ : ι →₀ ℕ) :
    del V i (place a (Θ₀ μ) * (1 ⊗ₜ[K] v) * place b (Θ₀ κ)) =
      q ^ (-D.pairing (D.root i) (D.degreeTorus μ)) •
        (place a (Θ₀ μ) * (1 ⊗ₜ[K] v) * del V i (place b (Θ₀ κ))) +
      del V i (place a (Θ₀ μ)) * (1 ⊗ₜ[K] v) * place b (Θ₀ κ) := by
  rw [mul_assoc, SigmaDerivation.rTensor_mul, SigmaDerivation.rTensor_mul, scale_place hq hq2]
  simp [mul_assoc]

/-- Moving `b(θᵢ)` to the left past `a(Θ_μ) v`. -/
private theorem place_mul_shift_right (a b : H →ₐ[K] V) {i : ι} {μ : ι →₀ ℕ} {v : V}
    (hab : ∀ x, Commute (b (θ i)) (a x))
    (hv : v * b (θ i) = q ^ D.pairing (D.root i) (D.degreeTorus μ) • (b (θ i) * v))
    (z : H ⊗[K] V) :
    (1 ⊗ₜ[K] b (θ i)) * (place a (Θ₀ μ) * (1 ⊗ₜ[K] v) * z) =
      q ^ (-D.pairing (D.root i) (D.degreeTorus μ)) •
        (place a (Θ₀ μ) * (1 ⊗ₜ[K] v) * ((1 ⊗ₜ[K] b (θ i)) * z)) := by
  have h1 (z : H ⊗[K] V) : (1 ⊗ₜ[K] v) * ((1 ⊗ₜ[K] b (θ i)) * z) =
      q ^ D.pairing (D.root i) (D.degreeTorus μ) •
        ((1 ⊗ₜ[K] b (θ i)) * ((1 ⊗ₜ[K] v) * z)) := by
    rw [← mul_assoc, ← mul_assoc, ← smul_mul_assoc]
    simp [hv]
  simp only [mul_assoc]
  rw [h1, mul_smul_comm, smul_smul, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_smul,
    ← mul_assoc, (Algebra.TensorProduct.commute_one_tmul_map _ hab _).eq, mul_assoc]

/-- Moving `s a(θᵢ)` to the left past `a(Θ_μ)`. -/
private theorem place_mul_shift_left (a : H →ₐ[K] V) {i : ι} {μ : ι →₀ ℕ} {s : V}
    (hs : ∀ x, Commute s (a x)) (v : V) (z : H ⊗[K] V) :
    (1 ⊗ₜ[K] (s * a (θ i))) * (place a (Θ₀ μ) * (1 ⊗ₜ[K] v) * z) =
      (1 ⊗ₜ[K] a (θ i)) * place a (Θ₀ μ) * (1 ⊗ₜ[K] (s * v)) * z := by
  have h1 : (1 ⊗ₜ[K] (s * a (θ i)) : H ⊗[K] V) = (1 ⊗ₜ[K] a (θ i)) * (1 ⊗ₜ[K] s) := by
    simp [(hs _).eq]
  have h2 : (1 ⊗ₜ[K] (s * v) : H ⊗[K] V) = (1 ⊗ₜ[K] s) * (1 ⊗ₜ[K] v) := by simp
  rw [h1, h2]
  simp only [← mul_assoc]
  rw [mul_assoc _ (1 ⊗ₜ[K] s) (place a _),
    (Algebra.TensorProduct.commute_one_tmul_map _ hs _).eq]
  simp only [← mul_assoc]

/-- Suppose `g(θᵢ) = b(θᵢ) + sᵢ a(θᵢ)`, where `a` commutes with `b(θᵢ)` and `sᵢ`, and `t` is
multiplicative with values `sᵢ` and the expected commutators with `b`. Then the image of `Θ_ν` under
`g` on one factor is `∑ a(Θ_μ) t_μ b(Θ_κ)`, over `μ + κ = ν`. -/
private theorem place_eq_sum (g a b : H →ₐ[K] V) (s : ι → V) (t : (ι →₀ ℕ) → V)
    (hg : ∀ i, g (θ i) = b (θ i) + s i * a (θ i)) (hab : ∀ i x, Commute (b (θ i)) (a x))
    (hsa : ∀ i x, Commute (s i) (a x)) (ht0 : t 0 = 1)
    (ht : ∀ i μ, t (μ + Finsupp.single i 1) = s i * t μ)
    (htb : ∀ i μ, t μ * b (θ i) =
      q ^ D.pairing (D.root i) (D.degreeTorus μ) • (b (θ i) * t μ)) (ν : ι →₀ ℕ) :
    place g (Θ₀ ν) = ∑ r ∈ antidiagonal ν,
      place a (Θ₀ r.1) * (1 ⊗ₜ[K] t r.1) * place b (Θ₀ r.2) := by
  induction hn : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ n ih =>
  subst hn
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [ht0, ← Algebra.TensorProduct.one_def]
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_rTensor_halfRemove_eq_zero (fun i => ?_) ?_
  · rw [map_sub, map_sum, sub_eq_zero]
    by_cases hi : ν i = 0
    · rw [del_place_eq_zero hq hq2 g hi]
      refine (sum_eq_zero fun r hr => ?_).symm
      have hr : r.1 i + r.2 i = 0 := by rw [← hi, ← mem_antidiagonal.1 hr, add_apply]
      rw [del_place_mul hq hq2, del_place_eq_zero hq hq2 b (by omega),
        del_place_eq_zero hq hq2 a (by omega)]
      simp
    · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
        ⟨ν - Finsupp.single i 1, (Finsupp.sub_add_single_one_cancel hi).symm⟩
      apply (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 i).smul_left_cancel.1
      rw [smul_del_place hq hq2, ih _ (by simp) μ rfl, smul_sum]
      simp only [del_place_mul hq hq2, smul_add, sum_add_distrib]
      rw [Finsupp.sum_antidiagonal_add_single_snd μ i (fun α β => (c i) •
          (q ^ (-D.pairing (D.root i) (D.degreeTorus α)) •
          (place a (Θ₀ α) * (1 ⊗ₜ[K] t α) * del V i (place b (Θ₀ β)))))
          (fun α β hβ => by rw [del_place_eq_zero hq hq2 b hβ]; simp),
        Finsupp.sum_antidiagonal_add_single_fst μ i (fun α β => (c i) •
          (del V i (place a (Θ₀ α)) * (1 ⊗ₜ[K] t α) * place b (Θ₀ β)))
          (fun α β hα => by rw [del_place_eq_zero hq hq2 a hα]; simp),
        ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [smul_comm (c i), ← mul_smul_comm, smul_del_place hq hq2,
        ← smul_mul_assoc (c i), ← smul_mul_assoc (c i), smul_del_place hq hq2, hg, ht,
        TensorProduct.tmul_add, add_mul]
      congr 1
      · exact place_mul_shift_right hq hq2 a b (hab i) (htb i r.1) _
      · exact place_mul_shift_left hq hq2 a (hsa i) _ _
  · rw [map_sub, aug_place hq hq2 g hν, map_sum, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun r hr => ?_
    simp only [AlgHom.rTensor_toLinearMap_apply, map_mul]
    simp only [← AlgHom.rTensor_toLinearMap_apply]
    by_cases h1 : r.1 = 0
    · rw [aug_place hq hq2 b (fun h2 => hν (by rw [← mem_antidiagonal.1 hr, h1, h2, add_zero])),
        mul_zero]
    · rw [aug_place hq hq2 a h1, zero_mul, zero_mul]

end Coproduct

/-- **The coproduct of the second factor**: `(1 ⊗ Δ) Θ_ν = ∑_(μ + κ = ν) Θ_μ^13 (K_μ)_2 Θ_κ^12`. -/
theorem lTensor_comul_quasiRComponent (ν : ι →₀ ℕ) :
    Algebra.TensorProduct.map (.id K U) (comulAlgHom D q) (quasiRComponent hq hq2 ν) =
      ∑ r ∈ antidiagonal ν,
        Algebra.TensorProduct.map (.id K U) Algebra.TensorProduct.includeRight
            (quasiRComponent hq hq2 r.1) *
          (1 ⊗ₜ[K] (k D q (D.degreeTorus r.1) ⊗ₜ[K] 1)) *
        Algebra.TensorProduct.map (.id K U) Algebra.TensorProduct.includeLeft
            (quasiRComponent hq hq2 r.2) := by
  have h := place_eq_sum hq hq2 ((comulAlgHom D q).comp (positiveHalfInv D hq))
    (Algebra.TensorProduct.includeRight.comp (positiveHalfInv D hq))
    ((Algebra.TensorProduct.includeLeft : U →ₐ[K] U ⊗[K] U).comp (positiveHalfInv D hq))
    (fun i => simpleK D q i ⊗ₜ[K] 1) (fun μ => k D q (D.degreeTorus μ) ⊗ₜ[K] 1)
    (fun i => by simp) (fun i x => by simp [Commute, SemiconjBy])
    (fun i x => by simp [Commute, SemiconjBy]) (by simp [Algebra.TensorProduct.one_def])
    (fun i μ => by simp [simpleK_def, k_mul_k, add_comm])
    (fun i μ => by simp [k_mul_e, TensorProduct.smul_tmul']) ν
  have h' := congrArg (Algebra.TensorProduct.map (negativeHalfInv D hq) (.id K (U ⊗[K] U))) h
  simp only [map_sum, map_mul] at h'
  simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp] at h'
  simp only [quasiRComponent, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  simpa using h'

/-- **The coproduct of the first factor**:
`(Δ ⊗ 1) Θ_ν = ∑_(μ + κ = ν) Θ_μ^13 (K_μ⁻¹)_2 Θ_κ^23`. -/
theorem rTensor_comul_quasiRComponent (ν : ι →₀ ℕ) :
    Algebra.TensorProduct.map (comulAlgHom D q) (.id K U) (quasiRComponent hq hq2 ν) =
      ∑ r ∈ antidiagonal ν,
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[K] U ⊗[K] U) (.id K U)
            (quasiRComponent hq hq2 r.1) *
          ((1 ⊗ₜ[K] k D q (-D.degreeTorus r.1)) ⊗ₜ[K] 1) *
        Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (.id K U)
            (quasiRComponent hq hq2 r.2) := by
  have h := place_eq_sum hq hq2 ((comulAlgHom D q).comp (negativeHalfInv D hq))
    ((Algebra.TensorProduct.includeLeft : U →ₐ[K] U ⊗[K] U).comp (negativeHalfInv D hq))
    (Algebra.TensorProduct.includeRight.comp (negativeHalfInv D hq))
    (fun i => 1 ⊗ₜ[K] simpleKInv D q i) (fun μ => 1 ⊗ₜ[K] k D q (-D.degreeTorus μ))
    (fun i => by simp [add_comm]) (fun i x => by simp [Commute, SemiconjBy])
    (fun i x => by simp [Commute, SemiconjBy]) (by simp [Algebra.TensorProduct.one_def])
    (fun i μ => by simp [simpleKInv_def, k_mul_k, add_comm])
    (fun i μ => by simp [k_mul_f]) ν
  have h' := congrArg (Algebra.TensorProduct.comm K U (U ⊗[K] U))
    (congrArg (Algebra.TensorProduct.map (positiveHalfInv D hq) (.id K (U ⊗[K] U))) h)
  have key (g : U →ₐ[K] U ⊗[K] U) (μ : ι →₀ ℕ) :
      Algebra.TensorProduct.comm K U (U ⊗[K] U)
        (Algebra.TensorProduct.map (positiveHalfInv D hq) (.id K (U ⊗[K] U))
          (place (g.comp (negativeHalfInv D hq)) (Θ₀ μ))) =
      Algebra.TensorProduct.map g (.id K U) (quasiRComponent hq hq2 μ) := by
    rw [quasiRComponent, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      comm_map_halfCanonicalElement, AlgHom.id_comp, AlgHom.id_comp, AlgHom.comp_id]
  simp only [map_sum, map_mul, key] at h'
  simpa using h'

end TauCeti.QuantizedEnvelopingAlgebra
