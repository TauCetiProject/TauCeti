/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Reversal
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.SimpleRootFactorization

/-!
# Transport between the kernels of the skew derivatives along a braid operator

Let `U` be the quantized enveloping algebra of a Cartan datum over a field, with every
`qⱼ = q^(dⱼ)` generic, and let `f` be Lusztig's half algebra. The inverse of the braid operator
`Tᵢ` maps `x⁺`, for `x ∈ f`, into `U⁺` exactly when `x` is in the kernel of the right skew
derivative `Rᵢ`, and then `Tᵢ⁻¹(x⁺) = x'⁺` for a unique `x' ∈ f`, which is in the kernel of the left
skew derivative `Lᵢ`. So `x ↦ x'` is an isomorphism `ker Rᵢ ≃ ker Lᵢ` of algebras. This file states
it as a relation between `x` and `x'`, and computes it on the generators `θⱼ` with `j ≠ i`, on skew
commutators with `θᵢ`, and on values of `Lᵢ`.

Let `σᵢ` be the scaling `θⱼ ↦ χᵢⱼ θⱼ` of `f`.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.IsBraidTransport`: the relation `Tᵢ⁻¹(x⁺) = x'⁺`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_isBraidTransport_iff`: `x` has a transport exactly when
  `Rᵢ x = 0`. The transport is unique (`IsBraidTransport.unique`), is in the kernel of `Lᵢ`
  (`IsBraidTransport.halfRemove_eq_zero`), and respects sums, products and scalars.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBraidTransport.halfAd`: the transport of the skew commutator
  `θᵢ x - σᵢ(x) θᵢ` is `(qᵢ - qᵢ⁻¹)⁻¹ σᵢ⁻¹(Rᵢ x')`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBraidTransport.halfRemove`: the transport of `Lᵢ x` is
  `(qᵢ - qᵢ⁻¹) σᵢ⁻¹(x' θᵢ - θᵢ σᵢ(x'))`.
* `TauCeti.QuantizedEnvelopingAlgebra.isBraidTransport_generator`: the transport of `θⱼ`, `j ≠ i`,
  is a reversed `q`-commutator string.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 37 and 38.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι}

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "φ" => positiveHalf D q
local notation "L" => TauCeti.halfRemove (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "R" => halfRemoveRight (cartanBraiding D q) (cartanBraiding_symm D q)
/-- The scaling `θⱼ ↦ χᵢⱼ θⱼ`. -/
local notation "σ" i => halfScale (cartanBraiding D q) (cartanBraiding_symm D q)
  (cartanBraiding D q i)
/-- The scaling `θⱼ ↦ χᵢⱼ⁻¹ θⱼ`. -/
local notation "σ'" i => halfScale (cartanBraiding D q) (cartanBraiding_symm D q)
  (cartanBraiding D q i)⁻¹
local notation "p" i => q ^ CartanDatum.symmetrizer D i

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

variable (i) in
/-- The relation `Tᵢ⁻¹(x⁺) = x'⁺` between elements `x` and `x'` of the half algebra. -/
def IsBraidTransport (x x' : Half (cartanBraiding D q) (cartanBraiding_symm D q)) : Prop :=
  (braidOperator hgen i).symm (positiveHalf D q x) = positiveHalf D q x'

variable {hgen} {x x' y y' : Half (cartanBraiding D q) (cartanBraiding_symm D q)}

theorem isBraidTransport_iff : IsBraidTransport i hgen x x' ↔
    (braidOperator hgen i).symm (positiveHalf D q x) = positiveHalf D q x' := Iff.rfl

/-- An element of the half algebra has a transport along `Tᵢ⁻¹` exactly when it is in the kernel of
the right skew derivative `Rᵢ`. -/
theorem exists_isBraidTransport_iff :
    (∃ x', IsBraidTransport i hgen x x') ↔ halfRemoveRight _ _ i x = 0 := by
  rw [← braidOperator_symm_positiveHalf_mem_range_positiveHalf_iff hgen, AlgHom.mem_range]
  exact exists_congr fun _ ↦ eq_comm

variable (hgen i) in
theorem isBraidTransport_one : IsBraidTransport i hgen 1 1 := by
  simp only [isBraidTransport_iff, map_one]

namespace IsBraidTransport

/-- An element with a transport is in the kernel of the right skew derivative. -/
theorem halfRemoveRight_eq_zero (h : IsBraidTransport i hgen x x') :
    halfRemoveRight _ _ i x = 0 :=
  exists_isBraidTransport_iff.1 ⟨x', h⟩

/-- A transport is in the kernel of the left skew derivative. -/
theorem halfRemove_eq_zero (h : IsBraidTransport i hgen x x') : halfRemove _ _ i x' = 0 :=
  (braidOperator_positiveHalf_mem_range_positiveHalf_iff hgen).1
    ⟨x, (AlgEquiv.symm_apply_eq _).1 h⟩

/-- The transport is unique. -/
theorem unique (h : IsBraidTransport i hgen x x') (h' : IsBraidTransport i hgen x y') : x' = y' :=
  positiveHalf_injective (hgen i).of_pow.ne_zero (h.symm.trans h')

theorem mul (h : IsBraidTransport i hgen x x') (h' : IsBraidTransport i hgen y y') :
    IsBraidTransport i hgen (x * y) (x' * y') := by
  rw [isBraidTransport_iff] at h h' ⊢
  simp only [map_mul, h, h']

theorem add (h : IsBraidTransport i hgen x x') (h' : IsBraidTransport i hgen y y') :
    IsBraidTransport i hgen (x + y) (x' + y') := by
  rw [isBraidTransport_iff] at h h' ⊢
  simp only [map_add, h, h']

theorem smul (c : K) (h : IsBraidTransport i hgen x x') :
    IsBraidTransport i hgen (c • x) (c • x') := by
  rw [isBraidTransport_iff] at h ⊢
  simp only [map_smul, h]

/-- `Tᵢ⁻¹` carries the skew commutator `θᵢ x - σᵢ(x) θᵢ` to `(qᵢ - qᵢ⁻¹)⁻¹ σᵢ⁻¹(Rᵢ x')`, where `σᵢ`
is the scaling `θⱼ ↦ χᵢⱼ θⱼ` and `x'` is the transport of `x`. -/
theorem halfAd (h : IsBraidTransport i hgen x x') : IsBraidTransport i hgen (halfAd χ hχ i x)
    (((q ^ D.symmetrizer i) - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
      halfScale _ _ (cartanBraiding D q i)⁻¹ (halfRemoveRight _ _ i x')) := by
  have hc := positiveHalf_mul_f_sub_f_mul_positiveHalf (D := D) (q := q) i x'
  rw [h.halfRemove_eq_zero, map_zero, mul_zero, sub_zero] at hc
  rw [isBraidTransport_iff] at h ⊢
  have h1 : (braidOperator hgen i).symm (φ ((σ i) x)) =
      simpleKInv D q i * φ x' * simpleK D q i := by
    rw [← simpleK_mul_positiveHalf_mul_simpleKInv, map_mul, map_mul,
      braidOperator_symm_simpleK_self, braidOperator_symm_simpleKInv_self, h]
  rw [halfAd_apply, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, h1,
    positiveHalf_generator, braidOperator_symm_e_self, h, map_smul,
    ← simpleKInv_mul_positiveHalf_mul_simpleK, mul_assoc (simpleKInv D q i) (φ (R i x')),
    ← mul_smul_comm, ← hc]
  simp only [mul_sub, neg_mul, mul_neg, mul_assoc, simpleK_mul_simpleKInv_assoc]
  abel

/-- `Tᵢ⁻¹` carries `Lᵢ x` to `(qᵢ - qᵢ⁻¹) σᵢ⁻¹(x' θᵢ - θᵢ σᵢ(x'))`, where `σᵢ` is the scaling
`θⱼ ↦ χᵢⱼ θⱼ` and `x'` is the transport of `x`. -/
theorem halfRemove (h : IsBraidTransport i hgen x x') : IsBraidTransport i hgen (halfRemove _ _ i x)
    (((q ^ D.symmetrizer i) - (q ^ D.symmetrizer i)⁻¹) •
      halfScale _ _ (cartanBraiding D q i)⁻¹ (x' * halfGenerator _ _ i -
        halfGenerator _ _ i * halfScale _ _ (cartanBraiding D q i) x')) := by
  have hκ : (p i) - (p i)⁻¹ ≠ 0 := (hgen i).sub_inv_ne_zero
  have hc := positiveHalf_mul_f_sub_f_mul_positiveHalf (D := D) (q := q) i x
  rw [h.halfRemoveRight_eq_zero, map_zero, zero_mul, zero_sub] at hc
  rw [isBraidTransport_iff] at h ⊢
  have hL : φ (L i x) = ((p i) - (p i)⁻¹) •
      (simpleK D q i * (f D q i * φ x - φ x * f D q i)) := by
    rw [← neg_sub (φ x * f D q i), hc, smul_neg, neg_neg, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hκ, one_smul, ← mul_assoc, simpleK_mul_simpleKInv, one_mul]
  rw [hL, map_smul, map_mul, map_sub, map_mul, map_mul, h, braidOperator_symm_simpleK_self,
    braidOperator_symm_f_self, map_smul, ← simpleKInv_mul_positiveHalf_mul_simpleK, map_sub,
    map_mul, map_mul, ← simpleK_mul_positiveHalf_mul_simpleKInv, positiveHalf_generator]
  simp only [mul_sub, sub_mul, neg_mul, mul_neg, mul_assoc, simpleKInv_mul_simpleK, mul_one]
  congr 1
  abel

/-- If `Lᵢ x = 0`, then the transport `x'` of `x` satisfies `x' θᵢ = θᵢ σᵢ(x')`, where `σᵢ` is the
scaling `θⱼ ↦ χᵢⱼ θⱼ`. -/
theorem mul_halfGenerator (h : IsBraidTransport i hgen x x')
    (hx : TauCeti.halfRemove _ _ i x = 0) : x' * halfGenerator _ _ i =
      halfGenerator _ _ i * halfScale _ _ (cartanBraiding D q i) x' := by
  have h0 := isBraidTransport_iff.1 h.halfRemove
  rw [hx, map_zero, map_zero, eq_comm,
    map_eq_zero_iff _ (positiveHalf_injective (hgen i).of_pow.ne_zero),
    smul_eq_zero_iff_right (hgen i).sub_inv_ne_zero] at h0
  have hu (j : ι) : IsUnit ((χ i)⁻¹ j) := by
    simp [cartanBraiding_apply, (hgen i).of_pow.ne_zero]
  rw [← sub_eq_zero, ← halfScale_inverse_halfScale hu (_ - _), h0, map_zero]

end IsBraidTransport

variable (hgen) in
/-- `Tᵢ⁻¹(θⱼ)`, for `j ≠ i`, is the reversal of the `q`-commutator string of length `-aᵢⱼ` of `θⱼ`
under `θᵢ`. -/
theorem isBraidTransport_generator {j : ι} (hij : i ≠ j) :
    IsBraidTransport i hgen (halfGenerator _ _ j)
      (halfReverse _ _ (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (halfGenerator _ _ i)
        (halfGenerator _ _ j) (-D.cartan i j).toNat)) := by
  simpa [isBraidTransport_iff] using braidOperator_symm_positiveHalf_qCommString hgen hij le_rfl

end TauCeti.QuantizedEnvelopingAlgebra
