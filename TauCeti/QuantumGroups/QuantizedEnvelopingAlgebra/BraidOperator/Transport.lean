/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Reversal
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
import TauCeti.Algebra.OreExtension.Nilpotent
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.QuantumGroups.HalfAlgebra.DividedPower
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Strings
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.SimpleRootFactorization
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.HalfReversal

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
* `TauCeti.QuantizedEnvelopingAlgebra.exists_right_isBraidTransport_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.exists_left_isBraidTransport_iff`: `x` has a transport exactly
  when `Rᵢ x = 0`, and `x'` is a transport exactly when `Lᵢ x' = 0`. Each of `x` and `x'` determines
  the other (`IsBraidTransport.unique_right`, `IsBraidTransport.unique_left`), and the relation
  respects sums, products and scalars.
* `TauCeti.QuantizedEnvelopingAlgebra.isBraidTransport_halfReverse_iff`: the reversal of `f` turns
  the relation into its inverse. So each formula below has a mirror image.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBraidTransport.halfAd`: the transport of the skew commutator
  `θᵢ x - σᵢ(x) θᵢ` is `(qᵢ - qᵢ⁻¹)⁻¹ σᵢ⁻¹(Rᵢ x')`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBraidTransport.halfRemove`: the transport of `Lᵢ x` is
  `(qᵢ - qᵢ⁻¹) σᵢ⁻¹(x' θᵢ - θᵢ σᵢ(x'))`. The mirror images of these two are
  `IsBraidTransport.mul_halfGenerator_sub` and `IsBraidTransport.halfRemoveRight`.
* `TauCeti.QuantizedEnvelopingAlgebra.isBraidTransport_generator`: the transport of `θⱼ`, `j ≠ i`,
  is a reversed `q`-commutator string. In `isBraidTransport_qCommString`, `θⱼ` is the transport.

* `TauCeti.QuantizedEnvelopingAlgebra.IsBraidTransport.halfScale`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBraidTransport.halfRemove_of_ne`: for `j ≠ i`, the
  transports of `σⱼ(x)` and of `Lⱼ x`, with the mirror image
  `IsBraidTransport.halfRemoveRight_of_ne` of the second.
* `TauCeti.QuantizedEnvelopingAlgebra.counitAlgHom_braidOperator`: `Tᵢ` preserves the counit. So the
  transport preserves the augmentation (`IsBraidTransport.halfAugmentation_eq`).

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 37 and 38.
-/

public section

open Finset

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
local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "c" i => (1 - ((q ^ CartanDatum.symmetrizer D i) ^ 2)⁻¹)⁻¹
/-- The `q`-commutator string `x_r` of `θⱼ` under `θᵢ`. -/
local notation "x_[" i ", " j ", " r "]" =>
  qCommString (q ^ CartanDatum.symmetrizer D i) (CartanDatum.cartan D i j)
    (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
    (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) j) r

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
@[simp]
theorem exists_right_isBraidTransport_iff :
    (∃ x', IsBraidTransport i hgen x x') ↔ halfRemoveRight _ _ i x = 0 := by
  rw [← braidOperator_symm_positiveHalf_mem_range_positiveHalf_iff hgen, AlgHom.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- An element of the half algebra is a transport along `Tᵢ⁻¹` exactly when it is in the kernel of
the left skew derivative `Lᵢ`. -/
@[simp]
theorem exists_left_isBraidTransport_iff :
    (∃ x, IsBraidTransport i hgen x x') ↔ halfRemove _ _ i x' = 0 := by
  rw [← braidOperator_positiveHalf_mem_range_positiveHalf_iff hgen, AlgHom.mem_range]
  exact exists_congr fun _ ↦ AlgEquiv.symm_apply_eq _

/-- The reversal of the half algebra exchanges the two sides of the relation. -/
@[simp]
theorem isBraidTransport_halfReverse_iff :
    IsBraidTransport i hgen (halfReverse _ _ x') (halfReverse _ _ x) ↔
      IsBraidTransport i hgen x x' := by
  rw [isBraidTransport_iff, isBraidTransport_iff, braidOperator_symm_apply, reverse_positiveHalf,
    halfReverse_halfReverse, ← reverse_positiveHalf, (reverse D q).injective.eq_iff,
    AlgEquiv.symm_apply_eq, eq_comm]

variable (hgen i) in
@[simp]
theorem isBraidTransport_zero : IsBraidTransport i hgen 0 0 := by
  simp only [isBraidTransport_iff, map_zero]

variable (hgen i) in
@[simp]
theorem isBraidTransport_one : IsBraidTransport i hgen 1 1 := by
  simp only [isBraidTransport_iff, map_one]

variable (hgen i) in
@[simp]
theorem isBraidTransport_algebraMap (a : K) :
    IsBraidTransport i hgen (algebraMap K _ a) (algebraMap K _ a) := by
  simp only [isBraidTransport_iff, AlgHom.commutes, AlgEquiv.commutes]

namespace IsBraidTransport

/-- An element with a transport is in the kernel of the right skew derivative. -/
theorem halfRemoveRight_eq_zero (h : IsBraidTransport i hgen x x') :
    halfRemoveRight _ _ i x = 0 :=
  exists_right_isBraidTransport_iff.1 ⟨x', h⟩

/-- A transport is in the kernel of the left skew derivative. -/
theorem halfRemove_eq_zero (h : IsBraidTransport i hgen x x') : halfRemove _ _ i x' = 0 :=
  exists_left_isBraidTransport_iff.1 ⟨x, h⟩

/-- The transport is unique. -/
theorem unique_right (h : IsBraidTransport i hgen x x')
    (h' : IsBraidTransport i hgen x y') : x' = y' :=
  positiveHalf_injective (hgen i).of_pow.ne_zero (h.symm.trans h')

/-- An element is determined by its transport. -/
theorem unique_left (h : IsBraidTransport i hgen x x')
    (h' : IsBraidTransport i hgen y x') : x = y :=
  positiveHalf_injective (hgen i).of_pow.ne_zero
    ((braidOperator hgen i).symm.injective (h.trans h'.symm))

/-- An element is zero exactly when its transport is. -/
theorem eq_zero_iff (h : IsBraidTransport i hgen x x') : x = 0 ↔ x' = 0 := by
  constructor
  · rintro rfl
    exact h.unique_right (isBraidTransport_zero i hgen)
  · rintro rfl
    exact h.unique_left (isBraidTransport_zero i hgen)

theorem mul (h : IsBraidTransport i hgen x x') (h' : IsBraidTransport i hgen y y') :
    IsBraidTransport i hgen (x * y) (x' * y') := by
  rw [isBraidTransport_iff] at h h' ⊢
  simp only [map_mul, h, h']

theorem add (h : IsBraidTransport i hgen x x') (h' : IsBraidTransport i hgen y y') :
    IsBraidTransport i hgen (x + y) (x' + y') := by
  rw [isBraidTransport_iff] at h h' ⊢
  simp only [map_add, h, h']

theorem smul (a : K) (h : IsBraidTransport i hgen x x') :
    IsBraidTransport i hgen (a • x) (a • x') := by
  rw [isBraidTransport_iff] at h ⊢
  simp only [map_smul, h]

theorem neg (h : IsBraidTransport i hgen x x') : IsBraidTransport i hgen (-x) (-x') := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : IsBraidTransport i hgen x x') (h' : IsBraidTransport i hgen y y') :
    IsBraidTransport i hgen (x - y) (x' - y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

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

/-- `Tᵢ⁻¹` carries `(qᵢ - qᵢ⁻¹)⁻¹ σᵢ⁻¹(Lᵢ x)` to the skew commutator `x' θᵢ - θᵢ σᵢ(x')`, where `σᵢ`
is the scaling `θⱼ ↦ χᵢⱼ θⱼ` and `x'` is the transport of `x`. This is the mirror image of
`IsBraidTransport.halfAd`. -/
theorem mul_halfGenerator_sub (h : IsBraidTransport i hgen x x') :
    IsBraidTransport i hgen (((q ^ D.symmetrizer i) - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        halfScale _ _ (cartanBraiding D q i)⁻¹ (TauCeti.halfRemove _ _ i x))
      (x' * halfGenerator _ _ i -
        halfGenerator _ _ i * halfScale _ _ (cartanBraiding D q i) x') := by
  rw [← isBraidTransport_halfReverse_iff]
  simpa only [halfAd_apply, map_sub, map_smul, halfReverse_mul, halfReverse_generator,
    halfReverse_halfScale, halfRemoveRight_halfReverse] using
    (isBraidTransport_halfReverse_iff.2 h).halfAd

/-- If `Lᵢ x = 0`, then the transport `x'` of `x` satisfies `x' θᵢ = θᵢ σᵢ(x')`, where `σᵢ` is the
scaling `θⱼ ↦ χᵢⱼ θⱼ`. -/
theorem mul_halfGenerator (h : IsBraidTransport i hgen x x')
    (hx : TauCeti.halfRemove _ _ i x = 0) : x' * halfGenerator _ _ i =
      halfGenerator _ _ i * halfScale _ _ (cartanBraiding D q i) x' :=
  sub_eq_zero.1 (h.mul_halfGenerator_sub.eq_zero_iff.1 (by rw [hx, map_zero, smul_zero]))

/-- `Tᵢ⁻¹` carries `(qᵢ - qᵢ⁻¹) σᵢ⁻¹(θᵢ x - σᵢ(x) θᵢ)` to `Rᵢ x'`, where `σᵢ` is the scaling
`θⱼ ↦ χᵢⱼ θⱼ` and `x'` is the transport of `x`. This is the mirror image of
`IsBraidTransport.halfRemove`. -/
theorem halfRemoveRight (h : IsBraidTransport i hgen x x') :
    IsBraidTransport i hgen (((q ^ D.symmetrizer i) - (q ^ D.symmetrizer i)⁻¹) •
        halfScale _ _ (cartanBraiding D q i)⁻¹ (TauCeti.halfAd _ _ i x))
      (TauCeti.halfRemoveRight _ _ i x') := by
  rw [← isBraidTransport_halfReverse_iff]
  simpa only [halfAd_apply, map_sub, map_smul, halfReverse_mul, halfReverse_generator,
    halfReverse_halfScale, halfRemove_halfReverse] using
    (isBraidTransport_halfReverse_iff.2 h).halfRemove

/-- If `Rᵢ x' = 0` for the transport `x'` of `x`, then `θᵢ x = σᵢ(x) θᵢ`, where `σᵢ` is the scaling
`θⱼ ↦ χᵢⱼ θⱼ`. This is the mirror image of `IsBraidTransport.mul_halfGenerator`. -/
theorem halfGenerator_mul (h : IsBraidTransport i hgen x x')
    (hx : TauCeti.halfRemoveRight _ _ i x' = 0) : halfGenerator _ _ i * x =
      halfScale _ _ (cartanBraiding D q i) x * halfGenerator _ _ i := by
  simpa only [halfAd_apply, sub_eq_zero] using
    h.halfAd.eq_zero_iff.2 (by rw [hx, map_zero, smul_zero])

end IsBraidTransport

variable (hgen) in
/-- `Tᵢ⁻¹(θⱼ)`, for `j ≠ i`, is the reversal of the `q`-commutator string of length `-aᵢⱼ` of `θⱼ`
under `θᵢ`. -/
theorem isBraidTransport_generator {j : ι} (hij : i ≠ j) :
    IsBraidTransport i hgen (halfGenerator _ _ j)
      (halfReverse _ _ (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (halfGenerator _ _ i)
        (halfGenerator _ _ j) (-D.cartan i j).toNat)) := by
  simpa [isBraidTransport_iff] using braidOperator_symm_positiveHalf_qCommString hgen hij le_rfl

variable (hgen) in
/-- `θⱼ`, for `j ≠ i`, is the image under `Tᵢ⁻¹` of the `q`-commutator string of length `-aᵢⱼ` of
`θⱼ` under `θᵢ`. This is the mirror image of `isBraidTransport_generator`. -/
theorem isBraidTransport_qCommString {j : ι} (hij : i ≠ j) :
    IsBraidTransport i hgen (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (halfGenerator _ _ i)
      (halfGenerator _ _ j) (-D.cartan i j).toNat) (halfGenerator _ _ j) := by
  rw [← isBraidTransport_halfReverse_iff, halfReverse_generator]
  exact isBraidTransport_generator hgen hij

/-! ### `Tᵢ⁻¹` and the left skew derivatives `Lⱼ` -/

/-- The scalar identity behind `IsBraidTransport.halfRemove_of_ne`. -/
private theorem scalar_identity {t : K} (ht : IsGenericQuantumParameter t) (n : ℕ) :
    ((1 - (t ^ 2)⁻¹)⁻¹ ^ n * (quantumFactorial t n)⁻¹) *
      ((∏ s ∈ range n, (1 - t ^ (2 * (-(n : ℤ)) + 2 * s))) * ∏ s ∈ range n, t ^ s) = 1 := by
  have h0 := ht.ne_zero
  have h2 : 1 - (t ^ 2)⁻¹ ≠ 0 := sub_ne_zero.2 (inv_ne_one.2 (ht.pow_ne_one two_pos)).symm
  have hprod : ∏ s ∈ range n, (1 - t ^ (2 * (-(n : ℤ)) + 2 * s)) =
      ∏ s ∈ range n, (1 - t ^ (-2 * ((s : ℤ) + 1))) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun s hs => ?_
    have := mem_range.1 hs
    congr 2
    omega
  rw [hprod, prod_range_one_sub_zpow_mul_prod_range_pow h0]
  rw [mul_mul_mul_comm, ← mul_pow, inv_mul_cancel₀ h2, one_pow, one_mul,
    inv_mul_cancel₀ (quantumFactorial_ne_zero ht n)]

/-- `Tᵢ⁻¹` carries `σⱼ(x)` to `σᵢⁿ σⱼ(x')`, for `j ≠ i` and `n = -aᵢⱼ`, where `x'` is the transport
of `x` and `σⱼ` is the scaling `θₖ ↦ χⱼₖ θₖ`. -/
theorem IsBraidTransport.halfScale (h : IsBraidTransport i hgen x x') {j : ι} (hij : i ≠ j) :
    IsBraidTransport i hgen (TauCeti.halfScale _ _ (cartanBraiding D q j) x)
      (TauCeti.halfScale _ _ (cartanBraiding D q i ^ (-D.cartan i j).toNat)
        (TauCeti.halfScale _ _ (cartanBraiding D q j) x')) := by
  have hq := (hgen i).of_pow.ne_zero
  have hd : (fun l => q ^ D.pairing (D.root l) (D.coreflection i (D.simpleTorus j))) =
      χ i ^ (-D.cartan i j).toNat * χ j := by
    funext l
    rw [D.coreflection_simpleTorus_of_ne hij, map_add, map_nsmul, zpow_add₀ hq, nsmul_eq_mul,
      mul_comm (Nat.cast _), zpow_mul, zpow_natCast, mul_comm, Pi.mul_apply, Pi.pow_apply,
      ← zpow_pairing_root_simpleTorus_eq_cartanBraiding,
      ← zpow_pairing_root_simpleTorus_eq_cartanBraiding]
  rw [isBraidTransport_iff] at h ⊢
  rw [← AlgHom.comp_apply (TauCeti.halfScale χ hχ _), halfScale_comp_halfScale, ← hd,
    ← zpow_pairing_root_simpleTorus_eq_cartanBraiding D q j,
    ← k_mul_positiveHalf_mul_k_neg, ← k_mul_positiveHalf_mul_k_neg, map_mul, map_mul, h,
    braidOperator_symm_k, braidOperator_symm_k, map_neg]

/-- The case of a string in `IsBraidTransport.halfRemove_of_ne`. -/
private theorem transport_remove_qCommString {j k : ι} (hij : i ≠ j) (hk : k ≠ i) {r : ℕ}
    (hr : r ≤ (-D.cartan i k).toNat) :
    ∃ x', IsBraidTransport i hgen x_[i, k, r] x' ∧ IsBraidTransport i hgen (L j x_[i, k, r])
      ((((c i) ^ (-D.cartan i j).toNat) * (quantumFactorial (p i) (-D.cartan i j).toNat)⁻¹) •
        (L i)^[(-D.cartan i j).toNat] (L j x')) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr
  have ht : IsBraidTransport i hgen x_[i, k, (-D.cartan i k).toNat - m]
      (halfReverse χ hχ x_[i, k, m]) :=
    isBraidTransport_iff.2 (braidOperator_symm_positiveHalf_qCommString hgen hk.symm (by omega))
  rw [show (-D.cartan i k).toNat - m = r by omega] at ht
  refine ⟨_, ht, ?_⟩
  rw [halfRemove_halfReverse]
  by_cases hjk : j = k
  · subst hjk
    rw [halfRemoveRight_qCommString hij (cartanBraiding_apply D q i j)
      (quantumFactorial_ne_zero (hgen i) m), map_smul (halfReverse χ hχ),
      halfReverse_quantumDividedPower, halfReverse_generator, iterate_map_smul]
    cases r with
    | zero =>
      obtain rfl : m = (-D.cartan i j).toNat := by omega
      have hc := scalar_identity (hgen i) (-D.cartan i j).toNat
      rw [D.natCast_toNat_neg_cartan hij, neg_neg] at hc
      rw [iterate_halfRemove_quantumDividedPower_self hχ (cartanBraiding_self D q i)
        (quantumFactorial_ne_zero (hgen i) _), smul_smul, smul_smul, mul_assoc, hc,
        one_smul]
      simp [isBraidTransport_iff]
    | succ r =>
      rw [halfRemove_qCommString_succ hij (cartanBraiding_apply D q i j)
        (quantumFactorial_ne_zero (hgen i) _),
        iterate_halfRemove_quantumDividedPower_of_lt _ _ _ _ (by omega), smul_zero, smul_zero]
      simp [isBraidTransport_iff]
  · rw [halfRemove_qCommString_of_ne hij.symm hjk,
      halfRemoveRight_qCommString_of_ne hij.symm hjk, map_zero, iterate_map_zero, smul_zero]
    simp [isBraidTransport_iff]

/-- `Tᵢ⁻¹` carries `Lⱼ x` to `(1 - qᵢ⁻²)⁻ⁿ ([n]ᵢ!)⁻¹ Lᵢⁿ Lⱼ x'`, for `j ≠ i` and `n = -aᵢⱼ`, where
`x'` is the transport of `x`. -/
theorem IsBraidTransport.halfRemove_of_ne (h : IsBraidTransport i hgen x x') {j : ι}
    (hij : i ≠ j) : IsBraidTransport i hgen (TauCeti.halfRemove _ _ j x)
      (((1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ ^ (-D.cartan i j).toNat *
          (quantumFactorial (q ^ D.symmetrizer i) (-D.cartan i j).toNat)⁻¹) •
        (TauCeti.halfRemove _ _ i)^[(-D.cartan i j).toNat] (TauCeti.halfRemove _ _ j x')) := by
  have hx := h.halfRemoveRight_eq_zero
  rw [← mem_halfRemoveRightKer, halfRemoveRightKer_eq_adjoin_qCommString
    fun _ _ => quantumFactorial_ne_zero (hgen i) _] at hx
  suffices hs : ∃ x', IsBraidTransport i hgen x x' ∧ IsBraidTransport i hgen (L j x)
      ((((c i) ^ (-D.cartan i j).toNat) * (quantumFactorial (p i) (-D.cartan i j).toNat)⁻¹) •
        (L i)^[(-D.cartan i j).toNat] (L j x')) by
    obtain ⟨y', hy, hy'⟩ := hs
    rwa [h.unique_right hy]
  clear h
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, hk, r, hr, rfl⟩ := hx
    rw [D.serreLength_eq_toNat_add_one hk, Nat.lt_succ_iff] at hr
    exact transport_remove_qCommString hij hk.symm hr
  | algebraMap a =>
    refine ⟨algebraMap K H a, isBraidTransport_algebraMap i hgen a, ?_⟩
    simp only [isBraidTransport_iff, Algebra.algebraMap_eq_smul_one, map_smul,
      SigmaDerivation.map_one, smul_zero, iterate_map_zero, map_zero]
  | add x y _ _ hx hy =>
    obtain ⟨x', hx, hx'⟩ := hx
    obtain ⟨y', hy, hy'⟩ := hy
    refine ⟨x' + y', hx.add hy, ?_⟩
    rw [map_add, map_add, iterate_map_add, smul_add]
    exact hx'.add hy'
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx, hx'⟩ := hx
    obtain ⟨y', hy, hy'⟩ := hy
    refine ⟨x' * y', hx.mul hy, ?_⟩
    have hs : L i ((σ j) x') = 0 :=
      mem_halfRemoveKer.1
        (halfScale_mem_halfRemoveKer _ (mem_halfRemoveKer.2 hx.halfRemove_eq_zero))
    rw [SigmaDerivation.leibniz, SigmaDerivation.leibniz, iterate_map_add,
      iterate_halfRemove_mul_of_left_eq_zero hs,
      SigmaDerivation.iterate_mul_of_right_eq_zero _ hy.halfRemove_eq_zero,
      smul_add, ← mul_smul_comm, ← smul_mul_assoc]
    exact ((hx.halfScale hij).mul hy').add (hx'.mul hy)

/-- `Tᵢ⁻¹` carries `(1 - qᵢ⁻²)⁻ⁿ ([n]ᵢ!)⁻¹ Rᵢⁿ Rⱼ x` to `Rⱼ x'`, for `j ≠ i` and `n = -aᵢⱼ`, where
`x'` is the transport of `x`. This is the mirror image of `IsBraidTransport.halfRemove_of_ne`. -/
theorem IsBraidTransport.halfRemoveRight_of_ne (h : IsBraidTransport i hgen x x') {j : ι}
    (hij : i ≠ j) : IsBraidTransport i hgen
      (((1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ ^ (-D.cartan i j).toNat *
          (quantumFactorial (q ^ D.symmetrizer i) (-D.cartan i j).toNat)⁻¹) •
        (TauCeti.halfRemoveRight _ _ i)^[(-D.cartan i j).toNat]
          (TauCeti.halfRemoveRight _ _ j x))
      (TauCeti.halfRemoveRight _ _ j x') := by
  have hs : Function.Semiconj (halfReverse χ hχ) (R i) (L i) := fun y ↦
    (halfRemove_halfReverse χ hχ i y).symm
  rw [← isBraidTransport_halfReverse_iff, map_smul, (hs.iterate_right _).eq,
    ← halfRemove_halfReverse, ← halfRemove_halfReverse]
  exact (isBraidTransport_halfReverse_iff.2 h).halfRemove_of_ne hij

/-! ### The augmentation -/

/-- **The braid operators preserve the counit.** -/
@[simp]
theorem counitAlgHom_braidOperator (u : U) :
    counitAlgHom D q (braidOperator hgen i u) = counitAlgHom D q u := by
  have hT : (counitAlgHom D q).comp (braidOperator hgen i : U →ₐ[K] U) = counitAlgHom D q := by
    apply hom_ext <;> intro j
    · by_cases hij : i = j
      · subst hij; simp
      · simp [braidOperator_e_of_ne hgen hij, adStringE_def, qCommString_def]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [braidOperator_f_of_ne hgen hij, adStringF_def, qCommString_def]
    · simp
  exact DFunLike.congr_fun hT u

/-- An element and its transport have the same augmentation. -/
theorem IsBraidTransport.halfAugmentation_eq (h : IsBraidTransport i hgen x x') :
    halfAugmentation _ _ x' = halfAugmentation _ _ x := by
  rw [← counitAlgHom_positiveHalf, ← counitAlgHom_positiveHalf,
    (AlgEquiv.symm_apply_eq _).1 (isBraidTransport_iff.1 h), counitAlgHom_braidOperator]

end TauCeti.QuantizedEnvelopingAlgebra
