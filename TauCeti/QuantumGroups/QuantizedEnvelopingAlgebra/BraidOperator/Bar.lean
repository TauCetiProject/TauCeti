/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Bar
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Form
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.SimpleRootFactorization

/-!
# The bar involution and the braid operators

Let `f` be Lusztig's half algebra of a Cartan datum over a field `K`, with every `qᵢ = q^(dᵢ)`
generic, and let `τ` be an endomorphism of `K` which inverts `qᵢ` and the braiding, for example one
with `τ q = q⁻¹`. The braid operator `Tᵢ⁻¹` gives an isomorphism `T : ker Rᵢ ≃ ker Lᵢ` of
subalgebras of `f`
(`TauCeti.QuantizedEnvelopingAlgebra.braidOperator_symm_positiveHalf_mem_range_positiveHalf_iff`).
It does not commute with the bar involution of `f`, which does not preserve `ker Rᵢ`.

**Theorem.** Let `π` be the projection of `f = ker Rᵢ ⊕ f θᵢ` onto `ker Rᵢ`. For `x ∈ ker Rᵢ`,
`bar (T x)` and `T (π (bar x))` are congruent modulo `θᵢ f`.

So `T` commutes with the maps which the bar involution induces on `f / f θᵢ ≃ ker Rᵢ` and
`f / θᵢ f ≃ ker Lᵢ`. This is used to transport bar-invariant bases along the braid operators. There
is no finiteness assumption on the Cartan datum.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_halfBar_eq_add_mul_of_braidOperator_symm_positiveHalf`:
  the theorem.

## Implementation notes

The elements `x` with this property contain `1`, and are stable under the operations of the
induction principle `TauCeti.halfRemoveRightKer_induction`. For the skew commutator with `θᵢ`, whose
image under `T` is a multiple of `Rᵢ`, this uses that the bar involution exchanges `Rᵢ` and `Lᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, for
  the bar involution and the braid operators. The proof here is a direct computation with the skew
  derivatives.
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
local notation "L" => halfRemove (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "R" => halfRemoveRight (cartanBraiding D q) (cartanBraiding_symm D q)
/-- The scaling `θⱼ ↦ χᵢⱼ θⱼ`. -/
local notation "σ" i => halfScale (cartanBraiding D q) (cartanBraiding_symm D q)
  (cartanBraiding D q i)
/-- The scaling `θⱼ ↦ χᵢⱼ⁻¹ θⱼ`. -/
local notation "σ'" i => halfScale (cartanBraiding D q) (cartanBraiding_symm D q)
  (cartanBraiding D q i)⁻¹
local notation "p" i => q ^ CartanDatum.symmetrizer D i

variable {hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)} {τ : K →+* K}
  {hbar : ∀ i j, τ (cartanBraiding D q i j) * cartanBraiding D q i j = 1}

local notation "ψ" => halfBar (cartanBraiding D q) (cartanBraiding_symm D q) τ hbar

variable (hgen i) in
/-- `Tᵢ⁻¹(x⁺) = x'⁺`. -/
private def Transport (x x' : H) : Prop := (braidOperator hgen i).symm (φ x) = φ x'

private theorem Transport.remove_eq_zero {x x' : H} (h : Transport i hgen x x') : L i x' = 0 :=
  (braidOperator_positiveHalf_mem_range_positiveHalf_iff hgen).1
    ⟨x, (AlgEquiv.symm_apply_eq _).1 h⟩

private theorem Transport.unique {x x' y' : H} (h : Transport i hgen x x')
    (h' : Transport i hgen x y') : x' = y' :=
  positiveHalf_injective (hgen i).of_pow.ne_zero (h.symm.trans h')

private theorem Transport.mul {x x' y y' : H} (h : Transport i hgen x x')
    (h' : Transport i hgen y y') : Transport i hgen (x * y) (x' * y') := by
  simp only [Transport, map_mul] at h h' ⊢
  rw [h, h']

private theorem Transport.add {x x' y y' : H} (h : Transport i hgen x x')
    (h' : Transport i hgen y y') : Transport i hgen (x + y) (x' + y') := by
  simp only [Transport, map_add] at h h' ⊢
  rw [h, h']

private theorem Transport.smul {x x' : H} (t : K) (h : Transport i hgen x x') :
    Transport i hgen (t • x) (t • x') := by
  simp only [Transport, map_smul] at h ⊢
  rw [h]

private theorem halfScale_inv_halfScale (hq : q ≠ 0) (x : H) : (σ' i) ((σ i) x) = x := by
  rw [← AlgHom.comp_apply, halfScale_comp_halfScale, show (χ i)⁻¹ * χ i = 1 from
    funext fun j ↦ by simp [cartanBraiding_apply, hq], halfScale_one, AlgHom.id_apply]

private theorem halfScale_halfScale_inv (hq : q ≠ 0) (x : H) : (σ i) ((σ' i) x) = x := by
  rw [← AlgHom.comp_apply, halfScale_comp_halfScale, show χ i * (χ i)⁻¹ = 1 from
    funext fun j ↦ by simp [cartanBraiding_apply, hq], halfScale_one, AlgHom.id_apply]

/-! ### The image of a generator -/

variable (D q) in
/-- `Tᵢ⁻¹(θⱼ)`, for `j ≠ i`. -/
private noncomputable def reflected (i j : ι) : H :=
  halfReverse χ hχ (qCommString (p i) (D.cartan i j) (θ i) (θ j) (-D.cartan i j).toNat)

private theorem transport_generator {j : ι} (hij : i ≠ j) :
    Transport i hgen (θ j) (reflected D q i j) := by
  simpa [Transport, reflected] using braidOperator_symm_positiveHalf_qCommString hgen hij le_rfl

/-- `Tᵢ⁻¹(θⱼ)` commutes with `θᵢ` up to a scaling. -/
private theorem reflected_mul_generator
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) {j : ι} (hij : i ≠ j) :
    reflected D q i j * θ i = θ i * (σ i) (reflected D q i j) := by
  have h := braidOperator_symm_positiveHalf_halfRemove (transport_generator (hgen := hgen) hij)
  rw [halfRemove_generator, ite_eq_right hij, map_zero, map_zero, ← map_zero φ] at h
  have h0 := (smul_eq_zero.1 (positiveHalf_injective (hgen i).of_pow.ne_zero h).symm).resolve_left
    (hgen i).sub_inv_ne_zero
  rw [← sub_eq_zero, ← halfScale_halfScale_inv (hgen i).of_pow.ne_zero (_ - _), h0, map_zero]

/-- `Tᵢ⁻¹(θⱼ)` is fixed by the bar involution modulo `θᵢ f`. -/
private theorem exists_halfBar_reflected (hτ : τ (p i) = (p i)⁻¹) (j : ι) :
    ∃ y, ψ (reflected D q i j) = reflected D q i j + θ i * y := by
  suffices h : ψ (reflected D q i j) - reflected D q i j ∈
      LinearMap.range (LinearMap.mulLeft K (θ i)) by
    obtain ⟨y, hy⟩ := h
    rw [LinearMap.mulLeft_apply] at hy
    exact ⟨y, by rw [hy, add_sub_cancel]⟩
  simp only [reflected, qCommString_def, map_sum, map_smul (halfReverse χ hχ), halfReverse_mul,
    halfReverse_quantumDividedPower, halfReverse_generator, halfBar_smul, map_mul,
    halfBar_quantumDividedPower_generator _ _ _ _ hτ, halfBar_generator]
  rw [← sum_sub_distrib]
  refine sum_mem fun r _ ↦ ?_
  rw [← sub_smul]
  cases r with
  | zero => simp
  | succ r =>
    refine Submodule.smul_mem _ _ ⟨(quantumFactorial (p i) (r + 1))⁻¹ • (θ i ^ r * (θ j *
      quantumDividedPower (p i) (θ i) ((-D.cartan i j).toNat - (r + 1)))), ?_⟩
    rw [LinearMap.mulLeft_apply, quantumDividedPower_def (n := r + 1), pow_succ']
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

/-! ### The induction -/

variable (i hgen τ hbar) in
/-- `bar (T a)` and `T (π (bar a))` are congruent modulo `θᵢ f`. -/
private def BarCompatible (a : H) : Prop :=
  ∃ a' s s' u w, Transport i hgen a a' ∧ ψ a = s + u * θ i ∧ Transport i hgen s s' ∧
    ψ a' = s' + θ i * w

private theorem BarCompatible.generator_mul (hτ : τ (p i) = (p i)⁻¹) {j : ι} (hij : i ≠ j) {a : H}
    (h : BarCompatible i hgen τ hbar a) : BarCompatible i hgen τ hbar (θ j * a) := by
  obtain ⟨a', s, s', u, w, ha, hs, hs', hw⟩ := h
  obtain ⟨y, hy⟩ := exists_halfBar_reflected (hbar := hbar) hτ j
  have hX := congrArg ψ (reflected_mul_generator hgen hij)
  rw [map_mul, map_mul, halfBar_generator] at hX
  refine ⟨_, _, _, θ j * u, y * s' + ψ ((σ i) (reflected D q i j)) * w,
    (transport_generator hij).mul ha, ?_, (transport_generator hij).mul hs', ?_⟩
  · rw [map_mul, halfBar_generator, hs, mul_add, mul_assoc]
  · rw [map_mul, hw, mul_add, ← mul_assoc _ (θ i), hX, hy]
    simp only [add_mul, mul_add, mul_assoc, add_assoc]

private theorem BarCompatible.halfAd (hτ : τ (p i) = (p i)⁻¹) {a : H}
    (h : BarCompatible i hgen τ hbar a) : BarCompatible i hgen τ hbar (halfAd χ hχ i a) := by
  obtain ⟨a', s, s', u, w, ha, hs, hs', hw⟩ := h
  have hq : q ≠ 0 := (hgen i).of_pow.ne_zero
  have hκ : τ ((p i) - (p i)⁻¹)⁻¹ = -((p i) - (p i)⁻¹)⁻¹ := by
    rw [map_inv₀, map_sub, map_inv₀, hτ, inv_inv, ← neg_sub, inv_neg]
  -- The bar involution carries `Rᵢ a'` to `Lᵢ (bar a')`, and `Lᵢ a' = 0` to `Rᵢ (bar a') = 0`.
  have hL : (σ i) (ψ (R i a')) = χ i i • (θ i * L i w) + w := by
    rw [halfScale_halfBar_halfRemoveRight, hw, map_add, hs'.remove_eq_zero, zero_add,
      SigmaDerivation.leibniz, halfRemove_generator, ite_eq_left rfl, one_mul, halfScale_generator,
      smul_mul_assoc]
  have hR : (σ' i) (R i s') = -((χ i i)⁻¹ • (θ i * (σ' i) (R i w)) + w) := by
    have h := halfScale_halfBar_halfRemove χ hχ τ hbar i a'
    rw [ha.remove_eq_zero, map_zero, map_zero, hw, map_add, halfRemoveRight_mul,
      halfRemoveRight_generator, ite_eq_left rfl, one_mul] at h
    rw [eq_neg_of_add_eq_zero_left h.symm, map_neg, map_add, halfScale_inv_halfScale hq, map_mul,
      halfScale_generator, smul_mul_assoc, Pi.inv_apply]
  have hscale : ψ ((σ' i) (R i a')) = (σ i) (ψ (R i a')) := by
    rw [halfBar_halfScale]
    congr 2
    funext j
    rw [Pi.inv_apply, map_inv₀, eq_comm, ← mul_eq_one_iff_eq_inv₀, mul_comm, hbar]
    exact left_ne_zero_of_mul_eq_one (hbar i j)
  refine ⟨_, _, _, θ i * u + (σ i) s - ψ ((σ i) a), ((p i) - (p i)⁻¹)⁻¹ •
    ((χ i i)⁻¹ • (σ' i) (R i w) - χ i i • L i w), braidOperator_symm_positiveHalf_halfAd ha, ?_,
    braidOperator_symm_positiveHalf_halfAd hs', ?_⟩
  · rw [halfAd_apply, halfAd_apply, map_sub, map_mul, map_mul, halfBar_generator, hs]
    simp only [mul_add, sub_mul, add_mul, mul_assoc]
    abel
  · rw [halfBar_smul, hκ, hscale, hL, hR]
    simp only [mul_smul_comm, mul_sub]
    module

private theorem barCompatible_of_mem_halfRemoveRightKer (hτ : τ (p i) = (p i)⁻¹) {a : H}
    (ha : a ∈ halfRemoveRightKer χ hχ i) : BarCompatible i hgen τ hbar a := by
  have h1 : Transport i hgen 1 1 := by simp only [Transport, map_one]
  induction ha using halfRemoveRightKer_induction with
  | one => exact ⟨1, 1, 1, 0, 0, h1, by simp, h1, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨a', s, s', u, w, ha, hs, hs', hw⟩ := iha
    obtain ⟨b', t, t', u', w', hb, ht, ht', hw'⟩ := ihb
    refine ⟨_, _, _, u + u', w + w', ha.add hb, ?_, hs'.add ht', ?_⟩
    · rw [map_add, hs, ht, add_mul]; abel
    · rw [map_add, hw, hw', mul_add]; abel
  | smul t a _ ih =>
    obtain ⟨a', s, s', u, w, ha, hs, hs', hw⟩ := ih
    refine ⟨_, _, _, τ t • u, τ t • w, ha.smul t, ?_, hs'.smul (τ t), ?_⟩
    · rw [halfBar_smul, hs, smul_add, smul_mul_assoc]
    · rw [halfBar_smul, hw, smul_add, mul_smul_comm]
  | halfAd a _ ih => exact ih.halfAd hτ
  | generator_mul j hj a _ ih => exact ih.generator_mul hτ hj

/-- **The bar involution and the braid operators.** Let `Tᵢ⁻¹` carry the images in `U⁺` of `x` and
`s` to those of `x'` and `s'`, and let `bar x = s + u θᵢ`; that is, `s` is the projection of `bar x`
to `ker Rᵢ` along `f θᵢ`. Then `bar x'` is congruent to `s'` modulo `θᵢ f`. -/
theorem exists_halfBar_eq_add_mul_of_braidOperator_symm_positiveHalf
    (hτ : τ (q ^ D.symmetrizer i) = (q ^ D.symmetrizer i)⁻¹)
    {x x' s s' u : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : (braidOperator hgen i).symm (positiveHalf D q x) = positiveHalf D q x')
    (hs : (braidOperator hgen i).symm (positiveHalf D q s) = positiveHalf D q s')
    (h : halfBar _ _ τ hbar x = s + u * θ i) :
    ∃ w, halfBar _ _ τ hbar x' = s' + θ i * w := by
  have hker {y y' : H} (hy : Transport i hgen y y') : y ∈ halfRemoveRightKer χ hχ i :=
    mem_halfRemoveRightKer.2
      ((braidOperator_symm_positiveHalf_mem_range_positiveHalf_iff hgen).1 ⟨y', hy.symm⟩)
  obtain ⟨y', t, t', v, w, hy, ht, ht', hw⟩ :=
    barCompatible_of_mem_halfRemoveRightKer (hgen := hgen) (hbar := hbar) hτ (hker hx)
  obtain rfl := Transport.unique hx hy
  have hst : s - t = (v - u) * θ i := by
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, ← h, ht, add_comm]
  have h0 := mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer
    (hst ▸ sub_mem (hker hs) (hker ht'))
  obtain rfl := sub_eq_zero.1 (hst.trans h0)
  obtain rfl := Transport.unique hs ht'
  exact ⟨w, hw⟩

end TauCeti.QuantizedEnvelopingAlgebra
