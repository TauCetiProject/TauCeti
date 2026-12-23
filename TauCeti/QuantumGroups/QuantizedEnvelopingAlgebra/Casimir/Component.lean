/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.CanonicalElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.InverseHalves
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding

/-!
# The components of the quantum Casimir

Let `U = QuantizedEnvelopingAlgebra D q` with `q ≠ 0` and no `qᵢ² = 1`. For a degree
`γ = ∑ nᵢ αᵢ`, let `Θ_γ = ∑_b b* ⊗ b` be the canonical element of Lusztig's form for the inverse
braiding, with generator norms `(qᵢ - qᵢ⁻¹)⁻¹`. The component of degree `γ` of the quantum Casimir
is

`Ω_γ = q^(2(ρ, γ) - (γ, γ)) ∑_b (b*)⁻ K_γ b⁺`,

where `x ↦ x⁺` and `x ↦ x⁻` send `θᵢ` to `Eᵢ` and `Fᵢ`, `K_γ = ∏ Kᵢ^(nᵢ)` and `(ρ, αᵢ) = dᵢ`. The
quantum Casimir itself is the infinite sum of the `Ω_γ`, corrected by a scalar on each weight space.
This file proves that commuting `Ω_γ` with `Eᵢ` and `Fᵢ` telescopes in `γ`: there are elements
`T_γ` and `T'_γ` with

`Eᵢ Ω_(γ + αᵢ) = T_(γ + αᵢ) - T_γ + Ω_γ Kᵢ² Eᵢ`,
`Ω_(γ + αᵢ) Fᵢ = T'_(γ + αᵢ) - T'_γ + Fᵢ Ω_γ Kᵢ²`,

while `Eᵢ Ω_γ = T_γ` and `Ω_γ Fᵢ = T'_γ` if `αᵢ` does not occur in `γ`. Where the sum over `γ` is
finite, `Eᵢ Ω = Ω Kᵢ² Eᵢ` and `Ω Fᵢ = Fᵢ Ω Kᵢ²` follow. No finite-type hypothesis is made.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.casimirComponent`: the element `Ω_γ`.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirRaise`,
  `TauCeti.QuantizedEnvelopingAlgebra.casimirLower`: the elements `T_γ` and `T'_γ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.casimirComponent_eq_sum`: the formula for `Ω_γ` in any basis.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirComponent_mem_gradedPiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.casimirRaise_mem_gradedPiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.casimirLower_mem_gradedPiece`: `Ω_γ`, `T_γ` and `T'_γ` have
  degrees `0`, `αᵢ` and `-αᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.e_mul_casimirComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.casimirComponent_mul_f`: the telescoping identities.
* `TauCeti.QuantizedEnvelopingAlgebra.commute_k_casimirComponent`: `Ω_γ` commutes with the torus.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirComponent_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.casimirRaise_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.casimirLower_smul_eq_zero`: the vectors killed by `Ω_γ`,
  `T_γ` and `T'_γ` include those killed by a component of the positive half.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §6.1.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*, §4,
  arXiv:1506.00826.
-/

public section

open Module TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "H" => Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "θ" => halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "L" => halfRemove (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "R" => halfRemoveRight (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "ℋ" => halfGradedPiece (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "deg" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
local notation "𝔥" => D.simpleTorus
local notation "𝔨" => D.degreeTorus
local notation "𝔠" => fun i => (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹

local notation "P" => positiveHalfInv D
local notation "N" => negativeHalfInv D

/-- The linear map `a ⊗ b ↦ N(a) K_y P(b)`. -/
private noncomputable def place (y : Y) : H ⊗[K] H →ₗ[K] U :=
  LinearMap.mul' K U ∘ₗ TensorProduct.map
    (LinearMap.mulRight K (k D q y) ∘ₗ (N hq).toLinearMap) (P hq).toLinearMap

private theorem place_tmul (y : Y) (a b : H) :
    place hq y (a ⊗ₜ b) = N hq a * k D q y * P hq b := by simp [place]

/-- Moving `Eᵢ` past `N(a) K_y P(b)`. -/
private theorem e_mul_place (i : ι) (y : Y) (t : H ⊗[K] H) :
    e D q i * place hq y t =
      q ^ (-D.pairing (D.root i) y) • place hq y ((LinearMap.mulLeft K (θ i)).lTensor H t) +
        (place hq (𝔥 i + y)
            ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • (R i).rTensor H t) -
          k D q (-𝔥 i) * place hq y
            ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
              (L i).toLinearMap.rTensor H t)) := by
  induction t with
  | add s t hs ht => simp only [mul_add, map_add, hs, ht, smul_add]; abel
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, map_smul, place_tmul,
      LinearMap.mulLeft_apply, map_mul, positiveHalfInv_generator]
    rw [← mul_assoc, ← mul_assoc, e_mul_negativeHalfInv, simpleK_def, simpleKInv_def,
      add_mul, add_mul, mul_assoc (N hq a), e_mul_k]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, mul_assoc,
      k_mul_k_assoc, SigmaDerivation.coe_toLinearMap]

/-- Moving `Fᵢ` past `N(a) K_y P(b)`. -/
private theorem place_mul_f (i : ι) (y : Y) (t : H ⊗[K] H) :
    place hq y t * f D q i =
      q ^ (-D.pairing (D.root i) y) • place hq y ((LinearMap.mulRight K (θ i)).rTensor H t) +
        (place hq (𝔥 i + y)
            ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • (L i).toLinearMap.lTensor H t) -
          place hq y
            ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
              (R i).lTensor H t) * k D q (-𝔥 i)) := by
  induction t with
  | add s t hs ht => simp only [add_mul, map_add, hs, ht, smul_add]; abel
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, map_smul, place_tmul,
      LinearMap.mulRight_apply, map_mul, negativeHalfInv_generator]
    rw [mul_assoc, positiveHalfInv_mul_f, simpleK_def, simpleKInv_def, mul_add, ← mul_assoc,
      mul_assoc (N hq a), k_mul_f]
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, smul_sub, mul_assoc,
      k_mul_k_assoc, add_comm y, SigmaDerivation.coe_toLinearMap]

/-! ### The canonical element in `U` -/

omit [DecidableEq ι] in
include hq hq2 in
private theorem isUnit_norm (i : ι) : IsUnit (𝔠 i) := by
  have hqi : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  exact (inv_ne_zero (sub_ne_zero.mpr fun h =>
    hq2 i (by rw [sq]; exact (mul_eq_one_iff_eq_inv₀ hqi).mpr h))).isUnit

local notation "Θ" => halfCanonicalElement (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
  (fun i => (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹) (isUnit_norm hq hq2)

/-- `⟨γ, y⟩` for a degree `γ`. -/
private noncomputable abbrev dp (D : CartanDatum ι X Y) (γ : ι →₀ ℕ) (y : Y) : ℤ :=
  D.pairing (Finsupp.linearCombination ℤ D.root (deg γ)) y

private theorem k_mul_place (y z : Y) (γ : ι →₀ ℕ) (g : H →ₗ[K] H) :
    k D q z * place hq y (g.lTensor H (Θ γ)) =
      q ^ (-dp D γ z) • place hq (z + y) (g.lTensor H (Θ γ)) := by
  classical
  rw [halfCanonicalElement_eq_sum _ (Module.finBasis K (ℋ γ))]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum, LinearMap.lTensor_tmul, place_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc,
    k_mul_of_mem_gradedPiece z (negativeHalfInv_mem_gradedPiece hq (Subtype.property _)),
    map_neg, map_neg, LinearMap.neg_apply, smul_mul_assoc, smul_mul_assoc, mul_assoc (N hq _),
    k_mul_k]

private theorem place_mul_k (y z : Y) (γ : ι →₀ ℕ) (g : H →ₗ[K] H) :
    place hq y (g.rTensor H (Θ γ)) * k D q z =
      q ^ (-dp D γ z) • place hq (y + z) (g.rTensor H (Θ γ)) := by
  classical
  rw [halfCanonicalElement_eq_sum _ (Module.finBasis K (ℋ γ))]
  simp only [map_sum, Finset.sum_mul, Finset.smul_sum, LinearMap.rTensor_tmul, place_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,
    mul_k_of_mem_gradedPiece z (positiveHalfInv_mem_gradedPiece hq (Subtype.property _)),
    mul_smul_comm, ← mul_assoc, mul_assoc (N hq _), k_mul_k]

private theorem place_mulRight (i : ι) (y : Y) (t : H ⊗[K] H) :
    place hq y ((LinearMap.mulRight K (θ i)).lTensor H t) = place hq y t * e D q i := by
  induction t with
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]
  | tmul a b => simp [place_tmul, positiveHalfInv_generator, mul_assoc]

private theorem place_mulLeft (i : ι) (y : Y) (t : H ⊗[K] H) :
    place hq y ((LinearMap.mulLeft K (θ i)).rTensor H t) = f D q i * place hq y t := by
  induction t with
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | tmul a b => simp [place_tmul, negativeHalfInv_generator, mul_assoc]

/-- The component `Ω_γ = q^(2(ρ, γ) - (γ, γ)) ∑_b (b*)⁻ K_γ b⁺` of the quantum Casimir.
The exponent is `2 * D.kashiwaraExponent γ`, by `CartanDatum.two_mul_kashiwaraExponent`. -/
noncomputable def casimirComponent (γ : ι →₀ ℕ) : U :=
  q ^ (2 * D.kashiwaraExponent γ) • place hq (𝔨 γ) (Θ γ)

/-- The element `T_γ = q^(2(ρ, γ) - (γ, γ) - (αᵢ, γ)) ∑_b (b*)⁻ K_γ Eᵢ b⁺`. -/
noncomputable def casimirRaise (i : ι) (γ : ι →₀ ℕ) : U :=
  q ^ (2 * D.kashiwaraExponent γ - dp D γ (𝔥 i)) •
    place hq (𝔨 γ) ((LinearMap.mulLeft K (θ i)).lTensor H (Θ γ))

/-- The element `T'_γ = q^(2(ρ, γ) - (γ, γ) - (αᵢ, γ)) ∑_b (b*)⁻ Fᵢ K_γ b⁺`. -/
noncomputable def casimirLower (i : ι) (γ : ι →₀ ℕ) : U :=
  q ^ (2 * D.kashiwaraExponent γ - dp D γ (𝔥 i)) •
    place hq (𝔨 γ) ((LinearMap.mulRight K (θ i)).rTensor H (Θ γ))

@[simp]
theorem casimirComponent_zero : casimirComponent hq hq2 (0 : ι →₀ ℕ) = (1 : U) := by
  simp [casimirComponent, place_tmul]

/-- `Ω_γ` is computed by every basis `b` of the degree-`γ` component of the half algebra, with the
dual basis `b*` for Lusztig's form. The generator norms of the form are units by `hq2`, so `hc`
always holds. -/
theorem casimirComponent_eq_sum
    (hc : ∀ i, IsUnit (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹)
    {γ : ι →₀ ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis κ K (halfGradedPiece (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) γ)) :
    casimirComponent hq hq2 γ = q ^ (2 * D.kashiwaraExponent γ) •
      ∑ j, negativeHalfInv D hq
          (((halfPairingWithNorms (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) 𝔠).restrict
            (halfGradedPiece _ _ γ)).dualBasis
              (halfPairingWithNorms_restrict_nondegenerate _ _ _ hc γ) b j) *
        k D q (D.degreeTorus γ) * positiveHalfInv D hq (b j) := by
  rw [casimirComponent, halfCanonicalElement_eq_sum hc b, map_sum]
  simp only [place_tmul]

/-- Membership of `(g ⊗ h) Θ_γ`, placed in `U`, in a submodule. -/
private theorem place_map_mem (y : Y) {γ : ι →₀ ℕ} {g h : H →ₗ[K] H} {S : Submodule K U}
    (hS : ∀ a ∈ ℋ γ, ∀ b ∈ ℋ γ, N hq (g a) * k D q y * P hq (h b) ∈ S) :
    place hq y (TensorProduct.map g h (Θ γ)) ∈ S := by
  classical
  rw [halfCanonicalElement_eq_sum _ (Module.finBasis K (ℋ γ))]
  simp only [map_sum, TensorProduct.map_tmul, place_tmul]
  exact Submodule.sum_mem _ fun j _ => hS _ (Subtype.property _) _ (Subtype.property _)

/-- `Ω_γ` has degree `0`. -/
theorem casimirComponent_mem_gradedPiece (γ : ι →₀ ℕ) :
    casimirComponent hq hq2 γ ∈ gradedPiece D q 0 := by
  have h := place_map_mem hq hq2 (𝔨 γ) (γ := γ) (g := LinearMap.id) (h := LinearMap.id)
    (S := gradedPiece D q 0) fun a ha b hb => by
      simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded
        (negativeHalfInv_mem_gradedPiece hq ha) (k_mem_gradedPiece (𝔨 γ)))
        (positiveHalfInv_mem_gradedPiece hq hb)
  rw [TensorProduct.map_id, LinearMap.id_apply] at h
  exact Submodule.smul_mem _ _ h

/-- `T_γ` has degree `αᵢ`. -/
theorem casimirRaise_mem_gradedPiece (i : ι) (γ : ι →₀ ℕ) :
    casimirRaise hq hq2 i γ ∈ gradedPiece D q (Finsupp.single i 1) := by
  rw [casimirRaise, LinearMap.lTensor_def]
  refine Submodule.smul_mem _ _ (place_map_mem hq hq2 _ fun a ha b hb => ?_)
  rw [LinearMap.mulLeft_apply, map_mul, positiveHalfInv_generator]
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (negativeHalfInv_mem_gradedPiece hq ha) (k_mem_gradedPiece (𝔨 γ)))
    (SetLike.mul_mem_graded (e_mem_gradedPiece i) (positiveHalfInv_mem_gradedPiece hq hb))
  rwa [add_zero, add_comm (Finsupp.single i 1), neg_add_cancel_left] at h

/-- `T'_γ` has degree `-αᵢ`. -/
theorem casimirLower_mem_gradedPiece (i : ι) (γ : ι →₀ ℕ) :
    casimirLower hq hq2 i γ ∈ gradedPiece D q (-Finsupp.single i 1) := by
  rw [casimirLower, LinearMap.rTensor_def]
  refine Submodule.smul_mem _ _ (place_map_mem hq hq2 _ fun a ha b hb => ?_)
  rw [LinearMap.mulRight_apply, map_mul, negativeHalfInv_generator]
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (negativeHalfInv_mem_gradedPiece hq ha) (f_mem_gradedPiece i))
    (k_mem_gradedPiece (𝔨 γ))) (positiveHalfInv_mem_gradedPiece hq hb)
  rwa [add_zero, neg_add_cancel_comm] at h

private theorem place_add (γ : ι →₀ ℕ) (y z : Y) :
    place hq (y + z) (Θ γ) = q ^ dp D γ z • (place hq y (Θ γ) * k D q z) := by
  have h := place_mul_k hq hq2 y z γ LinearMap.id
  rw [LinearMap.rTensor_id, LinearMap.id_apply] at h
  rw [h, smul_smul, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, one_smul]

/-- **`Eᵢ Ω_(γ + αᵢ) = T_(γ + αᵢ) - T_γ + Ω_γ Kᵢ² Eᵢ`.** -/
theorem e_mul_casimirComponent (i : ι) (γ : ι →₀ ℕ) :
    e D q i * casimirComponent hq hq2 (γ + Finsupp.single i 1) =
      casimirRaise hq hq2 i (γ + Finsupp.single i 1) - casimirRaise hq hq2 i γ +
        casimirComponent hq hq2 γ * k D q (2 • 𝔥 i) * e D q i := by
  -- `2 c(γ + αᵢ) = 2 c(γ) - 2 (αᵢ, γ)`
  have he : 2 * D.kashiwaraExponent (γ + Finsupp.single i 1) =
      2 * D.kashiwaraExponent γ - 2 * dp D γ (𝔥 i) := by
    rw [add_comm γ, D.kashiwaraExponent_single_add, ← D.pairing_linearCombination_root_simpleTorus,
      mul_sub]
  have hs := (D.pairing_linearCombination_root_simpleTorus (γ + Finsupp.single i 1) i).symm
  have hR := rTensor_halfRemoveRight_halfCanonicalElement (χ := cartanBraiding D q⁻¹)
    (hχ := cartanBraiding_symm D q⁻¹) (isUnit_norm hq hq2) γ i
  have hL := rTensor_halfRemove_halfCanonicalElement (χ := cartanBraiding D q⁻¹)
    (hχ := cartanBraiding_symm D q⁻¹) (isUnit_norm hq hq2) γ i
  have hy : 𝔥 i + 𝔨 (γ + Finsupp.single i 1) = 𝔨 γ + 2 • 𝔥 i := by
    rw [D.degreeTorus_add, D.degreeTorus_single]; module
  have hy' : -𝔥 i + 𝔨 (γ + Finsupp.single i 1) = 𝔨 γ := by
    rw [D.degreeTorus_add, D.degreeTorus_single]; module
  -- move `Eᵢ` past `Θ_(γ + αᵢ)` and replace the skew derivatives by multiplications on `Θ_γ`
  rw [casimirComponent, mul_smul_comm, e_mul_place, hR, hL]
  -- collect the torus elements
  rw [k_mul_place hq hq2, place_mulRight, hy, hy', place_add hq hq2]
  rw [casimirRaise, casimirRaise, casimirComponent, hs, he]
  simp only [smul_add, smul_sub, smul_smul, smul_mul_assoc, ← zpow_add₀ hq, map_neg, neg_neg,
    map_nsmul, nsmul_eq_mul]
  -- `2 (αᵢ, γ)` cancels in the power of `q` before `Ω_γ`, and `(αᵢ, γ)` in the one before `T_γ`
  have h₁ (a b : ℤ) : a - 2 * b + 2 * b = a := by ring
  have h₂ (a b : ℤ) : a - 2 * b + b = a - b := by ring
  simp only [Nat.cast_ofNat, h₁, h₂, ← sub_eq_add_neg]
  module

/-- **`Ω_(γ + αᵢ) Fᵢ = T'_(γ + αᵢ) - T'_γ + Fᵢ Ω_γ Kᵢ²`.** -/
theorem casimirComponent_mul_f (i : ι) (γ : ι →₀ ℕ) :
    casimirComponent hq hq2 (γ + Finsupp.single i 1) * f D q i =
      casimirLower hq hq2 i (γ + Finsupp.single i 1) - casimirLower hq hq2 i γ +
        f D q i * casimirComponent hq hq2 γ * k D q (2 • 𝔥 i) := by
  -- `2 c(γ + αᵢ) = 2 c(γ) - 2 (αᵢ, γ)`
  have he : 2 * D.kashiwaraExponent (γ + Finsupp.single i 1) =
      2 * D.kashiwaraExponent γ - 2 * dp D γ (𝔥 i) := by
    rw [add_comm γ, D.kashiwaraExponent_single_add, ← D.pairing_linearCombination_root_simpleTorus,
      mul_sub]
  have hs := (D.pairing_linearCombination_root_simpleTorus (γ + Finsupp.single i 1) i).symm
  have hR := lTensor_halfRemoveRight_halfCanonicalElement (χ := cartanBraiding D q⁻¹)
    (hχ := cartanBraiding_symm D q⁻¹) (isUnit_norm hq hq2) γ i
  have hL := lTensor_halfRemove_halfCanonicalElement (χ := cartanBraiding D q⁻¹)
    (hχ := cartanBraiding_symm D q⁻¹) (isUnit_norm hq hq2) γ i
  have hy : 𝔥 i + 𝔨 (γ + Finsupp.single i 1) = 𝔨 γ + 2 • 𝔥 i := by
    rw [D.degreeTorus_add, D.degreeTorus_single]; module
  have hy' : 𝔨 (γ + Finsupp.single i 1) + -𝔥 i = 𝔨 γ := by
    rw [D.degreeTorus_add, D.degreeTorus_single]; module
  -- move `Fᵢ` past `Θ_(γ + αᵢ)` and replace the skew derivatives by multiplications on `Θ_γ`
  rw [casimirComponent, smul_mul_assoc, place_mul_f, hL, hR]
  -- collect the torus elements
  rw [place_mul_k hq hq2, place_mulLeft, hy, hy', place_add hq hq2]
  rw [casimirLower, casimirLower, casimirComponent, hs, he]
  simp only [smul_add, smul_sub, smul_smul, smul_mul_assoc, mul_smul_comm, mul_assoc,
    ← zpow_add₀ hq, map_neg, neg_neg, map_nsmul, nsmul_eq_mul]
  -- `2 (αᵢ, γ)` cancels in the power of `q` before `Ω_γ`, and `(αᵢ, γ)` in the one before `T'_γ`
  have h₁ (a b : ℤ) : a - 2 * b + 2 * b = a := by ring
  have h₂ (a b : ℤ) : a - 2 * b + b = a - b := by ring
  simp only [Nat.cast_ofNat, h₁, h₂, ← sub_eq_add_neg]
  module

/-- `Eᵢ Ω_γ = T_γ` when `αᵢ` does not occur in `γ`. -/
theorem e_mul_casimirComponent_of_eq_zero {i : ι} {γ : ι →₀ ℕ} (hγ : γ i = 0) :
    e D q i * casimirComponent hq hq2 γ = casimirRaise hq hq2 i γ := by
  rw [casimirComponent, mul_smul_comm, e_mul_place,
    rTensor_halfRemoveRight_halfCanonicalElement_eq_zero (isUnit_norm hq hq2) hγ,
    rTensor_halfRemove_halfCanonicalElement_eq_zero (isUnit_norm hq hq2) hγ,
    ← D.pairing_linearCombination_root_simpleTorus,
    casimirRaise]
  simp [dp, smul_smul, zpow_sub₀ hq, div_eq_mul_inv]

/-- `Ω_γ Fᵢ = T'_γ` when `αᵢ` does not occur in `γ`. -/
theorem casimirComponent_mul_f_of_eq_zero {i : ι} {γ : ι →₀ ℕ} (hγ : γ i = 0) :
    casimirComponent hq hq2 γ * f D q i = casimirLower hq hq2 i γ := by
  rw [casimirComponent, smul_mul_assoc, place_mul_f,
    lTensor_halfRemoveRight_halfCanonicalElement_eq_zero (isUnit_norm hq hq2) hγ,
    lTensor_halfRemove_halfCanonicalElement_eq_zero (isUnit_norm hq hq2) hγ,
    ← D.pairing_linearCombination_root_simpleTorus,
    casimirLower]
  simp [dp, smul_smul, zpow_sub₀ hq, div_eq_mul_inv]

/-- `Ω_γ` commutes with the torus. -/
theorem commute_k_casimirComponent (y : Y) (γ : ι →₀ ℕ) :
    Commute (k D q y) (casimirComponent hq hq2 γ) := by
  have h₁ := k_mul_place hq hq2 (𝔨 γ) y γ LinearMap.id
  have h₂ := place_mul_k hq hq2 (𝔨 γ) y γ LinearMap.id
  rw [LinearMap.lTensor_id, LinearMap.id_apply] at h₁
  rw [LinearMap.rTensor_id, LinearMap.id_apply] at h₂
  rw [commute_iff_eq, casimirComponent, mul_smul_comm, smul_mul_assoc, h₁, h₂, add_comm y]

/-! ### Vanishing on vectors killed by a component of the positive half -/

section Vanishing

variable {M : Type*} [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]

private theorem place_smul_eq_zero (y : Y) (γ : ι →₀ ℕ) (g h : H →ₗ[K] H) {m : M}
    (hm : ∀ b ∈ ℋ γ, P hq (h b) • m = 0) :
    place hq y (TensorProduct.map g h (Θ γ)) • m = 0 := by
  classical
  rw [halfCanonicalElement_eq_sum _ (Module.finBasis K (ℋ γ))]
  simp only [map_sum, Finset.sum_smul, TensorProduct.map_tmul, place_tmul]
  exact Finset.sum_eq_zero fun j _ => by rw [mul_smul, hm _ (Subtype.property _), smul_zero]

private theorem P_smul_eq_zero {γ : ι →₀ ℕ} {m : M}
    (hm : ∀ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ, positiveHalf D q x • m = 0)
    {x : H} (hx : x ∈ ℋ γ) : P hq x • m = 0 := by
  rw [positiveHalfInv_apply]
  exact hm _ (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx)

variable [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- `Ω_γ` kills every vector killed by the degree-`γ` component of the positive half. -/
theorem casimirComponent_smul_eq_zero {γ : ι →₀ ℕ} {m : M}
    (hm : ∀ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ, positiveHalf D q x • m = 0) :
    casimirComponent hq hq2 γ • m = 0 := by
  have h := place_smul_eq_zero hq hq2 (𝔨 γ) γ LinearMap.id LinearMap.id
    fun b hb => P_smul_eq_zero hq hm hb
  rw [TensorProduct.map_id, LinearMap.id_apply] at h
  rw [casimirComponent, smul_assoc, h, smul_zero]

/-- `T_γ` kills every vector killed by the degree-`(γ + αᵢ)` component of the positive half. -/
theorem casimirRaise_smul_eq_zero {i : ι} {γ : ι →₀ ℕ} {m : M}
    (hm : ∀ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) (γ + Finsupp.single i 1),
      positiveHalf D q x • m = 0) :
    casimirRaise hq hq2 i γ • m = 0 := by
  have h := place_smul_eq_zero hq hq2 (𝔨 γ) γ LinearMap.id (LinearMap.mulLeft K (θ i))
    (m := m) fun b hb => P_smul_eq_zero hq hm <| by
      rw [LinearMap.mulLeft_apply, add_comm γ]
      exact SetLike.mul_mem_graded (halfGenerator_mem_halfGradedPiece _ _ i) hb
  rw [casimirRaise, smul_assoc, LinearMap.lTensor_def, h, smul_zero]

/-- `T'_γ` kills every vector killed by the degree-`γ` component of the positive half. -/
theorem casimirLower_smul_eq_zero {i : ι} {γ : ι →₀ ℕ} {m : M}
    (hm : ∀ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ, positiveHalf D q x • m = 0) :
    casimirLower hq hq2 i γ • m = 0 := by
  have h := place_smul_eq_zero hq hq2 (𝔨 γ) γ (LinearMap.mulRight K (θ i)) LinearMap.id
    fun b hb => P_smul_eq_zero hq hm hb
  rw [casimirLower, smul_assoc, LinearMap.rTensor_def, h, smul_zero]

end Vanishing

end TauCeti.QuantizedEnvelopingAlgebra
