/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.CanonicalElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.InverseHalves
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The quasi-R-matrix

Let `U = QuantizedEnvelopingAlgebra D q` over a field, with `q ≠ 0` and no `qᵢ² = 1`. For a degree
`ν = ∑ nᵢ αᵢ` this file defines the component `Θ_ν ∈ U⁻_(-ν) ⊗ U⁺_ν` of the quasi-R-matrix
`Θ = ∑_ν Θ_ν`. It is the image of the canonical element of Lusztig's form for the inverse braiding,
with generator norms `(qᵢ - qᵢ⁻¹)⁻¹`. So `Θ_0 = 1 ⊗ 1` and `Θ_(αᵢ) = (qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ`.

The sum `Θ` is infinite in general, so its properties are stated degree by degree in the second
factor. Let `Δ'` be given on generators by `Δ'(Eᵢ) = Eᵢ ⊗ 1 + Kᵢ⁻¹ ⊗ Eᵢ`,
`Δ'(Fᵢ) = Fᵢ ⊗ Kᵢ + 1 ⊗ Fᵢ` and `Δ'(K_y) = K_y ⊗ K_y`. We prove `Θ Δ(u) = Δ'(u) Θ` for each
generator `u`, and the formulas for `(1 ⊗ Δ) Θ` and `(Δ ⊗ 1) Θ` used for the hexagon identities of
the braiding built from `Θ`. The Cartan datum is arbitrary.

This `Θ` is normalized to be the inverse of Lusztig's quasi-R-matrix, whose component of degree `αᵢ`
is `-(qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ`. The inverse is not discussed here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent`: the component `Θ_ν`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_single`: the components of degree `0` and
  `αᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_mem`: `Θ_ν ∈ U_(-ν) ⊗ U_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_mul_comul_e`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiRComponent_mul_comul_f`,
  `TauCeti.QuantizedEnvelopingAlgebra.commute_k_quasiRComponent`: the identity `Θ Δ(u) = Δ'(u) Θ`
  for `u = Eᵢ, Fᵢ, K_y`. The degrees in which `αᵢ` does not occur are treated by
  `TauCeti.QuantizedEnvelopingAlgebra.commute_e_quasiRComponent` and
  `TauCeti.QuantizedEnvelopingAlgebra.commute_f_quasiRComponent`.
* `TauCeti.QuantizedEnvelopingAlgebra.lTensor_comul_quasiRComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.rTensor_comul_quasiRComponent`: the coproduct formulas.

## Implementation notes

An element of `f ⊗ V` whose first factor is killed by the augmentation and by every skew derivative
`Lᵢ` is zero. On `Θ_ν`, the operator `Lᵢ ⊗ 1` is left multiplication by `θᵢ` on the second factor of
`Θ_(ν - αᵢ)`. The two coproduct formulas therefore follow by induction on `ν`, by comparing the skew
derivatives of the two sides (`place_eq_sum`). The coproduct of the half algebra is not used.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 4.
-/

public section

open Finset TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "H" => Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "θ" => halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "L" => halfRemove (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "R" => halfRemoveRight (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "ℋ" => halfGradedPiece (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "σ" i => halfScale (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
  (cartanBraiding D q⁻¹ i)
local notation "aug" => halfAugmentation (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "c" i => (q ^ CartanDatum.symmetrizer D i - (q ^ CartanDatum.symmetrizer D i)⁻¹)⁻¹

omit [DecidableEq ι] in
include hq hq2 in
private theorem isUnit_norm (i : ι) : IsUnit (c i) := by
  have hqi : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  exact (inv_ne_zero (sub_ne_zero.mpr fun h =>
    hq2 i (by rw [sq]; exact (mul_eq_one_iff_eq_inv₀ hqi).mpr h))).isUnit

local notation "Θ₀" => halfCanonicalElement (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
  (fun i => c i) (isUnit_norm hq hq2)

/-- The component `Θ_ν ∈ U⁻_(-ν) ⊗ U⁺_ν` of the quasi-R-matrix. -/
noncomputable def quasiRComponent (ν : ι →₀ ℕ) : U ⊗[K] U :=
  Algebra.TensorProduct.map (negativeHalfInv D hq) (positiveHalfInv D hq) (Θ₀ ν)

/-- `Θ_ν` is the image of the canonical element of the form for the inverse braiding with generator
norms `(qᵢ - qᵢ⁻¹)⁻¹`. -/
theorem quasiRComponent_def (hc : ∀ i, IsUnit (c i)) (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν = Algebra.TensorProduct.map (negativeHalfInv D hq)
      (positiveHalfInv D hq) (halfCanonicalElement (cartanBraiding D q⁻¹)
        (cartanBraiding_symm D q⁻¹) (fun i => c i) hc ν) := (rfl)

local notation "Φ" => Algebra.TensorProduct.map (negativeHalfInv D hq) (positiveHalfInv D hq)

@[simp]
theorem quasiRComponent_zero : quasiRComponent hq hq2 0 = 1 := by
  rw [quasiRComponent, halfCanonicalElement_zero, ← Algebra.TensorProduct.one_def, map_one]

/-! ### The intertwining property -/

private theorem e_mul_map (i : ι) (t : H ⊗[K] H) :
    (e D q i ⊗ₜ[K] 1) * Φ t = Φ t * (e D q i ⊗ₜ[K] 1) +
      (Φ ((c i) • (R i).rTensor H t) * (simpleK D q i ⊗ₜ[K] 1) -
        (simpleKInv D q i ⊗ₜ[K] 1) * Φ ((c i) • (L i).toLinearMap.rTensor H t)) := by
  induction t with
  | add s t hs ht => simp only [mul_add, add_mul, map_add, hs, ht, smul_add]; abel
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, e_mul_negativeHalfInv,
      TensorProduct.add_tmul, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul',
      smul_mul_assoc, mul_smul_comm, smul_sub]
    rfl

private theorem map_mul_f (i : ι) (t : H ⊗[K] H) :
    Φ t * (1 ⊗ₜ[K] f D q i) = (1 ⊗ₜ[K] f D q i) * Φ t +
      ((1 ⊗ₜ[K] simpleK D q i) * Φ ((c i) • (L i).toLinearMap.lTensor H t) -
        Φ ((c i) • (R i).lTensor H t) * (1 ⊗ₜ[K] simpleKInv D q i)) := by
  induction t with
  | add s t hs ht => simp only [mul_add, add_mul, map_add, hs, ht, smul_add]; abel
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, positiveHalfInv_mul_f,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      smul_mul_assoc, mul_smul_comm, smul_sub]
    rfl

private theorem map_lTensor_mulLeft (i : ι) (t : H ⊗[K] H) :
    Φ ((LinearMap.mulLeft K (θ i)).lTensor H t) = (1 ⊗ₜ[K] e D q i) * Φ t := by
  induction t with
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | tmul a b => simp

private theorem map_lTensor_mulRight (i : ι) (t : H ⊗[K] H) :
    Φ ((LinearMap.mulRight K (θ i)).lTensor H t) = Φ t * (1 ⊗ₜ[K] e D q i) := by
  induction t with
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]
  | tmul a b => simp

private theorem map_rTensor_mulLeft (i : ι) (t : H ⊗[K] H) :
    Φ ((LinearMap.mulLeft K (θ i)).rTensor H t) = (f D q i ⊗ₜ[K] 1) * Φ t := by
  induction t with
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | tmul a b => simp

private theorem map_rTensor_mulRight (i : ι) (t : H ⊗[K] H) :
    Φ ((LinearMap.mulRight K (θ i)).rTensor H t) = Φ t * (f D q i ⊗ₜ[K] 1) := by
  induction t with
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]
  | tmul a b => simp

private theorem rL (ν : ι →₀ ℕ) (i : ι) :
    (c i) • (L i).toLinearMap.rTensor H (Θ₀ (ν + Finsupp.single i 1)) =
      (LinearMap.mulLeft K (θ i)).lTensor H (Θ₀ ν) :=
  rTensor_halfRemove_halfCanonicalElement (isUnit_norm hq hq2) ν i

private theorem rR (ν : ι →₀ ℕ) (i : ι) :
    (c i) • (R i).rTensor H (Θ₀ (ν + Finsupp.single i 1)) =
      (LinearMap.mulRight K (θ i)).lTensor H (Θ₀ ν) :=
  rTensor_halfRemoveRight_halfCanonicalElement (isUnit_norm hq hq2) ν i

/-- `Θ_ν` is symmetric, so an operator may be moved from one factor to the other. -/
private theorem lTensor_eq_comm (F : Module.End K H) (ν : ι →₀ ℕ) :
    F.lTensor H (Θ₀ ν) = TensorProduct.comm K H H (F.rTensor H (Θ₀ ν)) := by
  rw [← LinearMap.lTensor_comm, comm_halfCanonicalElement]

private theorem lL (ν : ι →₀ ℕ) (i : ι) :
    (c i) • (L i).toLinearMap.lTensor H (Θ₀ (ν + Finsupp.single i 1)) =
      (LinearMap.mulLeft K (θ i)).rTensor H (Θ₀ ν) := by
  rw [lTensor_eq_comm hq hq2, ← map_smul, rL hq hq2, lTensor_eq_comm hq hq2,
    TensorProduct.comm_comm]

private theorem lR (ν : ι →₀ ℕ) (i : ι) :
    (c i) • (R i).lTensor H (Θ₀ (ν + Finsupp.single i 1)) =
      (LinearMap.mulRight K (θ i)).rTensor H (Θ₀ ν) := by
  rw [lTensor_eq_comm hq hq2, ← map_smul, rR hq hq2, lTensor_eq_comm hq hq2,
    TensorProduct.comm_comm]

/-- **Intertwining with `Eᵢ`**, in degree `ν + αᵢ` of the second factor. -/
theorem quasiRComponent_mul_comul_e (ν : ι →₀ ℕ) (i : ι) :
    quasiRComponent hq hq2 (ν + Finsupp.single i 1) * (e D q i ⊗ₜ[K] 1) +
        quasiRComponent hq hq2 ν * (simpleK D q i ⊗ₜ[K] e D q i) =
      (e D q i ⊗ₜ[K] 1) * quasiRComponent hq hq2 (ν + Finsupp.single i 1) +
        (simpleKInv D q i ⊗ₜ[K] e D q i) * quasiRComponent hq hq2 ν := by
  have h := e_mul_map hq i (Θ₀ (ν + Finsupp.single i 1))
  rw [rR hq hq2, rL hq hq2, map_lTensor_mulLeft, map_lTensor_mulRight] at h
  simp only [quasiRComponent]
  rw [h, mul_assoc, ← mul_assoc _ _ (Φ (Θ₀ ν))]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- `Θ_ν` commutes with `Eᵢ ⊗ 1` if `αᵢ` does not occur in `ν`. -/
theorem commute_e_quasiRComponent {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0) :
    Commute (e D q i ⊗ₜ[K] 1) (quasiRComponent hq hq2 ν) := by
  have h := e_mul_map hq i (Θ₀ ν)
  rw [rTensor_halfRemoveRight_halfCanonicalElement_eq_zero _ hν,
    rTensor_halfRemove_halfCanonicalElement_eq_zero _ hν] at h
  simpa [Commute, SemiconjBy, quasiRComponent] using h

/-- **Intertwining with `Fᵢ`**, in degree `ν` of the second factor. -/
theorem quasiRComponent_mul_comul_f (ν : ι →₀ ℕ) (i : ι) :
    quasiRComponent hq hq2 (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) +
        quasiRComponent hq hq2 ν * (f D q i ⊗ₜ[K] simpleKInv D q i) =
      (1 ⊗ₜ[K] f D q i) * quasiRComponent hq hq2 (ν + Finsupp.single i 1) +
        (f D q i ⊗ₜ[K] simpleK D q i) * quasiRComponent hq hq2 ν := by
  have h := map_mul_f hq i (Θ₀ (ν + Finsupp.single i 1))
  rw [lR hq hq2, lL hq hq2, map_rTensor_mulLeft, map_rTensor_mulRight] at h
  simp only [quasiRComponent]
  rw [h, mul_assoc, ← mul_assoc _ _ (Φ (Θ₀ ν))]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- `Θ_ν` commutes with `1 ⊗ Fᵢ` if `αᵢ` does not occur in `ν`. -/
theorem commute_f_quasiRComponent {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0) :
    Commute (1 ⊗ₜ[K] f D q i) (quasiRComponent hq hq2 ν) := by
  have h := map_mul_f hq i (Θ₀ ν)
  rw [lTensor_eq_comm hq hq2, lTensor_eq_comm hq hq2,
    rTensor_halfRemoveRight_halfCanonicalElement_eq_zero _ hν,
    rTensor_halfRemove_halfCanonicalElement_eq_zero _ hν, map_zero] at h
  simpa [Commute, SemiconjBy, quasiRComponent] using h.symm

/-! ### Degrees -/

include hq in
private theorem halfScale_of_mem (i : ι) {ν : ι →₀ ℕ} {x : H} (hx : x ∈ ℋ ν) :
    (σ i) x = q ^ (-D.pairing (D.root i) (D.degreeTorus ν)) • x := by
  rw [halfGradedPiece_eq_wordSpan] at hx
  induction hx using GradedAlgebra.wordSpan_induction with
  | word l hl =>
    subst hl
    induction l with
    | nil => simp
    | cons j l ih =>
      have h : cartanBraiding D q⁻¹ i j = q ^ (-D.pairing (D.root i) (D.simpleTorus j)) := by
        rw [cartanBraiding_apply, D.pairing_root_simpleTorus, inv_pow, inv_zpow, ← zpow_neg,
          ← zpow_natCast q, ← zpow_mul, mul_neg]
      rw [List.map_cons, List.prod_cons, map_mul, ih, halfScale_generator, h, List.map_cons,
        List.sum_cons, D.degreeTorus_add, D.degreeTorus_single, one_smul, map_add, neg_add,
        zpow_add₀ hq, smul_mul_smul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

private theorem halfScale_rTensor (i : ι) (ν : ι →₀ ℕ) :
    (σ i).toLinearMap.rTensor H (Θ₀ ν) =
      q ^ (-D.pairing (D.root i) (D.degreeTorus ν)) • Θ₀ ν := by
  classical
  rw [halfCanonicalElement_eq_sum _ (Module.finBasis K (ℋ ν)), map_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, halfScale_of_mem hq i (Subtype.property _),
    TensorProduct.smul_tmul']

/-! ### The coproduct of a factor -/

section Coproduct

omit [DecidableEq ι] in
private theorem sum_antidiagonal_snd [DecidableEq ι] {M : Type*} [AddCommMonoid M] (i : ι)
    (ν : ι →₀ ℕ) (g : (ι →₀ ℕ) → (ι →₀ ℕ) → M) (hg : ∀ a b, b i = 0 → g a b = 0) :
    ∑ r ∈ antidiagonal (ν + Finsupp.single i 1), g r.1 r.2 =
      ∑ r ∈ antidiagonal ν, g r.1 (r.2 + Finsupp.single i 1) := by
  symm
  refine sum_of_injOn (fun r => (r.1, r.2 + Finsupp.single i 1)) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simpa using h
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_antidiagonal] at h ⊢
    simp [← h, add_assoc]
  · rintro ⟨a, b⟩ h h'
    refine hg a b ?_
    by_contra hb
    have hle : Finsupp.single i 1 ≤ b := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hb)
    refine h' ⟨(a, b - Finsupp.single i 1), ?_, by simp [tsub_add_cancel_of_le hle]⟩
    simp only [mem_coe, mem_antidiagonal] at h ⊢
    refine add_right_cancel (b := Finsupp.single i 1) ?_
    rw [add_assoc, tsub_add_cancel_of_le hle, h]

private theorem sum_antidiagonal_fst {M : Type*} [AddCommMonoid M] (i : ι)
    (ν : ι →₀ ℕ) (g : (ι →₀ ℕ) → (ι →₀ ℕ) → M) (hg : ∀ a b, a i = 0 → g a b = 0) :
    ∑ r ∈ antidiagonal (ν + Finsupp.single i 1), g r.1 r.2 =
      ∑ r ∈ antidiagonal ν, g (r.1 + Finsupp.single i 1) r.2 := by
  have h := sum_antidiagonal_snd i ν (fun a b => g b a) fun a b => hg b a
  have hs (μ : ι →₀ ℕ) (g : (ι →₀ ℕ) → (ι →₀ ℕ) → M) :
      ∑ r ∈ antidiagonal μ, g r.1 r.2 = ∑ r ∈ antidiagonal μ, g r.2 r.1 :=
    sum_equiv (Equiv.prodComm _ _) (by simp [add_comm]) (by simp)
  rw [hs, h]
  exact (hs ν fun a b => g (a + Finsupp.single i 1) b).symm

variable {V : Type*} [Ring V] [Algebra K V]

variable (V) in
/-- `Lᵢ` on the first factor. -/
private noncomputable abbrev del (i : ι) : H ⊗[K] V →ₗ[K] H ⊗[K] V :=
  (L i).toLinearMap.rTensor V

private theorem del_mul (i : ι) (s t : H ⊗[K] V) :
    del V i (s * t) = (σ i).toLinearMap.rTensor V s * del V i t + del V i s * t := by
  induction s with
  | add s s' hs hs' => simp only [add_mul, map_add, hs, hs']; abel
  | tmul a b =>
    induction t with
    | add t t' ht ht' => simp only [mul_add, map_add, ht, ht']; abel
    | tmul a' b' => simp [SigmaDerivation.leibniz, TensorProduct.add_tmul]

/-- An element of `f ⊗ V` is zero if the skew derivatives and the augmentation of its first factor
are. -/
private theorem eq_zero_of_del {s : H ⊗[K] V} (h : ∀ i, del V i s = 0)
    (h0 : (aug).toLinearMap.rTensor V s = 0) : s = 0 := by
  refine tensor_eq_zero_of_forall_rTensor_eq_zero (P := H)
    (fun j : Option ι => j.elim (Algebra.linearMap K H ∘ₗ (aug).toLinearMap)
      fun i => (L i).toLinearMap) (fun x hx => ?_) s fun j => ?_
  · rw [(forall_halfRemove_eq_zero_iff _ _ x).1 fun i => hx (some i)]
    exact hx none
  · cases j with
    | none => simp only [Option.elim, LinearMap.rTensor_comp, LinearMap.comp_apply, h0, map_zero]
    | some i => exact h i

/-- Place the second factor by `g`. -/
private noncomputable abbrev place (g : H →ₐ[K] V) : H ⊗[K] H →ₐ[K] H ⊗[K] V :=
  Algebra.TensorProduct.map (.id K H) g

private theorem del_place (g : H →ₐ[K] V) (i : ι) (t : H ⊗[K] H) :
    del V i (place g t) = place g ((L i).toLinearMap.rTensor H t) := by
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => simp

private theorem place_lTensor_mulLeft (g : H →ₐ[K] V) (i : ι) (t : H ⊗[K] H) :
    place g ((LinearMap.mulLeft K (θ i)).lTensor H t) = (1 ⊗ₜ[K] g (θ i)) * place g t := by
  induction t with
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | tmul a b => simp

private theorem smul_del_place (g : H →ₐ[K] V) (i : ι) (ν : ι →₀ ℕ) :
    (c i) • del V i (place g (Θ₀ (ν + Finsupp.single i 1))) =
      (1 ⊗ₜ[K] g (θ i)) * place g (Θ₀ ν) := by
  rw [del_place, ← map_smul, rL hq hq2, place_lTensor_mulLeft]

private theorem del_place_eq_zero (g : H →ₐ[K] V) {i : ι} {ν : ι →₀ ℕ} (hν : ν i = 0) :
    del V i (place g (Θ₀ ν)) = 0 := by
  rw [del_place, rTensor_halfRemove_halfCanonicalElement_eq_zero _ hν, map_zero]

private theorem scale_place (g : H →ₐ[K] V) (i : ι) (ν : ι →₀ ℕ) :
    (σ i).toLinearMap.rTensor V (place g (Θ₀ ν)) =
      q ^ (-D.pairing (D.root i) (D.degreeTorus ν)) • place g (Θ₀ ν) := by
  have h (t : H ⊗[K] H) : (σ i).toLinearMap.rTensor V (place g t) =
      place g ((σ i).toLinearMap.rTensor H t) := by
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp
  rw [h, halfScale_rTensor hq hq2, map_smul]

private theorem aug_place (g : H →ₐ[K] V) {ν : ι →₀ ℕ} (hν : ν ≠ 0) :
    (aug).toLinearMap.rTensor V (place g (Θ₀ ν)) = 0 := by
  classical
  rw [halfCanonicalElement_eq_sum _ (Module.finBasis K (ℋ ν)), map_sum, map_sum]
  refine sum_eq_zero fun j _ => ?_
  simp [halfAugmentation_eq_zero_of_mem _ _ hν (Subtype.property _)]

private theorem aug_mul (s t : H ⊗[K] V) : (aug).toLinearMap.rTensor V (s * t) =
    (aug).toLinearMap.rTensor V s * (aug).toLinearMap.rTensor V t := by
  induction s with
  | add s s' hs hs' => simp only [add_mul, map_add, hs, hs']
  | tmul a b =>
    induction t with
    | add t t' ht ht' => simp only [mul_add, map_add, ht, ht']
    | tmul a' b' => simp

private theorem commute_place (a : H →ₐ[K] V) {v : V} (hv : ∀ x, Commute v (a x))
    (t : H ⊗[K] H) : (1 ⊗ₜ[K] v) * place a t = place a t * (1 ⊗ₜ[K] v) := by
  induction t with
  | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht]
  | tmul x y => simp [(hv y).eq]

private theorem del_place_mul (a b : H →ₐ[K] V) (v : V) (i : ι) (μ κ : ι →₀ ℕ) :
    del V i (place a (Θ₀ μ) * (1 ⊗ₜ[K] v) * place b (Θ₀ κ)) =
      q ^ (-D.pairing (D.root i) (D.degreeTorus μ)) •
        (place a (Θ₀ μ) * (1 ⊗ₜ[K] v) * del V i (place b (Θ₀ κ))) +
      del V i (place a (Θ₀ μ)) * (1 ⊗ₜ[K] v) * place b (Θ₀ κ) := by
  rw [mul_assoc, del_mul, del_mul, scale_place hq hq2]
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
    ← mul_assoc, commute_place a hab, mul_assoc]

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
  rw [mul_assoc _ (1 ⊗ₜ[K] s) (place a _), commute_place a hs]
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
  refine eq_zero_of_del (fun i => ?_) ?_
  · rw [map_sub, map_sum, sub_eq_zero]
    by_cases hi : ν i = 0
    · rw [del_place_eq_zero hq hq2 g hi]
      refine (sum_eq_zero fun r hr => ?_).symm
      have hr : r.1 i + r.2 i = 0 := by rw [← hi, ← mem_antidiagonal.1 hr, add_apply]
      rw [del_place_mul hq hq2, del_place_eq_zero hq hq2 b (by omega),
        del_place_eq_zero hq hq2 a (by omega)]
      simp
    · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
        ⟨ν - Finsupp.single i 1, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
      apply (isUnit_norm hq hq2 i).smul_left_cancel.1
      rw [smul_del_place hq hq2, ih _ (by simp) μ rfl, smul_sum]
      simp only [del_place_mul hq hq2, smul_add, sum_add_distrib]
      rw [sum_antidiagonal_snd i μ (fun α β => (c i) •
          (q ^ (-D.pairing (D.root i) (D.degreeTorus α)) •
          (place a (Θ₀ α) * (1 ⊗ₜ[K] t α) * del V i (place b (Θ₀ β)))))
          (fun α β hβ => by rw [del_place_eq_zero hq hq2 b hβ]; simp),
        sum_antidiagonal_fst i μ (fun α β => (c i) •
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
    rw [aug_mul, aug_mul]
    by_cases h1 : r.1 = 0
    · rw [aug_place hq hq2 b (fun h2 => hν (by rw [← mem_antidiagonal.1 hr, h1, h2, add_zero])),
        mul_zero]
    · rw [aug_place hq hq2 a h1, zero_mul, zero_mul]

end Coproduct

/-- `Θ_(αᵢ) = (qᵢ - qᵢ⁻¹) Fᵢ ⊗ Eᵢ`. -/
theorem quasiRComponent_single (i : ι) : quasiRComponent hq hq2 (Finsupp.single i 1) =
    (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) • (f D q i ⊗ₜ[K] e D q i) := by
  have hk : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0 :=
    fun h => (isUnit_norm hq hq2 i).ne_zero (by rw [h, inv_zero])
  have h : Θ₀ (Finsupp.single i 1) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) • (θ i ⊗ₜ[K] θ i) := by
    have hid (ν : ι →₀ ℕ) : place (.id K H) (Θ₀ ν) = Θ₀ ν := by simp [place]
    rw [← sub_eq_zero]
    refine eq_zero_of_del (fun j => ?_) ?_
    · rw [map_sub, sub_eq_zero]
      by_cases hij : j = i
      · subst hij
        have h := smul_del_place hq hq2 (.id K H) j 0
        rw [zero_add, hid, hid, halfCanonicalElement_zero, ← Algebra.TensorProduct.one_def,
          mul_one] at h
        rw [(inv_smul_eq_iff₀ hk).1 h]
        simp
      · have h := del_place_eq_zero hq hq2 (.id K H) (i := j) (ν := Finsupp.single i 1)
          (Finsupp.single_eq_of_ne hij)
        rw [hid] at h
        simp [h, hij]
    · have h := aug_place hq hq2 (.id K H) (ν := Finsupp.single i 1) (by simp)
      rw [hid] at h
      simp [h]
  rw [quasiRComponent, h]
  simp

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
    have hc : TensorProduct.comm K H H (Θ₀ μ) = Θ₀ μ := comm_halfCanonicalElement _ μ
    rw [quasiRComponent]
    conv_rhs => rw [← hc]
    generalize Θ₀ μ = t
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp
  simp only [map_sum, map_mul, key] at h'
  simpa using h'

/-! ### Degrees and the torus -/

/-- `Θ_ν` lies in the tensor product of the pieces of degree `-ν` and `ν`. -/
theorem quasiRComponent_mem (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ LinearMap.range (TensorProduct.map
      (gradedPiece D q (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype
      (gradedPiece D q (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype) := by
  classical
  rw [quasiRComponent, halfCanonicalElement_eq_sum _ (Module.finBasis K (ℋ ν)), map_sum]
  have h {a b : H} (ha : a ∈ ℋ ν) (hb : b ∈ ℋ ν) :
      negativeHalfInv D hq a ⊗ₜ[K] positiveHalfInv D hq b ∈ LinearMap.range (TensorProduct.map
        (gradedPiece D q (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype
        (gradedPiece D q (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)).subtype) :=
    ⟨⟨_, negativeHalfInv_mem_gradedPiece hq ha⟩ ⊗ₜ ⟨_, positiveHalfInv_mem_gradedPiece hq hb⟩, rfl⟩
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Algebra.TensorProduct.map_tmul]
  exact h (Submodule.coe_mem _) (Submodule.coe_mem _)

/-- `Θ_ν` commutes with the torus elements `K_y ⊗ K_y`. -/
theorem commute_k_quasiRComponent (ν : ι →₀ ℕ) (y : Y) :
    Commute (k D q y ⊗ₜ[K] k D q y) (quasiRComponent hq hq2 ν) := by
  obtain ⟨t, ht⟩ := quasiRComponent_mem hq hq2 ν
  rw [← ht]
  clear ht
  induction t with
  | add s t hs ht => rw [map_add]; exact hs.add_right ht
  | tmul a b =>
    simp only [Commute, SemiconjBy, TensorProduct.map_tmul, Submodule.subtype_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
    rw [k_mul_of_mem_gradedPiece y a.property, k_mul_of_mem_gradedPiece y b.property,
      TensorProduct.smul_tmul_smul, ← zpow_add₀ hq]
    simp

end TauCeti.QuantizedEnvelopingAlgebra
