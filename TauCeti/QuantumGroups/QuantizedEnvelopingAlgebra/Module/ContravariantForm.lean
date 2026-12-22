/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

/-!
# The contravariant form on `V(λ)`

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`, let `φ` be Kashiwara's anti-involution
(`kashiwaraPhi`), which exchanges `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ` and fixes every `K_y`, and let
`u_λ` be the highest vector of `V(λ)`. For `q ≠ 0` and `λ` dominant there is a unique bilinear form
on `V(λ)` with `(u_λ, u_λ) = 1` and `(P v, w) = (v, φ(P) w)` for all `P ∈ U`. It is symmetric, and
weight spaces on which some `K_y` acts by different scalars are orthogonal; for generic `q` these
are all pairs of distinct weight spaces.

The form is constructed from the functional `c` on `V(λ)` with `c(x⁻ u_λ) = ε(x)`, where `ε` is the
augmentation of Lusztig's algebra `f`. It is well defined because the kernel of `x ↦ x⁻ u_λ` lies in
the augmentation ideal. On `R = x⁻ K_w z⁺` both `c(R u_λ)` and `c(φ(R) u_λ)` equal
`q^⟨λ, w⟩ ε(x) ε(z)`, so `c(φ(R) u_λ) = c(R u_λ)` for every `R ∈ U`. Hence `c(φ(P) w)` depends only
on `P u_λ` and `w`, and this is `(P u_λ, w)`.

No genericity of `q` is needed, and the index set of the Cartan datum may be infinite.
Nondegeneracy, which for generic `q` follows from the simplicity of `V(λ)`, is not proved here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.contravariantForm`: the contravariant form on `V(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.contravariantForm_smul_left`: `(P v, w) = (v, φ(P) w)`.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_contravariantForm`: uniqueness.
* `TauCeti.QuantizedEnvelopingAlgebra.contravariantForm_isSymm`: symmetry.
* `TauCeti.QuantizedEnvelopingAlgebra.contravariantForm_eq_zero_of_mem_weightSpace`: distinct weight
  spaces are orthogonal, for generic `q`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  (4.2.4)–(4.2.5).
* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, §13.
-/

public section

noncomputable section

open Module MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "V" => IrreducibleIntegrable D q lam

/-! ### Contravariant forms on a module -/

section Module

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]

/-- If `(P v, w) = (v, φ(P) w)` for all `P`, then also `(v, P w) = (φ(P) v, w)`. -/
theorem apply_smul_right_of_contravariant {B : LinearMap.BilinForm K M}
    (hB : ∀ (P : U) (v w : M), B (P • v) w = B v (unop (kashiwaraPhi D q P) • w))
    (P : U) (v w : M) : B v (P • w) = B (unop (kashiwaraPhi D q P) • v) w := by
  rw [hB, kashiwaraPhi_unop_kashiwaraPhi, unop_op]

/-- The flip of a contravariant form is contravariant. -/
theorem flip_smul_left_of_contravariant {B : LinearMap.BilinForm K M}
    (hB : ∀ (P : U) (v w : M), B (P • v) w = B v (unop (kashiwaraPhi D q P) • w))
    (P : U) (v w : M) : B.flip (P • v) w = B.flip v (unop (kashiwaraPhi D q P) • w) := by
  rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply,
    apply_smul_right_of_contravariant hB]

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- For a contravariant form, two weight spaces are orthogonal as soon as some `K_y` acts on them
by different scalars. -/
theorem apply_eq_zero_of_contravariant_of_zpow_ne {B : LinearMap.BilinForm K M}
    (hB : ∀ (P : U) (v w : M), B (P • v) w = B v (unop (kashiwaraPhi D q P) • w))
    {μ ν : X} {y : Y} (hy : q ^ D.pairing μ y ≠ q ^ D.pairing ν y) {v w : M}
    (hv : v ∈ weightSpace D q M μ) (hw : w ∈ weightSpace D q M ν) : B v w = 0 := by
  have h := hB (k D q y) v w
  rw [kashiwaraPhi_k, unop_op, mem_weightSpace.mp hv y, mem_weightSpace.mp hw y, map_smul,
    map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left hy

/-- The linear map `U → M^*`, `P ↦ (w ↦ c(φ(P) w))`. -/
private def preForm (c : M →ₗ[K] K) : U →ₗ[K] M →ₗ[K] K :=
  LinearMap.mk₂ K (fun P w => c (unop (kashiwaraPhi D q P) • w))
    (fun P Q w => by simp only [map_add, unop_add, add_smul])
    (fun a P w => by simp only [map_smul, unop_smul, smul_assoc])
    (fun P v w => by rw [smul_add, map_add])
    (fun a P w => by rw [smul_comm, map_smul])

private theorem preForm_apply (c : M →ₗ[K] K) (P : U) (w : M) :
    preForm c P w = c (unop (kashiwaraPhi D q P) • w) := by
  simp only [preForm, LinearMap.mk₂_apply]

/-- If `u` generates `M` and `c : M → K` satisfies `c(φ(R) u) = c(R u)`, then
`(P u, w) = c(φ(P) w)` defines a bilinear form on `M`. -/
private theorem exists_form_of_functional {u : M} (hu : ∀ m : M, ∃ P : U, P • u = m)
    {c : M →ₗ[K] K} (hc : ∀ R : U, c (unop (kashiwaraPhi D q R) • u) = c (R • u)) :
    ∃ B : LinearMap.BilinForm K M,
      ∀ (P : U) (w : M), B (P • u) w = c (unop (kashiwaraPhi D q P) • w) := by
  let g : U →ₗ[K] M := (LinearMap.toSpanSingleton U M u).restrictScalars K
  have hg (P : U) : g P = P • u := by simp [g]
  have hker : g.ker ≤ (preForm (D := D) (q := q) c).ker := fun P hP => by
    rw [LinearMap.mem_ker, hg] at hP
    rw [LinearMap.mem_ker]
    ext w
    obtain ⟨Q, rfl⟩ := hu w
    have h := hc (unop (kashiwaraPhi D q Q) * P)
    rw [map_mul, unop_mul, kashiwaraPhi_unop_kashiwaraPhi, unop_op, mul_smul, mul_smul, hP,
      smul_zero, map_zero] at h
    rw [preForm_apply, h, LinearMap.zero_apply]
  have hsurj : Function.Surjective g := fun m => (hu m).imp fun P hP => by rw [hg, hP]
  refine ⟨g.liftOfSurjective hsurj ⟨preForm c, hker⟩, fun P w => ?_⟩
  rw [← hg, LinearMap.equivOfSurjective_apply hsurj hker, preForm_apply]

end Module

/-! ### The coefficient of the highest vector -/

variable (D q lam) in
/-- The surjection `f → V(λ)`, `x ↦ x⁻ u_λ`. -/
private def halfToModule : H →ₗ[K] V :=
  ((LinearMap.toSpanSingleton U V (highestVector D q lam)).restrictScalars K) ∘ₗ
    (negativeHalf D q).toLinearMap

private theorem halfToModule_apply (x : H) :
    halfToModule D q lam x = negativeHalf D q x • highestVector D q lam := by
  simp [halfToModule]

private theorem halfToModule_surjective (hq : q ≠ 0) :
    Function.Surjective (halfToModule D q lam) := fun v => by
  obtain ⟨x, hx⟩ := exists_negativeHalf_smul_highestVector_eq hq v
  exact ⟨x, by rw [halfToModule_apply, hx]⟩

private theorem ker_halfToModule_le (hq : q ≠ 0) (hlam : D.IsDominant lam) :
    (halfToModule D q lam).ker ≤
      (halfAugmentation _ (cartanBraiding_symm D q)).toLinearMap.ker := fun x hx => by
  rw [LinearMap.mem_ker, halfToModule_apply,
    negativeHalf_smul_highestVector_eq_zero_iff hq hlam] at hx
  exact integrableKernel_le_ker_halfAugmentation D q lam hx

/-- The functional `x⁻ u_λ ↦ ε(x)` on `V(λ)`. -/
private def highestCoeff (hq : q ≠ 0) (hlam : D.IsDominant lam) : V →ₗ[K] K :=
  (halfToModule D q lam).liftOfSurjective (halfToModule_surjective hq)
    ⟨(halfAugmentation _ (cartanBraiding_symm D q)).toLinearMap, ker_halfToModule_le hq hlam⟩

variable (hq : q ≠ 0) (hlam : D.IsDominant lam)

private theorem highestCoeff_negativeHalf_smul (x : H) :
    highestCoeff hq hlam (negativeHalf D q x • highestVector D q lam) =
      halfAugmentation _ _ x := by
  rw [← halfToModule_apply, highestCoeff,
    LinearMap.equivOfSurjective_apply _ (ker_halfToModule_le hq hlam), AlgHom.toLinearMap_apply]

private theorem highestCoeff_highestVector :
    highestCoeff hq hlam (highestVector D q lam) = 1 := by
  simpa using highestCoeff_negativeHalf_smul hq hlam 1

private theorem highestCoeff_f_smul (i : ι) (v : V) : highestCoeff hq hlam (f D q i • v) = 0 := by
  obtain ⟨x, rfl⟩ := exists_negativeHalf_smul_highestVector_eq hq v
  rw [← negativeHalf_generator, ← mul_smul, ← map_mul, highestCoeff_negativeHalf_smul, map_mul,
    halfAugmentation_generator, zero_mul]

/-- `φ(z⁺)` lowers weights, so only the constant term of `z` contributes to the coefficient. -/
private theorem highestCoeff_kashiwaraPhi_positiveHalf_smul (z : H) (v : V) :
    highestCoeff hq hlam (unop (kashiwaraPhi D q (positiveHalf D q z)) • v) =
      halfAugmentation _ _ z * highestCoeff hq hlam v := by
  obtain ⟨z, rfl⟩ := halfMk_surjective _ _ z
  induction z using FreeAlgebra.induction generalizing v with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i => simp [normalizedF_def, mul_smul, highestCoeff_f_smul]
  | mul a b ha hb =>
    simp only [map_mul, unop_mul, mul_smul] at ha hb ⊢
    rw [hb, ha]; ring
  | add a b ha hb =>
    simp only [map_add, unop_add, add_smul] at ha hb ⊢
    rw [ha, hb]; ring

/-- `φ(x⁻)` raises weights, so it acts on `u_λ` by the constant term of `x`. -/
private theorem kashiwaraPhi_negativeHalf_smul_highestVector (x : H) :
    unop (kashiwaraPhi D q (negativeHalf D q x)) • highestVector D q lam =
      halfAugmentation _ _ x • highestVector D q lam := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  induction x using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i => simp [normalizedE_def, mul_smul]
  | mul a b ha hb =>
    simp only [map_mul, unop_mul, mul_smul] at ha hb ⊢
    rw [ha, smul_comm, hb, smul_smul]
  | add a b ha hb =>
    simp only [map_add, unop_add, add_smul] at ha hb ⊢
    rw [ha, hb]

/-- `x⁻ K_w z⁺ u_λ = q^⟨λ, w⟩ ε(z) x⁻ u_λ`. -/
private theorem mon_smul_highestVector (x : H) (w : Y) (z : H) :
    (negativeHalf D q x * (k D q w * positiveHalf D q z)) • highestVector D q lam =
      (halfAugmentation _ _ z * q ^ D.pairing lam w) •
        negativeHalf D q x • highestVector D q lam := by
  rw [mul_smul, mul_smul, positiveHalf_smul_of_forall_e_smul_eq_zero e_smul_highestVector,
    smul_comm (k D q w) (_ : K), k_smul_highestVector, smul_smul,
    smul_comm (negativeHalf D q x) (_ : K)]

/-- `c(φ(x⁻ K_w z⁺) u_λ) = ε(z) q^⟨λ, w⟩ ε(x)`. -/
private theorem highestCoeff_kashiwaraPhi_mon_smul (x : H) (w : Y) (z : H) :
    highestCoeff hq hlam (unop (kashiwaraPhi D q
      (negativeHalf D q x * (k D q w * positiveHalf D q z))) • highestVector D q lam) =
      halfAugmentation _ _ z * (q ^ D.pairing lam w * halfAugmentation _ _ x) := by
  rw [map_mul, map_mul, unop_mul, unop_mul, mul_smul, mul_smul,
    kashiwaraPhi_negativeHalf_smul_highestVector, kashiwaraPhi_k, unop_op,
    highestCoeff_kashiwaraPhi_positiveHalf_smul, smul_comm (k D q w) (_ : K),
    k_smul_highestVector, map_smul, map_smul, highestCoeff_highestVector]
  simp [mul_comm]

/-- `c(φ(R) u_λ) = c(R u_λ)`. -/
private theorem highestCoeff_kashiwaraPhi_smul (R : U) :
    highestCoeff hq hlam (unop (kashiwaraPhi D q R) • highestVector D q lam) =
      highestCoeff hq hlam (R • highestVector D q lam) := by
  induction R using triangular_induction hq with
  | zero => simp
  | add a b ha hb => simp only [map_add, unop_add, add_smul, ha, hb]
  | smul c a ha => simp only [map_smul, unop_smul, smul_assoc, ha]
  | mon x w z =>
    rw [highestCoeff_kashiwaraPhi_mon_smul, mon_smul_highestVector, map_smul,
      highestCoeff_negativeHalf_smul, smul_eq_mul, mul_assoc]

/-! ### The form -/

/-- **The contravariant form on `V(λ)`**, for `q ≠ 0` and `λ` dominant: the unique bilinear form
with `(u_λ, u_λ) = 1` and `(P v, w) = (v, φ(P) w)` for `P ∈ U`. -/
def contravariantForm : LinearMap.BilinForm K V :=
  (exists_form_of_functional exists_smul_highestVector_eq
    (highestCoeff_kashiwaraPhi_smul hq hlam)).choose

private theorem contravariantForm_smul_highestVector (P : U) (w : V) :
    contravariantForm hq hlam (P • highestVector D q lam) w =
      highestCoeff hq hlam (unop (kashiwaraPhi D q P) • w) :=
  (exists_form_of_functional exists_smul_highestVector_eq
    (highestCoeff_kashiwaraPhi_smul hq hlam)).choose_spec P w

/-- The normalization `(u_λ, u_λ) = 1`. -/
@[simp] theorem contravariantForm_highestVector :
    contravariantForm hq hlam (highestVector D q lam) (highestVector D q lam) = 1 := by
  simpa [highestCoeff_highestVector] using
    contravariantForm_smul_highestVector hq hlam 1 (highestVector D q lam)

/-- **Contravariance**: `(P v, w) = (v, φ(P) w)`. -/
theorem contravariantForm_smul_left (P : U) (v w : V) :
    contravariantForm hq hlam (P • v) w =
      contravariantForm hq hlam v (unop (kashiwaraPhi D q P) • w) := by
  obtain ⟨Q, rfl⟩ := exists_smul_highestVector_eq v
  rw [← mul_smul, contravariantForm_smul_highestVector, contravariantForm_smul_highestVector,
    map_mul, unop_mul, mul_smul]

/-- Contravariance in the second variable: `(v, P w) = (φ(P) v, w)`. -/
theorem contravariantForm_smul_right (P : U) (v w : V) :
    contravariantForm hq hlam v (P • w) =
      contravariantForm hq hlam (unop (kashiwaraPhi D q P) • v) w :=
  apply_smul_right_of_contravariant (contravariantForm_smul_left hq hlam) P v w

/-- `(eᵢ v, w) = (v, fᵢ w)` for Kashiwara's generators. -/
theorem contravariantForm_normalizedE_smul (i : ι) (v w : V) :
    contravariantForm hq hlam (normalizedE D q i • v) w =
      contravariantForm hq hlam v (normalizedF D q i • w) := by
  rw [contravariantForm_smul_left, kashiwaraPhi_normalizedE, unop_op]

/-- `(fᵢ v, w) = (v, eᵢ w)` for Kashiwara's generators. -/
theorem contravariantForm_normalizedF_smul (i : ι) (v w : V) :
    contravariantForm hq hlam (normalizedF D q i • v) w =
      contravariantForm hq hlam v (normalizedE D q i • w) := by
  rw [contravariantForm_smul_left, kashiwaraPhi_normalizedF, unop_op]

/-- `(K_y v, w) = (v, K_y w)`. -/
theorem contravariantForm_k_smul (y : Y) (v w : V) :
    contravariantForm hq hlam (k D q y • v) w = contravariantForm hq hlam v (k D q y • w) := by
  rw [contravariantForm_smul_left, kashiwaraPhi_k, unop_op]

/-! ### Uniqueness, symmetry and orthogonality -/

include hq in
/-- Two contravariant forms on `V(λ)` with the same value at `(u_λ, u_λ)` are equal, for `q ≠ 0`
and every weight `λ`. -/
theorem contravariant_ext {B B' : LinearMap.BilinForm K V}
    (hB : ∀ (P : U) (v w : V), B (P • v) w = B v (unop (kashiwaraPhi D q P) • w))
    (hB' : ∀ (P : U) (v w : V), B' (P • v) w = B' v (unop (kashiwaraPhi D q P) • w))
    (h : B (highestVector D q lam) (highestVector D q lam) =
      B' (highestVector D q lam) (highestVector D q lam)) : B = B' := by
  -- Both sides at `(u_λ, x⁻ u_λ)` are `ε(x)` times the value at `(u_λ, u_λ)`.
  have key {C : LinearMap.BilinForm K V}
      (hC : ∀ (P : U) (v w : V), C (P • v) w = C v (unop (kashiwaraPhi D q P) • w)) (x : H) :
      C (highestVector D q lam) (negativeHalf D q x • highestVector D q lam) =
        halfAugmentation _ _ x * C (highestVector D q lam) (highestVector D q lam) := by
    rw [apply_smul_right_of_contravariant hC, kashiwaraPhi_negativeHalf_smul_highestVector,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  ext v w
  obtain ⟨P, rfl⟩ := exists_smul_highestVector_eq v
  rw [hB, hB']
  obtain ⟨x, hx⟩ := exists_negativeHalf_smul_highestVector_eq hq
    (unop (kashiwaraPhi D q P) • w)
  rw [← hx, key hB, key hB', h]

/-- **Uniqueness of the contravariant form.** -/
theorem eq_contravariantForm {B : LinearMap.BilinForm K V}
    (hB : ∀ (P : U) (v w : V), B (P • v) w = B v (unop (kashiwaraPhi D q P) • w))
    (h : B (highestVector D q lam) (highestVector D q lam) = 1) :
    B = contravariantForm hq hlam :=
  contravariant_ext hq hB (contravariantForm_smul_left hq hlam) (by simpa using h)

/-- The contravariant form is symmetric. -/
theorem contravariantForm_isSymm : (contravariantForm hq hlam).IsSymm := by
  have h : (contravariantForm hq hlam).flip = contravariantForm hq hlam :=
    eq_contravariantForm hq hlam
      (flip_smul_left_of_contravariant (contravariantForm_smul_left hq hlam))
      (by simp)
  exact ⟨fun v w => by simpa using LinearMap.congr_fun₂ h w v⟩

/-- For generic `q`, distinct weight spaces of `V(λ)` are orthogonal. -/
theorem contravariantForm_eq_zero_of_mem_weightSpace (hgen : IsGenericQuantumParameter q)
    {μ ν : X} (hμν : μ ≠ ν) {v w : V} (hv : v ∈ weightSpace D q V μ)
    (hw : w ∈ weightSpace D q V ν) : contravariantForm hq hlam v w = 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp ((injective_zpow_pairing (D := D) hgen).ne hμν)
  exact apply_eq_zero_of_contravariant_of_zpow_ne (contravariantForm_smul_left hq hlam) hy hv hw

/-- `(fᵢ u_λ, fᵢ u_λ) = [⟨λ, hᵢ⟩]ᵢ`, the quantum integer at `qᵢ`. -/
theorem contravariantForm_normalizedF_smul_highestVector (i : ι) :
    contravariantForm hq hlam (normalizedF D q i • highestVector D q lam)
        (normalizedF D q i • highestVector D q lam) =
      quantumInteger (q ^ D.symmetrizer i) (D.coweight lam i) := by
  have he : normalizedE D q i • highestVector D q lam = 0 := by
    simp [normalizedE_def, mul_smul]
  have h := congrArg (· • highestVector D q lam)
    (normalizedE_mul_normalizedF_sub_normalizedF_mul_normalizedE_self D q i)
  simp only [sub_smul, mul_smul, he, smul_zero, sub_zero, smul_assoc] at h
  rw [contravariantForm_normalizedF_smul, h,
    simpleK_smul_of_mem_weightSpace highestVector_mem_weightSpace,
    simpleKInv_smul_of_mem_weightSpace highestVector_mem_weightSpace, ← sub_smul,
    map_smul, map_smul, contravariantForm_highestVector, quantumInteger_def, D.coweight_def]
  simp [div_eq_inv_mul]

end TauCeti.QuantizedEnvelopingAlgebra
