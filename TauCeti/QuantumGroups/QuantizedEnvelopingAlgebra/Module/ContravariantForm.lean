/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# The contravariant form on `V(λ)`

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`, let `φ` be Kashiwara's anti-involution
(`kashiwaraPhi`), which exchanges `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ` and fixes every `K_y`, and let
`u_λ` be the highest vector of `V(λ)`. For `q ≠ 0` and `λ` dominant there is a unique bilinear form
on `V(λ)` with `(u_λ, u_λ) = 1` and `(P v, w) = (v, φ(P) w)` for all `P ∈ U`. It is symmetric, and
weight spaces on which some `K_y` acts by different scalars are orthogonal; for generic `q` these
are all pairs of distinct weight spaces. Orthogonality holds for contravariant forms on any module.

The form is constructed from the functional `c` on `V(λ)` with `c(x⁻ u_λ) = ε(x)`, where `ε` is the
augmentation of Lusztig's algebra `f`. It is well defined because the kernel of `x ↦ x⁻ u_λ` lies in
the augmentation ideal. On `R = x⁻ K_w z⁺` both `c(R u_λ)` and `c(φ(R) u_λ)` equal
`q^⟨λ, w⟩ ε(x) ε(z)`, so `c(φ(R) u_λ) = c(R u_λ)` for every `R ∈ U`. Hence `c(φ(P) w)` depends only
on `P u_λ` and `w`, and this is `(P u_λ, w)`.

No genericity of `q` is needed, and the index set of the Cartan datum may be infinite.
Nondegeneracy, which for generic `q` follows from the simplicity of `V(λ)`, is not proved here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsContravariant`: the condition `(P v, w) = (v, φ(P) w)` on a
  bilinear form on a `U`-module.
* `TauCeti.QuantizedEnvelopingAlgebra.contravariantForm`: the contravariant form on `V(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isContravariant_iff`: contravariance can be checked on
  Kashiwara's generators and the `K_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.isContravariant_contravariantForm`: it is contravariant.
* `TauCeti.QuantizedEnvelopingAlgebra.contravariantForm_highestVector_negativeHalf_smul`:
  `(u_λ, x⁻ u_λ) = ε(x)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsContravariant.eq_contravariantForm`: uniqueness.
* `TauCeti.QuantizedEnvelopingAlgebra.contravariantForm_isSymm`: symmetry.
* `TauCeti.QuantizedEnvelopingAlgebra.IsContravariant.apply_eq_zero_of_mem_weightSpace`: distinct
  weight spaces of any module are orthogonal for a contravariant form, for generic `q`.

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

variable (D q) in
/-- A bilinear form on a `U`-module is contravariant if `(P v, w) = (v, φ(P) w)` for all `P ∈ U`,
where `φ` is Kashiwara's anti-involution. -/
structure IsContravariant (B : LinearMap.BilinForm K M) : Prop where
  /-- `(P v, w) = (v, φ(P) w)`. -/
  apply_smul_left : ∀ (P : U) (v w : M), B (P • v) w = B v (unop (kashiwaraPhi D q P) • w)

namespace IsContravariant

variable {B : LinearMap.BilinForm K M} (hB : IsContravariant D q B)
include hB

/-- Contravariance in the second variable: `(v, P w) = (φ(P) v, w)`. -/
theorem apply_smul_right (P : U) (v w : M) :
    B v (P • w) = B (unop (kashiwaraPhi D q P) • v) w := by
  rw [hB.apply_smul_left, kashiwaraPhi_unop_kashiwaraPhi, unop_op]

/-- The flip of a contravariant form is contravariant. -/
theorem flip : IsContravariant D q B.flip where
  apply_smul_left P v w := by
    rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply, hB.apply_smul_right]

/-- `(eᵢ v, w) = (v, fᵢ w)` for Kashiwara's generators and a contravariant form. -/
theorem apply_normalizedE_smul (i : ι) (v w : M) :
    B (normalizedE D q i • v) w = B v (normalizedF D q i • w) := by
  rw [hB.apply_smul_left, kashiwaraPhi_normalizedE, unop_op]

/-- `(fᵢ v, w) = (v, eᵢ w)` for Kashiwara's generators and a contravariant form. -/
theorem apply_normalizedF_smul (i : ι) (v w : M) :
    B (normalizedF D q i • v) w = B v (normalizedE D q i • w) := by
  rw [hB.apply_smul_left, kashiwaraPhi_normalizedF, unop_op]

/-- `(K_y v, w) = (v, K_y w)` for a contravariant form. -/
theorem apply_k_smul (y : Y) (v w : M) : B (k D q y • v) w = B v (k D q y • w) := by
  rw [hB.apply_smul_left, kashiwaraPhi_k, unop_op]

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- For a contravariant form, two weight spaces are orthogonal as soon as some `K_y` acts on them
by different scalars. -/
theorem apply_eq_zero_of_zpow_ne {μ ν : X} {y : Y}
    (hy : q ^ D.pairing μ y ≠ q ^ D.pairing ν y) {v w : M}
    (hv : v ∈ weightSpace D q M μ) (hw : w ∈ weightSpace D q M ν) : B v w = 0 := by
  have h : LinearMap.IsAdjointPair B B (Algebra.lsmul K K M (k D q y))
      (Algebra.lsmul K K M (k D q y)) := fun v w => by
    simpa only [Algebra.lsmul_coe] using hB.apply_k_smul y v w
  exact h.apply_eq_zero_of_mem_genEigenspace (sub_ne_zero.mpr hy).isUnit
    (Module.End.mem_genEigenspace_one.mpr <| by
      simpa only [Algebra.lsmul_coe] using mem_weightSpace.mp hv y)
    (Module.End.mem_genEigenspace_one.mpr <| by
      simpa only [Algebra.lsmul_coe] using mem_weightSpace.mp hw y)

/-- For generic `q`, distinct weight spaces are orthogonal for a contravariant form. -/
theorem apply_eq_zero_of_mem_weightSpace (hq : IsGenericQuantumParameter q) {μ ν : X}
    (hμν : μ ≠ ν) {v w : M} (hv : v ∈ weightSpace D q M μ) (hw : w ∈ weightSpace D q M ν) :
    B v w = 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp ((injective_zpow_pairing (D := D) hq).ne hμν)
  exact hB.apply_eq_zero_of_zpow_ne hy hv hw

/-- `(fᵢ u, fᵢ u) = [⟨μ, hᵢ⟩]ᵢ (u, u)` for a contravariant form and a vector `u` of weight `μ`
killed by `Eᵢ`, with the quantum integer at `qᵢ`. -/
theorem apply_normalizedF_smul_self {μ : X} {i : ι} {u : M} (hu : u ∈ weightSpace D q M μ)
    (he : e D q i • u = 0) : B (normalizedF D q i • u) (normalizedF D q i • u) =
      quantumInteger (q ^ D.symmetrizer i) (D.coweight μ i) * B u u := by
  have he' : normalizedE D q i • u = 0 := by rw [normalizedE_def, mul_smul, he, smul_zero]
  have h := congrArg (· • u)
    (normalizedE_mul_normalizedF_sub_normalizedF_mul_normalizedE_self D q i)
  simp only [sub_smul, mul_smul, he', smul_zero, sub_zero, smul_assoc] at h
  rw [hB.apply_normalizedF_smul, h, simpleK_smul_of_mem_weightSpace hu,
    simpleKInv_smul_of_mem_weightSpace hu, ← sub_smul, map_smul, map_smul, quantumInteger_def,
    D.coweight_def]
  simp [div_eq_inv_mul, mul_assoc]

/-- `(u, x⁻ u) = ε(x) (u, u)` for a contravariant form and a vector `u` killed by every `Eᵢ`. -/
theorem apply_negativeHalf_smul_right {u : M} (hu : ∀ i, e D q i • u = 0) (x : H) :
    B u (negativeHalf D q x • u) = halfAugmentation _ _ x * B u u := by
  rw [hB.apply_smul_right, kashiwaraPhi_negativeHalf_smul_of_forall_e_smul_eq_zero hu, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- `(x⁻ u, u) = ε(x) (u, u)` for a contravariant form and a vector `u` killed by every `Eᵢ`. -/
theorem apply_negativeHalf_smul_left {u : M} (hu : ∀ i, e D q i • u = 0) (x : H) :
    B (negativeHalf D q x • u) u = halfAugmentation _ _ x * B u u := by
  rw [hB.apply_smul_left, kashiwaraPhi_negativeHalf_smul_of_forall_e_smul_eq_zero hu, map_smul,
    smul_eq_mul]

end IsContravariant

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- A bilinear form is contravariant if and only if `(eᵢ v, w) = (v, fᵢ w)`, `(fᵢ v, w) = (v, eᵢ w)`
and `(K_y v, w) = (v, K_y w)` for Kashiwara's generators `eᵢ`, `fᵢ` and every `K_y`. -/
theorem isContravariant_iff {B : LinearMap.BilinForm K M} :
    IsContravariant D q B ↔
      (∀ i v w, B (normalizedE D q i • v) w = B v (normalizedF D q i • w)) ∧
      (∀ i v w, B (normalizedF D q i • v) w = B v (normalizedE D q i • w)) ∧
      ∀ y v w, B (k D q y • v) w = B v (k D q y • w) := by
  refine ⟨fun hB => ⟨hB.apply_normalizedE_smul, hB.apply_normalizedF_smul, hB.apply_k_smul⟩,
    fun ⟨he, hf, hk⟩ => ⟨fun P => ?_⟩⟩
  induction P using normalized_induction D q with
  | algebraMap' c => simp [Algebra.algebraMap_eq_smul_one]
  | e i => simpa using he i
  | f i => simpa using hf i
  | k y => simpa using hk y
  | add a b ha hb =>
    intro v w
    simp only [add_smul, map_add, LinearMap.add_apply, unop_add, ha, hb]
  | mul a b ha hb =>
    intro v w
    rw [map_mul, unop_mul, mul_smul, mul_smul, ha, hb]

/-- The linear map `U → M^*`, `P ↦ (w ↦ c(φ(P) w))`. -/
private def preForm (c : M →ₗ[K] K) : U →ₗ[K] M →ₗ[K] K :=
  ((Algebra.lsmul K K M (A := U)).toLinearMap.compr₂ c) ∘ₗ
    (opLinearEquiv K).symm.toLinearMap ∘ₗ (kashiwaraPhi D q).toLinearEquiv.toLinearMap

private theorem preForm_apply (c : M →ₗ[K] K) (P : U) (w : M) :
    preForm c P w = c (unop (kashiwaraPhi D q P) • w) := by
  simp [preForm]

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
  have hsurj : Function.Surjective g := fun m => (hu m).imp fun P hP => (hg P).trans hP
  refine ⟨g.liftOfSurjective hsurj ⟨preForm c, hker⟩, fun P w => ?_⟩
  rw [← hg, LinearMap.equivOfSurjective_apply hsurj hker, preForm_apply]

end Module

/-! ### The coefficient of the highest vector -/

private theorem ker_negativeHalfSmul_le (hq : q ≠ 0) (hlam : D.IsDominant lam) :
    (negativeHalfSmul (D := D) (q := q) (highestVector D q lam)).ker ≤
      (halfAugmentation _ (cartanBraiding_symm D q)).toLinearMap.ker := fun x hx => by
  rw [LinearMap.mem_ker, negativeHalfSmul_apply,
    negativeHalf_smul_highestVector_eq_zero_iff hq hlam] at hx
  exact integrableKernel_le_ker_halfAugmentation D q lam hx

/-- The functional `x⁻ u_λ ↦ ε(x)` on `V(λ)`. -/
private def highestCoeff (hq : q ≠ 0) (hlam : D.IsDominant lam) : V →ₗ[K] K :=
  (negativeHalfSmul (highestVector D q lam)).liftOfSurjective
    (negativeHalfSmul_surjective highestVector_mem_weightSpace e_smul_highestVector
      span_highestVector)
    ⟨(halfAugmentation _ (cartanBraiding_symm D q)).toLinearMap,
      ker_negativeHalfSmul_le hq hlam⟩

variable (hq : q ≠ 0) (hlam : D.IsDominant lam)

private theorem highestCoeff_negativeHalf_smul (x : H) :
    highestCoeff hq hlam (negativeHalf D q x • highestVector D q lam) =
      halfAugmentation _ _ x := by
  rw [← negativeHalfSmul_apply, highestCoeff,
    LinearMap.equivOfSurjective_apply (f := negativeHalfSmul (highestVector D q lam))
      (negativeHalfSmul_surjective highestVector_mem_weightSpace e_smul_highestVector
        span_highestVector) (ker_negativeHalfSmul_le hq hlam),
    AlgHom.toLinearMap_apply]

private theorem highestCoeff_highestVector :
    highestCoeff hq hlam (highestVector D q lam) = 1 := by
  simpa using highestCoeff_negativeHalf_smul hq hlam 1

private theorem highestCoeff_f_smul (i : ι) (v : V) : highestCoeff hq hlam (f D q i • v) = 0 := by
  obtain ⟨x, rfl⟩ := exists_negativeHalf_smul_highestVector_eq v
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

/-- `c(φ(x⁻ K_w z⁺) u_λ) = ε(z) q^⟨λ, w⟩ ε(x)`. -/
private theorem highestCoeff_kashiwaraPhi_mon_smul (x : H) (w : Y) (z : H) :
    highestCoeff hq hlam (unop (kashiwaraPhi D q
      (negativeHalf D q x * (k D q w * positiveHalf D q z))) • highestVector D q lam) =
      halfAugmentation _ _ z * (q ^ D.pairing lam w * halfAugmentation _ _ x) := by
  have h : unop (kashiwaraPhi D q (negativeHalf D q x * (k D q w * positiveHalf D q z))) •
      highestVector D q lam = unop (kashiwaraPhi D q (positiveHalf D q z)) • k D q w •
        halfAugmentation _ _ x • highestVector D q lam := by
    rw [map_mul, map_mul, unop_mul, unop_mul, mul_smul, mul_smul, kashiwaraPhi_k, unop_op,
      kashiwaraPhi_negativeHalf_smul_of_forall_e_smul_eq_zero e_smul_highestVector]
  rw [h, highestCoeff_kashiwaraPhi_positiveHalf_smul, smul_comm (k D q w) (_ : K),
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
    rw [highestCoeff_kashiwaraPhi_mon_smul, negativeHalf_mul_k_mul_positiveHalf_smul
      highestVector_mem_weightSpace e_smul_highestVector, map_smul,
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
theorem isContravariant_contravariantForm : IsContravariant D q (contravariantForm hq hlam) where
  apply_smul_left P v w := by
    obtain ⟨Q, rfl⟩ := exists_smul_highestVector_eq v
    rw [← mul_smul, contravariantForm_smul_highestVector, contravariantForm_smul_highestVector,
      map_mul, unop_mul, mul_smul]

/-- `(u_λ, x⁻ u_λ) = ε(x)`. -/
@[simp] theorem contravariantForm_highestVector_negativeHalf_smul (x : H) :
    contravariantForm hq hlam (highestVector D q lam)
      (negativeHalf D q x • highestVector D q lam) = halfAugmentation _ _ x := by
  rw [(isContravariant_contravariantForm hq hlam).apply_negativeHalf_smul_right
    e_smul_highestVector, contravariantForm_highestVector, mul_one]

/-- `(x⁻ u_λ, u_λ) = ε(x)`. -/
@[simp] theorem contravariantForm_negativeHalf_smul_highestVector (x : H) :
    contravariantForm hq hlam (negativeHalf D q x • highestVector D q lam)
      (highestVector D q lam) = halfAugmentation _ _ x := by
  rw [(isContravariant_contravariantForm hq hlam).apply_negativeHalf_smul_left
    e_smul_highestVector, contravariantForm_highestVector, mul_one]

/-! ### Uniqueness and symmetry -/

/-- Two contravariant forms on `V(λ)` with the same value at `(u_λ, u_λ)` are equal, for every `q`,
including `q = 0`, and every weight `λ`. -/
theorem IsContravariant.ext_highestVector {B B' : LinearMap.BilinForm K V}
    (hB : IsContravariant D q B) (hB' : IsContravariant D q B')
    (h : B (highestVector D q lam) (highestVector D q lam) =
      B' (highestVector D q lam) (highestVector D q lam)) : B = B' := by
  ext v w
  obtain ⟨P, rfl⟩ := exists_smul_highestVector_eq v
  rw [hB.apply_smul_left, hB'.apply_smul_left]
  obtain ⟨x, hx⟩ := exists_negativeHalf_smul_highestVector_eq
    (unop (kashiwaraPhi D q P) • w)
  rw [← hx, hB.apply_negativeHalf_smul_right e_smul_highestVector,
    hB'.apply_negativeHalf_smul_right e_smul_highestVector, h]

/-- **Uniqueness of the contravariant form.** -/
theorem IsContravariant.eq_contravariantForm {B : LinearMap.BilinForm K V}
    (hB : IsContravariant D q B) (h : B (highestVector D q lam) (highestVector D q lam) = 1) :
    B = contravariantForm hq hlam :=
  hB.ext_highestVector (isContravariant_contravariantForm hq hlam) (by simpa using h)

/-- The contravariant form is symmetric. -/
theorem contravariantForm_isSymm : (contravariantForm hq hlam).IsSymm :=
  LinearMap.BilinForm.isSymm_iff_flip.mpr
    ((isContravariant_contravariantForm hq hlam).flip.eq_contravariantForm hq hlam (by simp))

/-- `(fᵢ u_λ, fᵢ u_λ) = [⟨λ, hᵢ⟩]ᵢ`, the quantum integer at `qᵢ`. -/
@[simp] theorem contravariantForm_normalizedF_smul_highestVector (i : ι) :
    contravariantForm hq hlam (normalizedF D q i • highestVector D q lam)
        (normalizedF D q i • highestVector D q lam) =
      quantumInteger (q ^ D.symmetrizer i) (D.coweight lam i) := by
  rw [(isContravariant_contravariantForm hq hlam).apply_normalizedF_smul_self
    highestVector_mem_weightSpace (e_smul_highestVector i), contravariantForm_highestVector,
    mul_one]

end TauCeti.QuantizedEnvelopingAlgebra
