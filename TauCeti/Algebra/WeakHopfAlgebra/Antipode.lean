/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import TauCeti.Algebra.WeakBialgebra.CounitalSubalgebra
public import TauCeti.Algebra.WeakHopfAlgebra.Basic
import TauCeti.Algebra.WeakBialgebra.Convolution
import TauCeti.Algebra.Coalgebra.Convolution.TensorProduct

/-!
# The antipode as an anti-algebra map

The antipode of a weak Hopf algebra fixes the unit and reverses multiplication. The proof
compares two generalized inverses of multiplication in the convolution algebra on
`A ⊗ A →ₗ[R] A`. Their products with multiplication are the two counital maps composed
with multiplication. The restrictions to the two counital bases take values in the
opposite bases, which supplies the action of the target base on the right of a left module.

## References

* G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, Lemma 2.9 and Theorem 2.10.
* Mathlib's `HopfAlgebra.antipode_comp_mul_comp_comm` uses convolution to prove the
  corresponding theorem for ordinary Hopf algebras.
-/

public section

open Coalgebra TensorProduct WithConv

namespace TauCeti.WeakHopfAlgebra

open WeakBialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

local notation "𝑰" => toConv (LinearMap.id : A →ₗ[R] A)
local notation "𝑺" => toConv (antipode R (A := A))
local notation "𝑻" => toConv (targetCounit R (A := A))
local notation "𝑷" => toConv (sourceCounit R (A := A))
local notation "μ" => LinearMap.mul' R A

private theorem id_convMul_antipode : 𝑰 * 𝑺 = 𝑻 := by
  ext a
  simpa only [LinearMap.convMul_apply, ofConv_toConv, LinearMap.lTensor_def] using
    mul_antipode_lTensor_comul_apply (R := R) a

private theorem antipode_convMul_id : 𝑺 * 𝑰 = 𝑷 := by
  ext a
  simpa only [LinearMap.convMul_apply, ofConv_toConv, LinearMap.rTensor_def] using
    mul_antipode_rTensor_comul_apply (R := R) a

private theorem sourceCounit_convMul_antipode : 𝑷 * 𝑺 = 𝑺 := by
  ext a
  simpa using mul_map_sourceCounit_antipode_comul_apply (R := R) a

private theorem antipode_convMul_targetCounit : 𝑺 * 𝑻 = 𝑺 := by
  rw [← id_convMul_antipode, ← mul_assoc, antipode_convMul_id, sourceCounit_convMul_antipode]

/-- The antipode of a weak Hopf algebra preserves its counit. -/
@[simp]
theorem counit_antipode (a : A) : counit (R := R) (antipode R a) = counit a := by
  have hc : counit ∘ₗ μ ∘ₗ TensorProduct.map (sourceCounit R) (antipode R) =
      counit ∘ₗ μ ∘ₗ (antipode R).lTensor A := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [← counit_targetCounit a, ← mul_map_sourceCounit_antipode_comul_apply (R := R) a,
    ← mul_antipode_lTensor_comul_apply (R := R) a]
  exact LinearMap.congr_fun hc (comul a)

/-- The antipode of a weak Hopf algebra fixes the unit. -/
@[simp]
theorem antipode_one : antipode R (1 : A) = 1 := by
  rw [← mul_map_sourceCounit_antipode_comul_apply,
    ← LinearMap.id_comp (sourceCounit R (A := A)),
    ← LinearMap.map_rTensor, rTensor_sourceCounit_comul_one, ← LinearMap.lTensor_def,
    mul_antipode_lTensor_comul_apply, targetCounit_one]

/-- On the target counital image, the antipode agrees with the source counital map. -/
@[simp]
theorem antipode_targetCounit (a : A) :
    antipode R (targetCounit R a) = sourceCounit R (targetCounit R a) := by
  have hcomul : (targetCounit R).lTensor A (comul (targetCounit R a)) =
      comul (targetCounit R a) := by
    rw [comul_targetCounit, ← LinearMap.mulLeft_apply (R := R), LinearMap.mulLeft_tmul,
      LinearMap.mulLeft_one, ← LinearMap.rTensor_def, LinearMap.lTensor_rTensor_comm,
      lTensor_targetCounit_comul_one]
  calc
    _ = (𝑺 * 𝑻) (targetCounit R a) := by rw [antipode_convMul_targetCounit]
    _ = (𝑺 * 𝑰) (targetCounit R a) := by
      have hh := congrArg ((antipode R).rTensor A) hcomul
      simpa only [LinearMap.convMul_apply, ofConv_toConv, LinearMap.rTensor_def,
        LinearMap.map_lTensor, LinearMap.id_comp] using congrArg μ hh
    _ = _ := by rw [antipode_convMul_id]

/-- On the source counital image, the antipode agrees with the target counital map. -/
@[simp]
theorem antipode_sourceCounit (a : A) :
    antipode R (sourceCounit R a) = targetCounit R (sourceCounit R a) := by
  have hcomul : (sourceCounit R).rTensor A (comul (sourceCounit R a)) =
      comul (sourceCounit R a) := by
    rw [comul_sourceCounit', ← LinearMap.mulLeft_apply (R := R), LinearMap.mulLeft_tmul,
      LinearMap.mulLeft_one, ← LinearMap.lTensor_def, ← LinearMap.lTensor_rTensor_comm,
      rTensor_sourceCounit_comul_one]
  calc
    _ = (𝑷 * 𝑺) (sourceCounit R a) := by rw [sourceCounit_convMul_antipode]
    _ = (𝑰 * 𝑺) (sourceCounit R a) := by
      have hh := congrArg ((antipode R).lTensor A) hcomul
      simpa only [LinearMap.convMul_apply, ofConv_toConv, LinearMap.lTensor_def,
        LinearMap.map_rTensor, LinearMap.id_comp] using congrArg μ hh
    _ = _ := by rw [id_convMul_antipode]

/-- The antipode sends the target base into the source base. -/
theorem antipode_mem_sourceSubalgebra {a : A} (ha : a ∈ targetSubalgebra R A) :
    antipode R a ∈ sourceSubalgebra R A := by
  rw [← mem_targetSubalgebra_iff.mp ha, antipode_targetCounit, mem_sourceSubalgebra_iff]
  exact sourceCounit_sourceCounit _

/-- The antipode sends the source base into the target base. -/
theorem antipode_mem_targetSubalgebra {a : A} (ha : a ∈ sourceSubalgebra R A) :
    antipode R a ∈ targetSubalgebra R A := by
  rw [← mem_sourceSubalgebra_iff.mp ha, antipode_sourceCounit, mem_targetSubalgebra_iff]
  exact targetCounit_targetCounit _

-- Embed a convolution map on either factor by applying the counit to the other.
local notation "L(" f ")" => mulTensor f (1 : WithConv (A →ₗ[R] A))
local notation "D(" f ")" => mulTensor (1 : WithConv (A →ₗ[R] A)) f

private theorem mul_eq_left_id_mul_right_id :
    toConv (μ : A ⊗[R] A →ₗ[R] A) = L(𝑰) * D(𝑰) := by
  rw [mulTensor_convMul_of_commute]
  · exact ofConv_injective (TensorProduct.ext' fun a b => by simp)
  · intro x y
    simp [LinearMap.convOne_apply, Algebra.commute_algebraMap_left]

private theorem commute_left_sourceCounit_right_targetCounit :
    Commute (L(𝑷)) (D(𝑻)) := by
  unfold Commute SemiconjBy
  rw [mulTensor_convMul_of_commute, mulTensor_convMul_of_commute]
  · simp
  · exact fun a b => (commute_sourceCounit_targetCounit (R := R) a b).symm
  · intro x y
    simp [LinearMap.convOne_apply, Algebra.commute_algebraMap_left]

-- Compare the antipode after multiplication with the product of antipodes in reverse order.
local notation "m" => toConv (μ : A ⊗[R] A →ₗ[R] A)
local notation "g" => toConv (antipode R ∘ₗ μ)
local notation "h" => D(𝑺) * L(𝑺)

private theorem mul_candidateAntipode :
    m * h = toConv (targetCounit R ∘ₗ μ) := by
  refine ofConv_injective (TensorProduct.ext' fun a b => ?_)
  let ra := ℛ R a
  let rb := ℛ R b
  rw [LinearMap.convMul_apply_tmul _ _ ra rb]
  simp only [LinearMap.mul'_apply, mulTensor_one_left_mul_one_right_apply_tmul,
    LinearMap.comp_apply]
  calc
    _ = ∑ i ∈ ra.index, ra.left i * targetCounit R b * antipode R (ra.right i) := by
      have hb := rb.convMul_apply 𝑰 𝑺
      rw [id_convMul_antipode] at hb
      simp only [LinearMap.id_apply] at hb
      simp_rw [hb, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = targetCounit R (a * b) := by
      rw [← targetCounit_mul_targetCounit,
        ← mul_antipode_lTensor_comul_apply (a * targetCounit R b),
        comul_mul_targetCounit, ← ra.eq]
      simp [Finset.sum_mul, map_sum]

private theorem candidateAntipode_mul :
    h * m = toConv (sourceCounit R ∘ₗ μ) := by
  refine ofConv_injective (TensorProduct.ext' fun a b => ?_)
  let ra := ℛ R a
  let rb := ℛ R b
  rw [LinearMap.convMul_apply_tmul _ _ ra rb, Finset.sum_comm]
  simp only [LinearMap.mul'_apply, mulTensor_one_left_mul_one_right_apply_tmul,
    LinearMap.comp_apply]
  calc
    _ = ∑ j ∈ rb.index, antipode R (rb.left j) * sourceCounit R a * rb.right j := by
      have ha := ra.convMul_apply 𝑺 𝑰
      rw [antipode_convMul_id] at ha
      simp only [LinearMap.id_apply] at ha
      simp_rw [ha, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = sourceCounit R (a * b) := by
      rw [← sourceCounit_sourceCounit_mul,
        ← mul_antipode_rTensor_comul_apply (sourceCounit R a * b),
        comul_sourceCounit_mul, ← rb.eq]
      simp [Finset.mul_sum, map_sum, mul_assoc]

private theorem candidateAntipode_mul_mul_candidateAntipode : h * m * h = h := by
  rw [mul_eq_left_id_mul_right_id]
  calc
    _ = D(𝑺) * (L(𝑺) * L(𝑰)) * (D(𝑰) * D(𝑺)) * L(𝑺) := by simp only [mul_assoc]
    _ = D(𝑺) * L(𝑷) * D(𝑻) * L(𝑺) := by
      rw [mulTensor_one_mul_mulTensor_one, one_mulTensor_mul_one_mulTensor,
        antipode_convMul_id, id_convMul_antipode]
    _ = (D(𝑺) * D(𝑻)) * (L(𝑷) * L(𝑺)) := by
      rw [mul_assoc (D(𝑺)) (L(𝑷)), commute_left_sourceCounit_right_targetCounit.eq]
      simp only [mul_assoc]
    _ = h := by
      rw [mulTensor_one_mul_mulTensor_one, one_mulTensor_mul_one_mulTensor,
        sourceCounit_convMul_antipode, antipode_convMul_targetCounit]

/-- The antipode of a weak Hopf algebra reverses multiplication. -/
@[simp]
theorem antipode_mul_antidistrib (a b : A) :
    antipode R (a * b) = antipode R b * antipode R a := by
  have hsource : g * m = toConv (sourceCounit R ∘ₗ μ) := by
    simpa only [ofConv_toConv, LinearMap.id_comp, antipode_convMul_id] using
      (toConv_comp_mul'_convMul 𝑺 𝑰).symm
  have htarget : m * g = toConv (targetCounit R ∘ₗ μ) := by
    simpa only [ofConv_toConv, LinearMap.id_comp, id_convMul_antipode] using
      (toConv_comp_mul'_convMul 𝑰 𝑺).symm
  have hg : g * m * g = g := by
    rw [hsource]
    simpa only [ofConv_toConv, sourceCounit_convMul_antipode] using
      (toConv_comp_mul'_convMul 𝑷 𝑺).symm
  have heq : g = h := calc
    g = g * m * g := hg.symm
    _ = h * m * h := by
      rw [hsource, ← candidateAntipode_mul, mul_assoc, htarget,
        ← mul_candidateAntipode, ← mul_assoc]
    _ = h := candidateAntipode_mul_mul_candidateAntipode
  simpa only [ofConv_toConv, LinearMap.comp_apply, LinearMap.mul'_apply,
    mulTensor_one_left_mul_one_right_apply_tmul] using
    congrArg (fun f => f.ofConv (a ⊗ₜ[R] b)) heq

variable (R A) in
/-- The antipode as an algebra homomorphism to the opposite algebra. -/
def antipodeAlgHomOp : A →ₐ[R] Aᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ antipode R)
    (MulOpposite.op_injective (by simp))
    (fun x y => MulOpposite.op_injective (by simp))

/-- The anti-algebra map associated to the antipode evaluates by taking its opposite. -/
@[simp]
theorem antipodeAlgHomOp_apply (a : A) :
    antipodeAlgHomOp R A a = MulOpposite.op (antipode R a) := (rfl)

variable (R A) in
/-- The antipode restricts to a homomorphism from the target base into the opposite source
base. This homomorphism induces a right target-base action on any left module. -/
def antipodeTargetAlgHomOp : targetSubalgebra R A →ₐ[R] (sourceSubalgebra R A).op :=
  ((antipodeAlgHomOp R A).comp (targetSubalgebra R A).val).codRestrict _ fun x =>
    Subalgebra.mem_op.mpr (antipode_mem_sourceSubalgebra x.property)

/-- The restricted target-base map is the antipode on underlying elements. -/
@[simp]
theorem coe_antipodeTargetAlgHomOp_apply (x : targetSubalgebra R A) :
    (antipodeTargetAlgHomOp R A x : Aᵐᵒᵖ) = MulOpposite.op (antipode R (x : A)) := (rfl)

variable (R A) in
/-- The antipode restricts to a homomorphism from the source base into the opposite target
base. -/
def antipodeSourceAlgHomOp : sourceSubalgebra R A →ₐ[R] (targetSubalgebra R A).op :=
  ((antipodeAlgHomOp R A).comp (sourceSubalgebra R A).val).codRestrict _ fun x =>
    Subalgebra.mem_op.mpr (antipode_mem_targetSubalgebra x.property)

/-- The restricted source-base map is the antipode on underlying elements. -/
@[simp]
theorem coe_antipodeSourceAlgHomOp_apply (x : sourceSubalgebra R A) :
    (antipodeSourceAlgHomOp R A x : Aᵐᵒᵖ) = MulOpposite.op (antipode R (x : A)) := (rfl)

end TauCeti.WeakHopfAlgebra
