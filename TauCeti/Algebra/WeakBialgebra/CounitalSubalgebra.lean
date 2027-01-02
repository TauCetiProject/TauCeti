/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WeakBialgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Counital subalgebras of a weak bialgebra

The images of the source and target counital maps form commuting subalgebras. They play
the role of base algebras in the tensor product of representations. In particular,
the target subalgebra carries the unit representation.

We characterize the two images by the coproduct, by contracting the outer legs of the
weak unit identities. This part of the base algebra theory needs no antipode.

## References

* G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, §2.2 and Theorem 2.10.
-/

public section

open Coalgebra TensorProduct

namespace TauCeti.WeakBialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakBialgebra R A]

-- Contract the first leg of both weak unit identities.
private theorem comul_targetCounit_both (a : A) :
    comul (R := R) (targetCounit R a) = (targetCounit R a ⊗ₜ[R] 1) * comul 1 ∧
    comul (R := R) (targetCounit R a) = comul 1 * (targetCounit R a ⊗ₜ[R] 1) := by
  let f := LinearMap.tensorComponent (M := A ⊗[R] A) (counit ∘ₗ LinearMap.mulRight R a) ∘ₗ
    (TensorProduct.comm R A (A ⊗[R] A)).toLinearMap
  have h := And.intro (congrArg f (lTensor_comul_comul_one (R := R) (A := A)))
    (congrArg f (lTensor_comul_comul_one_swap (R := R) (A := A)))
  simpa [f, targetCounit_apply, ← (ℛ R (1 : A)).eq, map_sum, sum_tmul, tmul_sum,
    Finset.sum_mul, Finset.mul_sum, smul_tmul', smul_mul_assoc, mul_smul_comm] using h

/-- The coproduct of a target element is obtained by multiplying the first leg of
the coproduct of the unit on the left. -/
theorem comul_targetCounit (a : A) :
    comul (R := R) (targetCounit R a) = (targetCounit R a ⊗ₜ[R] 1) * comul 1 :=
  (comul_targetCounit_both (R := R) a).1

/-- A target element can equally multiply the first leg on the right. -/
theorem comul_targetCounit' (a : A) :
    comul (R := R) (targetCounit R a) = comul 1 * (targetCounit R a ⊗ₜ[R] 1) :=
  (comul_targetCounit_both (R := R) a).2

-- Contract the last leg of both weak unit identities.
private theorem comul_sourceCounit_both (a : A) :
    comul (R := R) (sourceCounit R a) = comul 1 * (1 ⊗ₜ[R] sourceCounit R a) ∧
    comul (R := R) (sourceCounit R a) = (1 ⊗ₜ[R] sourceCounit R a) * comul 1 := by
  let f := LinearMap.tensorComponent (M := A ⊗[R] A) (counit ∘ₗ LinearMap.mulLeft R a) ∘ₗ
    (TensorProduct.assoc R A A A).symm.toLinearMap
  have h := And.intro (congrArg f (lTensor_comul_comul_one (R := R) (A := A)))
    (congrArg f (lTensor_comul_comul_one_swap (R := R) (A := A)))
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coassoc_symm_apply] at h
  simpa [sourceCounit_apply, ← (ℛ R (1 : A)).eq, map_sum, sum_tmul, tmul_sum,
    Finset.sum_mul, Finset.mul_sum, tmul_smul, smul_tmul', smul_mul_assoc, mul_smul_comm] using h

/-- A source element multiplies the second leg of the coproduct of the unit. -/
theorem comul_sourceCounit (a : A) :
    comul (R := R) (sourceCounit R a) = comul 1 * (1 ⊗ₜ[R] sourceCounit R a) :=
  (comul_sourceCounit_both (R := R) a).1

/-- A source element can equally multiply the second leg on the left. -/
theorem comul_sourceCounit' (a : A) :
    comul (R := R) (sourceCounit R a) = (1 ⊗ₜ[R] sourceCounit R a) * comul 1 :=
  (comul_sourceCounit_both (R := R) a).2

/-- The target counital map fixes exactly the elements satisfying the target coproduct law. -/
theorem targetCounit_eq_self_iff (x : A) :
    targetCounit R x = x ↔ comul x = comul 1 * (x ⊗ₜ[R] 1) := by
  constructor
  · intro hx
    simpa only [hx] using comul_targetCounit' (R := R) x
  · intro hx
    rw [targetCounit_apply, ← hx, ← LinearMap.comp_apply, lift_lsmul_comp_counit_comp_comul,
      LinearMap.id_apply]

/-- The source counital map fixes exactly the elements satisfying the source coproduct law. -/
theorem sourceCounit_eq_self_iff (x : A) :
    sourceCounit R x = x ↔ comul x = (1 ⊗ₜ[R] x) * comul 1 := by
  constructor
  · intro hx
    simpa only [hx] using comul_sourceCounit' (R := R) x
  · intro hx
    rw [sourceCounit_apply, ← hx, lTensor_counit_comul]
    simp

/-- Right multiplication by a target element acts on the first leg of the coproduct. -/
theorem comul_mul_targetCounit (a b : A) :
    comul (R := R) (a * targetCounit R b) = comul a * (targetCounit R b ⊗ₜ[R] 1) := by
  rw [comul_mul, comul_targetCounit', ← mul_assoc, ← comul_mul, mul_one]

/-- Left multiplication by a source element acts on the second leg of the coproduct. -/
theorem comul_sourceCounit_mul (a b : A) :
    comul (R := R) (sourceCounit R a * b) = (1 ⊗ₜ[R] sourceCounit R a) * comul b := by
  rw [comul_mul, comul_sourceCounit', mul_assoc, ← comul_mul, one_mul]

variable (R A) in
/-- The target base algebra, the image of the target counital map. -/
def targetSubalgebra : Subalgebra R A :=
  (LinearMap.range (targetCounit R)).toSubalgebra ⟨1, targetCounit_one⟩ <| by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨_, (targetCounit_eq_self_iff _).2 ?_⟩
    rw [comul_mul_targetCounit, comul_targetCounit', mul_assoc]
    simp

variable (R A) in
/-- The source base algebra, the image of the source counital map. -/
def sourceSubalgebra : Subalgebra R A :=
  (LinearMap.range (sourceCounit R)).toSubalgebra ⟨1, sourceCounit_one⟩ <| by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨_, (sourceCounit_eq_self_iff _).2 ?_⟩
    rw [comul_sourceCounit_mul, comul_sourceCounit', ← mul_assoc]
    simp

/-- The underlying submodule of the target base is the range of its counital map. -/
@[simp]
theorem targetSubalgebra_toSubmodule :
    (targetSubalgebra R A).toSubmodule = LinearMap.range (targetCounit R) := by
  unfold targetSubalgebra
  exact Submodule.toSubalgebra_toSubmodule _ _ _

/-- The underlying submodule of the source base is the range of its counital map. -/
@[simp]
theorem sourceSubalgebra_toSubmodule :
    (sourceSubalgebra R A).toSubmodule = LinearMap.range (sourceCounit R) := by
  unfold sourceSubalgebra
  exact Submodule.toSubalgebra_toSubmodule _ _ _

@[simp]
theorem mem_targetSubalgebra_iff {x : A} :
    x ∈ targetSubalgebra R A ↔ targetCounit R x = x := by
  rw [← Subalgebra.mem_toSubmodule, targetSubalgebra_toSubmodule]
  exact LinearMap.IsIdempotentElem.mem_range_iff (LinearMap.ext targetCounit_targetCounit)

@[simp]
theorem mem_sourceSubalgebra_iff {x : A} :
    x ∈ sourceSubalgebra R A ↔ sourceCounit R x = x := by
  rw [← Subalgebra.mem_toSubmodule, sourceSubalgebra_toSubmodule]
  exact LinearMap.IsIdempotentElem.mem_range_iff (LinearMap.ext sourceCounit_sourceCounit)

@[simp]
theorem targetCounit_coe (x : targetSubalgebra R A) :
    targetCounit R (x : A) = x := mem_targetSubalgebra_iff.mp x.property

@[simp]
theorem sourceCounit_coe (x : sourceSubalgebra R A) :
    sourceCounit R (x : A) = x := mem_sourceSubalgebra_iff.mp x.property

/-- The target projection is linear for left multiplication by the target base. -/
@[simp]
theorem targetCounit_targetCounit_mul (a b : A) :
    targetCounit R (targetCounit R a * b) = targetCounit R a * targetCounit R b := by
  rw [← targetCounit_mul_targetCounit]
  exact mem_targetSubalgebra_iff.mp ((targetSubalgebra R A).mul_mem (by simp) (by simp))

/-- The source projection is linear for right multiplication by the source base. -/
@[simp]
theorem sourceCounit_mul_sourceCounit (a b : A) :
    sourceCounit R (a * sourceCounit R b) = sourceCounit R a * sourceCounit R b := by
  rw [← sourceCounit_sourceCounit_mul]
  exact mem_sourceSubalgebra_iff.mp ((sourceSubalgebra R A).mul_mem (by simp) (by simp))

@[simp]
theorem targetCounit_coe_mul (t : targetSubalgebra R A) (b : A) :
    targetCounit R ((t : A) * b) = (t : A) * targetCounit R b := by
  simpa only [targetCounit_coe] using targetCounit_targetCounit_mul (R := R) (t : A) b

@[simp]
theorem sourceCounit_mul_coe (b : A) (s : sourceSubalgebra R A) :
    sourceCounit R (b * (s : A)) = sourceCounit R b * (s : A) := by
  simpa only [sourceCounit_coe] using sourceCounit_mul_sourceCounit (R := R) b (s : A)

variable (R A) in
/-- The target projection with codomain restricted to the target base. -/
def targetProjection : A →ₗ[R] targetSubalgebra R A :=
  (targetCounit R).codRestrict (targetSubalgebra R A).toSubmodule fun x ↦
    mem_targetSubalgebra_iff.mpr (targetCounit_targetCounit x)

variable (R A) in
/-- The source projection with codomain restricted to the source base. -/
def sourceProjection : A →ₗ[R] sourceSubalgebra R A :=
  (sourceCounit R).codRestrict (sourceSubalgebra R A).toSubmodule fun x ↦
    mem_sourceSubalgebra_iff.mpr (sourceCounit_sourceCounit x)

@[simp]
theorem coe_targetProjection (a : A) : (targetProjection R A a : A) = targetCounit R a := (rfl)

@[simp]
theorem coe_sourceProjection (a : A) : (sourceProjection R A a : A) = sourceCounit R a := (rfl)

@[simp]
theorem targetProjection_coe (a : targetSubalgebra R A) : targetProjection R A a = a :=
  Subtype.ext (targetCounit_coe a)

@[simp]
theorem sourceProjection_coe (a : sourceSubalgebra R A) : sourceProjection R A a = a :=
  Subtype.ext (sourceCounit_coe a)

@[simp]
theorem targetProjection_one : targetProjection R A 1 = 1 :=
  Subtype.ext targetCounit_one

@[simp]
theorem sourceProjection_one : sourceProjection R A 1 = 1 :=
  Subtype.ext sourceCounit_one

@[simp]
theorem targetProjection_targetCounit (a : A) :
    targetProjection R A (targetCounit R a) = targetProjection R A a :=
  Subtype.ext (targetCounit_targetCounit a)

@[simp]
theorem sourceProjection_sourceCounit (a : A) :
    sourceProjection R A (sourceCounit R a) = sourceProjection R A a :=
  Subtype.ext (sourceCounit_sourceCounit a)

@[simp]
theorem targetProjection_mul_targetCounit (a b : A) :
    targetProjection R A (a * targetCounit R b) = targetProjection R A (a * b) :=
  Subtype.ext (targetCounit_mul_targetCounit a b)

@[simp]
theorem sourceProjection_sourceCounit_mul (a b : A) :
    sourceProjection R A (sourceCounit R a * b) = sourceProjection R A (a * b) :=
  Subtype.ext (sourceCounit_sourceCounit_mul a b)

@[simp]
theorem targetProjection_targetCounit_mul (a b : A) :
    targetProjection R A (targetCounit R a * b) = targetProjection R A a * targetProjection R A b :=
  Subtype.ext (targetCounit_targetCounit_mul a b)

@[simp]
theorem sourceProjection_mul_sourceCounit (a b : A) :
    sourceProjection R A (a * sourceCounit R b) = sourceProjection R A a * sourceProjection R A b :=
  Subtype.ext (sourceCounit_mul_sourceCounit a b)

@[simp]
theorem targetProjection_coe_mul (t : targetSubalgebra R A) (b : A) :
    targetProjection R A ((t : A) * b) = t * targetProjection R A b :=
  Subtype.ext (targetCounit_coe_mul t b)

@[simp]
theorem sourceProjection_mul_coe (b : A) (s : sourceSubalgebra R A) :
    sourceProjection R A (b * (s : A)) = sourceProjection R A b * s :=
  Subtype.ext (sourceCounit_mul_coe b s)

variable (R A) in
/-- The coproduct of the unit admits an expansion with the two legs in their respective
bases, even when the ambient algebra is not free. -/
theorem exists_sum_tmul_eq_comul_one :
    ∃ (I : Finset (A × A)) (s : A × A → sourceSubalgebra R A) (t : A × A → targetSubalgebra R A),
      ∑ i ∈ I, (s i : A) ⊗ₜ[R] (t i : A) = comul 1 := by
  let d := ℛ R (1 : A)
  refine ⟨d.index, fun i ↦ sourceProjection R A (d.left i),
    fun i ↦ targetProjection R A (d.right i), ?_⟩
  have h : (targetCounit R).lTensor A ((sourceCounit R).rTensor A (comul (R := R) (1 : A))) =
      comul 1 := by rw [rTensor_sourceCounit_comul_one, lTensor_targetCounit_comul_one]
  simpa [← d.eq] using h

/-- Source and target counital elements commute. -/
theorem commute_sourceCounit_targetCounit (a b : A) :
    Commute (sourceCounit R a) (targetCounit R b) := by
  -- Contract the second leg of the two expressions for the target coproduct.
  let f := LinearMap.tensorComponent (M := A) (counit ∘ₗ LinearMap.mulLeft R a)
  have h := congrArg f ((comul_targetCounit' (R := R) b).symm.trans (comul_targetCounit b))
  rw [commute_iff_eq]
  simpa [f, sourceCounit_apply, ← (ℛ R (1 : A)).eq, map_sum, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm] using h

/-- Every element of the source base commutes with every element of the target base. -/
theorem commute_of_mem_sourceSubalgebra_of_mem_targetSubalgebra {x y : A}
    (hx : x ∈ sourceSubalgebra R A) (hy : y ∈ targetSubalgebra R A) : Commute x y := by
  simpa only [mem_sourceSubalgebra_iff.mp hx, mem_targetSubalgebra_iff.mp hy] using
    commute_sourceCounit_targetCounit (R := R) x y

/-- The target counital map reverses products with a source element on the left. -/
theorem targetCounit_mul_of_mem_sourceSubalgebra {a b : A} (ha : a ∈ sourceSubalgebra R A) :
    targetCounit R (a * b) = targetCounit R b * targetCounit R a := by
  have hc := commute_of_mem_sourceSubalgebra_of_mem_targetSubalgebra ha
    (show targetCounit R b ∈ targetSubalgebra R A by simp)
  rw [← targetCounit_mul_targetCounit, hc.eq, targetCounit_targetCounit_mul]

/-- The source counital map reverses products with a target element on the right. -/
theorem sourceCounit_mul_of_mem_targetSubalgebra {a b : A} (hb : b ∈ targetSubalgebra R A) :
    sourceCounit R (a * b) = sourceCounit R b * sourceCounit R a := by
  have hc := commute_of_mem_sourceSubalgebra_of_mem_targetSubalgebra
    (show sourceCounit R a ∈ sourceSubalgebra R A by simp) hb
  rw [← sourceCounit_sourceCounit_mul, hc.eq, sourceCounit_mul_sourceCounit]

end TauCeti.WeakBialgebra
