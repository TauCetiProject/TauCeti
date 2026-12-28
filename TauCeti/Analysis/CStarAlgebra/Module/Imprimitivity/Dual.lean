/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Imprimitivity.Basic
public import TauCeti.Analysis.Normed.Module.Conjugate

/-!
# The conjugate of an imprimitivity bimodule

Let `X` be an `A`–`B` imprimitivity bimodule structure on `E`. The conjugate Banach space of `E`
is a `B`–`A` imprimitivity bimodule `E*`, with

* right action `(conj x) a = conj (a⋆ x)` and right inner product `⟨conj x, conj y⟩_A = _A⟨x, y⟩`,
* left action `b (conj x) = conj (x b⋆)` and left inner product `_B⟨conj x, conj y⟩ = ⟨x, y⟩_B`.

The right Hilbert `A`-module structure depends on `X` and not only on `E`, so it is carried by
the type synonym `X.Dual` of `TauCeti.Conjugate E`. The conjugate of the conjugate is the original
bimodule.

## Main declarations

* `TauCeti.ImprimitivityBimodule.Dual X`: the conjugate space of `E`, a right Hilbert `A`-module,
  with the conjugate-linear isometry `X.toDual : E ≃ₗᵢ⋆[ℂ] X.Dual`, written `x ↦ conj x`.
* `TauCeti.ImprimitivityBimodule.dual X`: the `B`–`A` imprimitivity bimodule structure on
  `X.Dual`, with `action_dual_apply` and `leftInner_dual`.
* `TauCeti.ImprimitivityBimodule.dualDual X`: the unitary `E ≅ E**`, which intertwines the left
  actions (`dualDual_action`) and preserves the left inner products (`leftInner_dualDual`).

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite CStarModule

namespace TauCeti

namespace ImprimitivityBimodule

variable {A B E : Type*} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E]

/-! ### The conjugate space as a right Hilbert `A`-module -/

/-- The conjugate Banach space of an `A`–`B` imprimitivity bimodule `X` on `E`, as the carrier of
a right Hilbert `A`-module. -/
def Dual (_X : ImprimitivityBimodule A B E) : Type _ := Conjugate E

variable (X : ImprimitivityBimodule A B E)

noncomputable instance instNormedAddCommGroupDual : NormedAddCommGroup X.Dual :=
  inferInstanceAs (NormedAddCommGroup (Conjugate E))

noncomputable instance instNormedSpaceDual : NormedSpace ℂ X.Dual :=
  inferInstanceAs (NormedSpace ℂ (Conjugate E))

instance instCompleteSpaceDual : CompleteSpace X.Dual :=
  inferInstanceAs (CompleteSpace (Conjugate E))

/-- The conjugate-linear isometry `x ↦ conj x` from an imprimitivity bimodule to its conjugate. -/
noncomputable def toDual : E ≃ₗᵢ⋆[ℂ] X.Dual where
  -- `X.Dual` is `Conjugate E`, with its instances.
  toLinearEquiv := (Conjugate.toConjL : E ≃L⋆[ℂ] Conjugate E).toLinearEquiv
  norm_map' x := (congrArg _ (congrFun Conjugate.coe_toConjL x)).trans (Conjugate.norm_toConj x)

@[simp]
theorem toDual_smul (c : ℂ) (x : E) : X.toDual (c • x) = star c • X.toDual x :=
  map_smulₛₗ X.toDual c x

@[simp]
theorem toDual_symm_smul (c : ℂ) (z : X.Dual) :
    X.toDual.symm (c • z) = star c • X.toDual.symm z :=
  map_smulₛₗ X.toDual.symm c z

/-- The right action `(conj x) a = conj (a⋆ x)` of `A` on the conjugate of an `A`–`B` imprimitivity
bimodule. -/
noncomputable instance instSMulDual : SMul Aᵐᵒᵖ X.Dual :=
  ⟨fun a z ↦ X.toDual (X.action (star (unop a)) (X.toDual.symm z))⟩

/-- The right action on the conjugate: `(conj x) a = conj (a⋆ x)`, for `a : Aᵐᵒᵖ`. -/
@[simp]
theorem smul_toDual (a : Aᵐᵒᵖ) (x : E) :
    a • X.toDual x = X.toDual (X.action (star (unop a)) x) := by
  -- the definition of the action, at `X.toDual x`
  have h : a • X.toDual x = X.toDual (X.action (star (unop a)) (X.toDual.symm (X.toDual x))) := rfl
  rw [h, LinearIsometryEquiv.symm_apply_apply]

theorem op_smul_toDual (a : A) (x : E) :
    op a • X.toDual x = X.toDual (X.action (star a) x) := by
  rw [smul_toDual, unop_op]

variable [PartialOrder A] [StarOrderedRing A]

/-- The conjugate of an `A`–`B` imprimitivity bimodule is a right Hilbert `A`-module with inner
product `⟨conj x, conj y⟩_A = _A⟨x, y⟩`. -/
noncomputable instance instCStarModuleDual : CStarModule Aᵐᵒᵖ X.Dual where
  inner z w := op (X.leftInner (X.toDual.symm z) (X.toDual.symm w))
  inner_add_right := by simp
  inner_self_nonneg := op_nonneg.2 (X.leftInner_self_nonneg _)
  inner_self := by simp
  inner_smul_right {a z w} := by
    obtain ⟨w, rfl⟩ := X.toDual.surjective w
    simp
  inner_smul_right_complex := by simp
  star_inner z w := by simp [← op_star]
  norm_eq_sqrt_norm_inner_self z := by
    rw [norm_op, norm_leftInner_self, Real.sqrt_sq (norm_nonneg _), LinearIsometryEquiv.norm_map]

@[simp]
theorem inner_toDual_toDual (x y : E) :
    inner Aᵐᵒᵖ (X.toDual x) (X.toDual y) = op (X.leftInner x y) := by
  -- the definition of the inner product, at `X.toDual x` and `X.toDual y`
  have h : inner Aᵐᵒᵖ (X.toDual x) (X.toDual y) =
    op (X.leftInner (X.toDual.symm (X.toDual x)) (X.toDual.symm (X.toDual y))) := rfl
  rw [h, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The conjugate of an imprimitivity bimodule is full, because the left inner product is. -/
theorem isFull_dual : CStarModule.IsFull Aᵐᵒᵖ X.Dual := by
  rw [isFull_mulOpposite_iff_dense]
  refine X.dense_span_leftInner.mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨(X.toDual x, X.toDual y), by simp⟩

/-! ### The left action of `B` on the conjugate -/

/-- The left action `b (conj x) = conj (x b⋆)` of `B` on the conjugate. -/
private noncomputable def dualAction : B →⋆ₙₐ[ℂ] AdjointableMap Aᵐᵒᵖ X.Dual X.Dual where
  toFun b := .ofAdjointPair (fun z ↦ X.toDual (op (star b) • X.toDual.symm z))
    (fun z ↦ X.toDual (op b • X.toDual.symm z)) fun z w ↦ by
      obtain ⟨x, rfl⟩ := X.toDual.surjective z
      obtain ⟨y, rfl⟩ := X.toDual.surjective w
      rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
        inner_toDual_toDual, inner_toDual_toDual, leftInner_op_smul_left, star_star]
  map_smul' c b := AdjointableMap.ext fun z ↦ by
    have := CStarModule.isScalarTower Bᵐᵒᵖ E
    rw [smul_apply, AdjointableMap.ofAdjointPair_apply, AdjointableMap.ofAdjointPair_apply,
      star_smul, op_smul, smul_assoc, toDual_smul, star_star, MonoidHom.id_apply]
  map_zero' := AdjointableMap.ext fun z ↦ by
    rw [AdjointableMap.ofAdjointPair_apply, star_zero, op_zero,
      (smulWithZero Bᵐᵒᵖ E).zero_smul, map_zero, zero_apply]
  map_add' b c := AdjointableMap.ext fun z ↦ by simp [star_add, op_add, CStarModule.add_smul]
  map_mul' b c := AdjointableMap.ext fun z ↦ by
    simp [star_mul, op_mul, (semigroupAction Bᵐᵒᵖ E).mul_smul]
  map_star' b := AdjointableMap.ext fun z ↦ by simp [AdjointableMap.star_eq_adjoint]

private theorem dualAction_toDual (b : B) (x : E) :
    X.dualAction b (X.toDual x) = X.toDual (op (star b) • x) :=
  (AdjointableMap.ofAdjointPair_apply ..).trans (by simp)

/-- **The conjugate bimodule.** The conjugate of an `A`–`B` imprimitivity bimodule is a `B`–`A`
imprimitivity bimodule, with `b (conj x) = conj (x b⋆)` and `_B⟨conj x, conj y⟩ = ⟨x, y⟩_B`. -/
noncomputable def dual : ImprimitivityBimodule B A X.Dual :=
  ofLeftInner X.dualAction
    (fun z w ↦ unop (inner Bᵐᵒᵖ (X.toDual.symm z) (X.toDual.symm w))) X.isFull_dual
    (fun b z w ↦ by
      obtain ⟨x, rfl⟩ := X.toDual.surjective z
      rw [dualAction_toDual]
      simp)
    (fun z w v ↦ by
      obtain ⟨x, rfl⟩ := X.toDual.surjective z
      obtain ⟨y, rfl⟩ := X.toDual.surjective w
      obtain ⟨u, rfl⟩ := X.toDual.surjective v
      rw [dualAction_toDual, inner_toDual_toDual, op_smul_toDual, star_leftInner,
        action_leftInner_apply]
      simp [← unop_star])
    (by
      refine (isFull_mulOpposite_iff_dense.1 X.isFull).mono (Submodule.span_mono ?_)
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact ⟨(X.toDual x, X.toDual y), by simp⟩)

/-- The left action on the conjugate bimodule: `b (conj x) = conj (x b⋆)`. -/
@[simp]
theorem action_dual_apply (b : B) (x : E) :
    X.dual.action b (X.toDual x) = X.toDual (op (star b) • x) := by
  rw [dual, action_ofLeftInner, dualAction_toDual]

/-- The left inner product of the conjugate bimodule: `_B⟨conj x, conj y⟩ = ⟨x, y⟩_B`. -/
@[simp]
theorem leftInner_dual (x y : E) :
    X.dual.leftInner (X.toDual x) (X.toDual y) = unop (inner Bᵐᵒᵖ x y) := by
  rw [dual, leftInner_ofLeftInner, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-! ### The conjugate of the conjugate -/

/-- The unitary `E ≅ E**`, `x ↦ conj (conj x)`, of right Hilbert `B`-modules. -/
noncomputable def dualDual : CStarModuleUnitary Bᵐᵒᵖ E X.dual.Dual :=
  .ofSurjective (fun x ↦ X.dual.toDual (X.toDual x))
    (X.dual.toDual.surjective.comp X.toDual.surjective) fun x y ↦ by
      rw [inner_toDual_toDual, leftInner_dual, op_unop]

@[simp]
theorem dualDual_apply (x : E) : X.dualDual x = X.dual.toDual (X.toDual x) :=
  CStarModuleUnitary.ofSurjective_apply ..

/-- The unitary `E ≅ E**` commutes with the left actions of `A`. -/
theorem dualDual_action (a : A) (x : E) :
    X.dualDual (X.action a x) = X.dual.dual.action a (X.dualDual x) := by
  rw [dualDual_apply, dualDual_apply, action_dual_apply, op_smul_toDual, star_star]

/-- The unitary `E ≅ E**` preserves the left inner products. -/
theorem leftInner_dualDual (x y : E) :
    X.dual.dual.leftInner (X.dualDual x) (X.dualDual y) = X.leftInner x y := by
  rw [dualDual_apply, dualDual_apply, leftInner_dual, inner_toDual_toDual, unop_op]

end ImprimitivityBimodule

end TauCeti
