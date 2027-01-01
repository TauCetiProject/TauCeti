/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Completion
public import TauCeti.Analysis.CStarAlgebra.Module.Imprimitivity.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Topology.Algebra.Module.Span

/-!
# Pre-imprimitivity bimodules and their completions

Let `α : A₀ → A` and `β : B₀ → B` be `⋆`-homomorphisms into C⋆-algebras, for instance the
inclusions of dense `⋆`-subalgebras. An `A₀`–`B₀` *pre-imprimitivity bimodule* is an
`A₀`–`B₀` bimodule `E₀` with a left `A₀`-valued and a right `B₀`-valued pre-inner product, positive
in `A` and in `B`, whose values span dense subspaces of `A` and of `B`, such that

* `⟨a x, y⟩_B = ⟨x, a⋆ y⟩_B` and `_A⟨x b, y⟩ = _A⟨x, y b⋆⟩`,
* `_A⟨x, y⟩ z = x ⟨y, z⟩_B`.

If moreover `⟨a x, a x⟩_B ≤ ‖a‖² ⟨x, x⟩_B` and `_A⟨x b, x b⟩ ≤ ‖b‖² _A⟨x, x⟩`, then the separated
completion of `E₀` for the `B`-valued inner product is an `A`–`B` imprimitivity bimodule.

The norms `‖a‖` and `‖b‖` are those of `α a` and `β b`. Density of the ranges of `α` and `β` is a
consequence of the density of the inner products, and injectivity of `α` and `β` is not needed.

Neither bound can be dropped. Let `A₀ = B₀ = E₀` be the polynomials, with `_A⟨x, y⟩ = x y⋆` and
`⟨x, y⟩_B = x⋆ y`, and let `α` and `β` be the restrictions to intervals `I` and `J`, into
`A = C(I)` and `B = C(J)`, so that the completion is `C(J)`. For `I = [0, 1]` and `J = [0, 2]` only
the first bound fails, and multiplication by a polynomial `a` on `C(J)` is not bounded by `‖α a‖`.
For `I = [0, 2]` and `J = [0, 1]` only the second fails, and the action of `C(I)` on `C(J)` is not
faithful.

## Main declarations

* `TauCeti.PreImprimitivityBimodule α β E₀`: the structure.
* `TauCeti.PreImprimitivityBimodule.Completion`: the separated completion for the `B`-valued inner
  product, a right Hilbert `B`-module, with the dense map
  `TauCeti.PreImprimitivityBimodule.toCompletion`.
* `TauCeti.PreImprimitivityBimodule.lift` and `TauCeti.PreImprimitivityBimodule.liftOfInner`: the
  universal property of the completion, for bounded maps and for maps preserving the `B`-valued
  inner product, with `map_smul_iff` for the action of `B` and
  `map_action_imprimitivityBimodule_iff` for the action of `A`.
* `TauCeti.PreImprimitivityBimodule.imprimitivityBimodule`: the completion as an `A`–`B`
  imprimitivity bimodule, with `action_imprimitivityBimodule_toCompletion` and
  `leftInner_imprimitivityBimodule_toCompletion`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite CStarModule

namespace TauCeti

/-- An `A₀`–`B₀` **pre-imprimitivity bimodule** along `⋆`-homomorphisms `α : A₀ → A` and
`β : B₀ → B` into C⋆-algebras. The right action is an action of `B₀ᵐᵒᵖ`, `x b = op b • x`. -/
@[ext]
structure PreImprimitivityBimodule {A₀ B₀ A B : Type*} [NonUnitalRing A₀] [StarRing A₀]
    [Module ℂ A₀] [NonUnitalRing B₀] [StarRing B₀] [Module ℂ B₀]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    (α : A₀ →⋆ₙₐ[ℂ] A) (β : B₀ →⋆ₙₐ[ℂ] B) (E₀ : Type*) [AddCommGroup E₀] [Module ℂ E₀] where
  /-- The left action of `A₀`. -/
  leftAction : A₀ →ₙₐ[ℂ] Module.End ℂ E₀
  /-- The right action of `B₀`. -/
  rightAction : B₀ᵐᵒᵖ →ₙₐ[ℂ] Module.End ℂ E₀
  /-- The two actions commute: `(a x) b = a (x b)`. -/
  rightAction_leftAction (a : A₀) (b : B₀) (x : E₀) :
    rightAction (op b) (leftAction a x) = leftAction a (rightAction (op b) x)
  /-- The left pre-inner product `_A⟨x, y⟩`, linear in `x`. -/
  leftInner : E₀ →ₗ[ℂ] E₀ →ₗ⋆[ℂ] A₀
  /-- The right pre-inner product `⟨x, y⟩_B`, linear in `y`. -/
  rightInner : E₀ →ₗ⋆[ℂ] E₀ →ₗ[ℂ] B₀
  leftInner_leftAction (a : A₀) (x y : E₀) :
    leftInner (leftAction a x) y = a * leftInner x y
  star_leftInner (x y : E₀) : star (leftInner x y) = leftInner y x
  leftInner_self_nonneg (x : E₀) : 0 ≤ α (leftInner x x)
  rightInner_rightAction (b : B₀) (x y : E₀) :
    rightInner x (rightAction (op b) y) = rightInner x y * b
  star_rightInner (x y : E₀) : star (rightInner x y) = rightInner y x
  rightInner_self_nonneg (x : E₀) : 0 ≤ β (rightInner x x)
  dense_span_leftInner :
    Dense (Submodule.span ℂ (Set.range fun p : E₀ × E₀ ↦ α (leftInner p.1 p.2)) : Set A)
  dense_span_rightInner :
    Dense (Submodule.span ℂ (Set.range fun p : E₀ × E₀ ↦ β (rightInner p.1 p.2)) : Set B)
  /-- `A₀` acts by adjointable operators: `⟨a x, y⟩_B = ⟨x, a⋆ y⟩_B`. -/
  rightInner_leftAction (a : A₀) (x y : E₀) :
    rightInner (leftAction a x) y = rightInner x (leftAction (star a) y)
  /-- `B₀` acts by adjointable operators: `_A⟨x b, y⟩ = _A⟨x, y b⋆⟩`. -/
  leftInner_rightAction (b : B₀) (x y : E₀) :
    leftInner (rightAction (op b) x) y = leftInner x (rightAction (op (star b)) y)
  /-- The compatibility identity `_A⟨x, y⟩ z = x ⟨y, z⟩_B`. -/
  leftAction_leftInner (x y z : E₀) :
    leftAction (leftInner x y) z = rightAction (op (rightInner y z)) x

namespace PreImprimitivityBimodule

attribute [simp] leftInner_leftAction star_leftInner rightInner_rightAction star_rightInner

variable {A₀ B₀ A B E₀ : Type*} [NonUnitalRing A₀] [StarRing A₀] [Module ℂ A₀]
  [NonUnitalRing B₀] [StarRing B₀] [Module ℂ B₀]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [NonUnitalCStarAlgebra B] [PartialOrder B]
  {α : A₀ →⋆ₙₐ[ℂ] A} {β : B₀ →⋆ₙₐ[ℂ] B} [AddCommGroup E₀] [Module ℂ E₀]
  (P : PreImprimitivityBimodule α β E₀)

/-! ### The two pre-inner products -/

/-- `_A⟨x, a y⟩ = _A⟨x, y⟩ a⋆`. -/
@[simp]
theorem leftInner_leftAction_right (a : A₀) (x y : E₀) :
    P.leftInner x (P.leftAction a y) = P.leftInner x y * star a := by
  rw [← P.star_leftInner, P.leftInner_leftAction, star_mul, P.star_leftInner]

/-- `⟨x b, y⟩_B = b⋆ ⟨x, y⟩_B`. -/
@[simp]
theorem rightInner_rightAction_left (b : B₀) (x y : E₀) :
    P.rightInner (P.rightAction (op b) x) y = star b * P.rightInner x y := by
  rw [← P.star_rightInner, P.rightInner_rightAction, star_mul, P.star_rightInner]

include P in
theorem denseRange_left : DenseRange α :=
  .of_dense_span P.dense_span_leftInner

include P in
theorem denseRange_right : DenseRange β :=
  .of_dense_span P.dense_span_rightInner

/-- The scalar action underlying the left action. It is not an instance. -/
private abbrev leftSMul : SMul A₀ E₀ := ⟨fun a x ↦ P.leftAction a x⟩

/-- The scalar action underlying the right action. It is not an instance. -/
private abbrev rightSMul : SMul B₀ᵐᵒᵖ E₀ := ⟨fun b x ↦ P.rightAction b x⟩

/-- The `A`-valued pre-inner product, with `inner x y = _A⟨y, x⟩`. -/
private def leftCore : letI := P.leftSMul; PosSemidefCStarModule.CoreAlong α E₀ :=
  letI := P.leftSMul
  { inner := fun x y ↦ α (P.leftInner y x)
    inner_add_right := by simp
    inner_self_nonneg := P.leftInner_self_nonneg _
    inner_smul_right := fun {a x y} ↦ by
      -- the scalar action `leftSMul` is `P.leftAction` by definition
      have h : a • y = P.leftAction a y := rfl
      rw [h, P.leftInner_leftAction, map_mul]
    inner_smul_right_complex := by simp
    star_inner := fun x y ↦ by rw [← map_star, P.star_leftInner] }

/-- The `B`-valued pre-inner product as a `Bᵐᵒᵖ`-valued one. -/
private def rightCore : letI := P.rightSMul; PosSemidefCStarModule.CoreAlong β.op E₀ :=
  letI := P.rightSMul
  { inner := fun x y ↦ op (β (P.rightInner x y))
    inner_add_right := by simp
    inner_self_nonneg := op_nonneg.2 (P.rightInner_self_nonneg _)
    inner_smul_right := fun {b x y} ↦ by
      obtain ⟨b, rfl⟩ := op_surjective b
      -- the scalar action `rightSMul` is `P.rightAction` by definition
      have h : op b • y = P.rightAction (op b) y := rfl
      rw [h, P.rightInner_rightAction, map_mul, op_mul, NonUnitalStarAlgHom.op_apply_apply,
        unop_op]
    inner_smul_right_complex := by simp
    star_inner := fun x y ↦ by rw [← op_star, ← map_star, P.star_rightInner] }

variable [StarOrderedRing B]

/-! ### The completion -/

include P in
omit [StarOrderedRing B] in
private theorem denseRange_op : DenseRange β.op :=
  (NonUnitalStarAlgHom.denseRange_op β).2 P.denseRange_right

/-- The seminorm `‖x‖ = ‖⟨x, x⟩_B‖ ^ (1 / 2)`. -/
private noncomputable abbrev seminormed : SeminormedAddCommGroup E₀ :=
  letI := P.rightSMul
  P.rightCore.toSeminormedAddCommGroup P.denseRange_op

private noncomputable abbrev normedSpace : letI := P.seminormed; NormedSpace ℂ E₀ :=
  letI := P.rightSMul
  P.rightCore.toNormedSpace P.denseRange_op

/-- The separated completion of a pre-imprimitivity bimodule for the `B`-valued inner product. -/
def Completion : Type _ :=
  letI := P.seminormed
  UniformSpace.Completion E₀

@[no_expose] noncomputable instance instNormedAddCommGroupCompletion :
    NormedAddCommGroup P.Completion :=
  letI := P.seminormed
  (inferInstance : NormedAddCommGroup (UniformSpace.Completion E₀))

@[no_expose] noncomputable instance instNormedSpaceCompletion : NormedSpace ℂ P.Completion :=
  letI := P.seminormed
  letI := P.normedSpace
  (inferInstance : NormedSpace ℂ (UniformSpace.Completion E₀))

instance instCompleteSpaceCompletion : CompleteSpace P.Completion :=
  letI := P.seminormed
  (inferInstance : CompleteSpace (UniformSpace.Completion E₀))

private theorem isPosSemidef :
    letI := P.rightSMul
    letI := P.seminormed
    letI := P.rightCore.toInner
    IsPosSemidefCStarModuleAlong β.op E₀ :=
  letI := P.rightSMul
  P.rightCore.toIsPosSemidefCStarModuleAlong

/-- The right action of `B` on the completion. -/
@[no_expose] noncomputable instance instSMulCompletion : SMul Bᵐᵒᵖ P.Completion :=
  letI := P.rightSMul
  letI := P.seminormed
  letI := P.normedSpace
  letI := P.rightCore.toInner
  haveI := P.isPosSemidef
  IsPosSemidefCStarModuleAlong.extSMul E₀ P.denseRange_op

/-- The completion is a right Hilbert `B`-module. -/
@[no_expose] noncomputable instance instCStarModuleCompletion : CStarModule Bᵐᵒᵖ P.Completion :=
  letI := P.rightSMul
  letI := P.seminormed
  letI := P.normedSpace
  letI := P.rightCore.toInner
  haveI := P.isPosSemidef
  IsPosSemidefCStarModuleAlong.cstarModuleOfDense E₀ P.denseRange_op

/-- The canonical map from a pre-imprimitivity bimodule to its completion. -/
noncomputable def toCompletion : E₀ →ₗ[ℂ] P.Completion :=
  letI := P.seminormed
  letI := P.normedSpace
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E₀)).toLinearMap

/-- `P.toCompletion` is the coercion to `UniformSpace.Completion E₀`, which is `P.Completion` by
definition. -/
private theorem toCompletion_eq_coe (x : E₀) :
    letI := P.seminormed
    P.toCompletion x = (x : UniformSpace.Completion E₀) :=
  rfl

omit [StarOrderedRing B] in
/-- The inner product of `rightCore`, by definition. -/
private theorem inner_rightCore (x y : E₀) :
    letI := P.rightSMul
    letI := P.rightCore.toInner
    inner Bᵐᵒᵖ x y = op (β (P.rightInner x y)) :=
  rfl

omit [StarOrderedRing B] in
/-- The scalar action `rightSMul`, by definition. -/
private theorem rightSMul_smul (b : B₀ᵐᵒᵖ) (x : E₀) :
    letI := P.rightSMul
    b • x = P.rightAction b x :=
  rfl

/-- The inner product of `P.Completion` is the extended one of `UniformSpace.Completion E₀`, by
definition. -/
private theorem inner_completion_coe (x y : E₀) :
    letI := P.rightSMul
    letI := P.seminormed
    letI := P.normedSpace
    letI := P.rightCore.toInner
    haveI := P.isPosSemidef
    inner Bᵐᵒᵖ (P.toCompletion x) (P.toCompletion y) =
      inner Bᵐᵒᵖ (x : UniformSpace.Completion E₀) (y : UniformSpace.Completion E₀) :=
  rfl

/-- The right action of `B` on `P.Completion` is `extAction` along `β.op`, by definition. -/
private theorem smul_toCompletion (b : Bᵐᵒᵖ) (x : E₀) :
    letI := P.rightSMul
    letI := P.seminormed
    letI := P.normedSpace
    letI := P.rightCore.toInner
    haveI := P.isPosSemidef
    b • P.toCompletion x = IsPosSemidefCStarModuleAlong.extAction E₀ P.denseRange_op b
      (x : UniformSpace.Completion E₀) :=
  rfl

theorem denseRange_toCompletion : DenseRange P.toCompletion := by
  let := P.seminormed
  rw [funext P.toCompletion_eq_coe]
  exact UniformSpace.Completion.denseRange_coe

@[simp]
theorem inner_toCompletion (x y : E₀) :
    inner Bᵐᵒᵖ (P.toCompletion x) (P.toCompletion y) = op (β (P.rightInner x y)) :=
  letI := P.rightSMul
  letI := P.seminormed
  letI := P.normedSpace
  letI := P.rightCore.toInner
  haveI := P.isPosSemidef
  (P.inner_completion_coe x y).trans <|
    (IsPosSemidefCStarModuleAlong.inner_coe P.denseRange_op x y).trans (P.inner_rightCore x y)

@[simp]
theorem toCompletion_rightAction (b : B₀) (x : E₀) :
    P.toCompletion (P.rightAction (op b) x) = op (β b) • P.toCompletion x := by
  let := P.rightSMul
  let := P.seminormed
  let := P.normedSpace
  let := P.rightCore.toInner
  have := P.isPosSemidef
  have hb : β.op (op b) = op (β b) := NonUnitalStarAlgHom.op_apply_apply β (op b)
  rw [smul_toCompletion, ← hb, IsPosSemidefCStarModuleAlong.extAction_iota_coe, rightSMul_smul,
    toCompletion_eq_coe]

theorem norm_toCompletion_sq (x : E₀) :
    ‖P.toCompletion x‖ ^ 2 = ‖β (P.rightInner x x)‖ := by
  rw [CStarModule.norm_sq_eq Bᵐᵒᵖ, inner_toCompletion, norm_op]

/-- The completion is a full Hilbert `B`-module. -/
theorem isFull_completion : CStarModule.IsFull Bᵐᵒᵖ P.Completion := by
  rw [isFull_mulOpposite_iff_dense]
  refine P.dense_span_rightInner.mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨(P.toCompletion x, P.toCompletion y), by simp⟩

/-! ### The universal property of the completion -/

section Lift

/-- Continuous linear maps out of the completion are determined by their values on `E₀`. -/
@[ext]
theorem continuousLinearMap_ext {F : Type*} [AddCommMonoid F] [Module ℂ F] [TopologicalSpace F]
    [T2Space F] {g g' : P.Completion →L[ℂ] F}
    (h : ∀ x, g (P.toCompletion x) = g' (P.toCompletion x)) : g = g' :=
  DFunLike.coe_injective <|
    P.denseRange_toCompletion.equalizer g.continuous g'.continuous (funext h)

/-- A continuous linear map out of the completion is `B`-linear if and only if its restriction to
`E₀` is `B₀`-linear along `β`. -/
theorem map_smul_iff {F : Type*} [AddCommMonoid F] [Module ℂ F] [TopologicalSpace F] [T2Space F]
    [SMul Bᵐᵒᵖ F] [ContinuousSMul Bᵐᵒᵖ F] (g : P.Completion →L[ℂ] F) :
    (∀ (b : Bᵐᵒᵖ) (u : P.Completion), g (b • u) = b • g u) ↔
      ∀ (b : B₀) (x : E₀), g (P.toCompletion (P.rightAction (op b) x)) =
        op (β b) • g (P.toCompletion x) := by
  refine ⟨fun h b x ↦ by rw [toCompletion_rightAction, h], fun h b u ↦ ?_⟩
  refine P.denseRange_op.induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_
  refine P.denseRange_toCompletion.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  obtain ⟨b, rfl⟩ := op_surjective b
  rw [NonUnitalStarAlgHom.op_apply_apply, unop_op, ← toCompletion_rightAction, h]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The universal property of the completion for bounded maps**: the extension to the completion
of a linear map on `E₀` that is bounded for the seminorm of the `B`-valued inner product. -/
noncomputable def lift (f : E₀ →ₗ[ℂ] F) (_hf : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖P.toCompletion x‖) :
    P.Completion →L[ℂ] F :=
  f.extendOfNorm P.toCompletion

section Bounded

variable (f : E₀ →ₗ[ℂ] F) (hf : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖P.toCompletion x‖)

@[simp]
theorem lift_toCompletion (x : E₀) : P.lift f hf (P.toCompletion x) = f x :=
  LinearMap.extendOfNorm_eq P.denseRange_toCompletion hf x

/-- `P.lift f hf` is the only continuous linear extension of `f`. -/
theorem eq_lift_iff {g : P.Completion →L[ℂ] F} :
    g = P.lift f hf ↔ ∀ x, g (P.toCompletion x) = f x :=
  ⟨fun h x ↦ by rw [h, lift_toCompletion],
    fun h ↦ P.continuousLinearMap_ext fun x ↦ by rw [h, lift_toCompletion]⟩

theorem norm_lift_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * ‖P.toCompletion x‖) :
    ‖P.lift f ⟨C, h⟩‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le P.denseRange_toCompletion hC h

/-- The extension of a bounded `B₀`-linear map is `B`-linear. -/
theorem lift_smul [SMul Bᵐᵒᵖ F] [ContinuousSMul Bᵐᵒᵖ F]
    (hfb : ∀ (b : B₀) (x : E₀), f (P.rightAction (op b) x) = op (β b) • f x)
    (b : Bᵐᵒᵖ) (u : P.Completion) : P.lift f hf (b • u) = b • P.lift f hf u :=
  (P.map_smul_iff _).2 (fun b x ↦ by rw [lift_toCompletion, lift_toCompletion, hfb]) b u

end Bounded

section Inner

variable [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] (f : E₀ →ₗ[ℂ] F)
  (hf : ∀ x y, inner Bᵐᵒᵖ (f x) (f y) = op (β (P.rightInner x y)))

/-- **The universal property of the completion for maps preserving the inner product**: a linear map
from `E₀` into a right Hilbert `B`-module that preserves the `B`-valued inner products extends to a
linear isometry of the completion. -/
noncomputable def liftOfInner : P.Completion →ₗᵢ[ℂ] F :=
  letI := P.rightSMul
  letI := P.seminormed
  letI := P.normedSpace
  letI := P.rightCore.toInner
  haveI := P.isPosSemidef
  IsPosSemidefCStarModuleAlong.liftOfInner β.op f
    fun x y ↦ (hf x y).trans (P.inner_rightCore x y).symm

/-- `P.liftOfInner` is `IsPosSemidefCStarModuleAlong.liftOfInner` on `UniformSpace.Completion E₀`,
which is `P.Completion` by definition. -/
private theorem liftOfInner_toCompletion_eq_coe (x : E₀) :
    letI := P.rightSMul
    letI := P.seminormed
    letI := P.normedSpace
    letI := P.rightCore.toInner
    haveI := P.isPosSemidef
    P.liftOfInner f hf (P.toCompletion x) =
      IsPosSemidefCStarModuleAlong.liftOfInner β.op f
        (fun x y ↦ (hf x y).trans (P.inner_rightCore x y).symm) (x : UniformSpace.Completion E₀) :=
  rfl

@[simp]
theorem liftOfInner_toCompletion (x : E₀) : P.liftOfInner f hf (P.toCompletion x) = f x := by
  let := P.rightSMul
  let := P.seminormed
  let := P.normedSpace
  let := P.rightCore.toInner
  have := P.isPosSemidef
  rw [liftOfInner_toCompletion_eq_coe, IsPosSemidefCStarModuleAlong.liftOfInner_coe]

/-- `P.liftOfInner f hf` is the only isometric linear extension of `f`. -/
theorem eq_liftOfInner_iff {g : P.Completion →ₗᵢ[ℂ] F} :
    g = P.liftOfInner f hf ↔ ∀ x, g (P.toCompletion x) = f x :=
  ⟨fun h x ↦ by rw [h, liftOfInner_toCompletion],
    fun h ↦ LinearIsometry.toContinuousLinearMap_injective <|
      P.continuousLinearMap_ext fun x ↦ (h x).trans (P.liftOfInner_toCompletion f hf x).symm⟩

@[simp]
theorem inner_liftOfInner (u v : P.Completion) :
    inner Bᵐᵒᵖ (P.liftOfInner f hf u) (P.liftOfInner f hf v) = inner Bᵐᵒᵖ u v := by
  refine P.denseRange_toCompletion.induction_on₂ (isClosed_eq
    (CStarModule.continuous_inner.comp
      (((P.liftOfInner f hf).continuous.comp continuous_fst).prodMk
        ((P.liftOfInner f hf).continuous.comp continuous_snd)))
    CStarModule.continuous_inner) (fun x y ↦ ?_) u v
  rw [liftOfInner_toCompletion, liftOfInner_toCompletion, hf, inner_toCompletion]

/-- The extension of a map preserving the inner products is `B`-linear. -/
@[simp]
theorem liftOfInner_smul (b : Bᵐᵒᵖ) (u : P.Completion) :
    P.liftOfInner f hf (b • u) = b • P.liftOfInner f hf u :=
  PosSemidefCStarModule.map_smul_of_inner_eq (P.inner_liftOfInner f hf) b u

end Inner

end Lift

/-! ### The left action on the completion -/

section LeftAction

variable (hA : ∀ (a : A₀) (x : E₀), β (P.rightInner (P.leftAction a x) (P.leftAction a x)) ≤
  ‖α a‖ ^ 2 • β (P.rightInner x x))

include hA in
private theorem norm_toCompletion_leftAction_le (a : A₀) (x : E₀) :
    ‖P.toCompletion (P.leftAction a x)‖ ≤ ‖α a‖ * ‖P.toCompletion x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_toCompletion_sq, norm_toCompletion_sq]
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hA a x) (P.rightInner_self_nonneg _)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-- The operator by which `a : A₀` acts on the completion. -/
private noncomputable def leftOp (a : A₀) : P.Completion →L[ℂ] P.Completion :=
  (P.toCompletion ∘ₗ P.leftAction a).extendOfNorm P.toCompletion

include hA in
private theorem leftOp_toCompletion (a : A₀) (x : E₀) :
    P.leftOp a (P.toCompletion x) = P.toCompletion (P.leftAction a x) :=
  LinearMap.extendOfNorm_eq P.denseRange_toCompletion
    ⟨‖α a‖, P.norm_toCompletion_leftAction_le hA a⟩ x

include hA in
private theorem inner_leftOp (a : A₀) (u v : P.Completion) :
    inner Bᵐᵒᵖ (P.leftOp a u) v = inner Bᵐᵒᵖ u (P.leftOp (star a) v) := by
  refine P.denseRange_toCompletion.induction_on₂ (isClosed_eq
    (CStarModule.continuous_inner.comp
      (((P.leftOp a).continuous.comp continuous_fst).prodMk continuous_snd))
    (CStarModule.continuous_inner.comp
      (continuous_fst.prodMk ((P.leftOp (star a)).continuous.comp continuous_snd))))
    (fun x y ↦ ?_) u v
  rw [P.leftOp_toCompletion hA, P.leftOp_toCompletion hA, inner_toCompletion, inner_toCompletion,
    P.rightInner_leftAction]

/-- The action of `A₀` on the completion by adjointable operators. -/
private noncomputable def leftOpₗ : A₀ →ₗ[ℂ] AdjointableMap Bᵐᵒᵖ P.Completion P.Completion where
  toFun a := .ofAdjointPair (P.leftOp a) (P.leftOp (star a)) (P.inner_leftOp hA a)
  map_add' a b := AdjointableMap.ext fun u ↦ by
    refine P.denseRange_toCompletion.induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    simp [P.leftOp_toCompletion hA]
  map_smul' c a := AdjointableMap.ext fun u ↦ by
    refine P.denseRange_toCompletion.induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    simp [P.leftOp_toCompletion hA]

/-- The defining equation of `leftOpₗ`. -/
private theorem leftOpₗ_apply (a : A₀) :
    P.leftOpₗ hA a =
      .ofAdjointPair (P.leftOp a) (P.leftOp (star a)) (P.inner_leftOp hA a) :=
  rfl

private theorem leftOpₗ_toCompletion (a : A₀) (x : E₀) :
    P.leftOpₗ hA a (P.toCompletion x) = P.toCompletion (P.leftAction a x) := by
  rw [leftOpₗ_apply, AdjointableMap.ofAdjointPair_apply, P.leftOp_toCompletion hA]

private theorem norm_leftOpₗ_le (a : A₀) :
    ‖P.leftOpₗ hA a‖ ≤ 1 * ‖(LinearMap.ofClass α : A₀ →ₗ[ℂ] A) a‖ := by
  rw [one_mul]
  refine AdjointableMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  refine P.denseRange_toCompletion.induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [leftOpₗ_toCompletion]
  exact P.norm_toCompletion_leftAction_le hA a x

/-- The extension of the action to `A`, as a continuous linear map. -/
private noncomputable def leftExt : A →L[ℂ] AdjointableMap Bᵐᵒᵖ P.Completion P.Completion :=
  (P.leftOpₗ hA).extendOfNorm (LinearMap.ofClass α)

private theorem leftExt_apply (a : A₀) : P.leftExt hA (α a) = P.leftOpₗ hA a :=
  LinearMap.extendOfNorm_eq (e := LinearMap.ofClass α) P.denseRange_left
    ⟨1, P.norm_leftOpₗ_le hA⟩ a

private theorem leftExt_toCompletion (a : A₀) (x : E₀) :
    P.leftExt hA (α a) (P.toCompletion x) = P.toCompletion (P.leftAction a x) := by
  rw [leftExt_apply, leftOpₗ_toCompletion]

private theorem leftExt_mul (a b : A) :
    P.leftExt hA (a * b) = P.leftExt hA a * P.leftExt hA b := by
  refine P.denseRange_left.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b ↦ AdjointableMap.ext fun u ↦ ?_) a b
  refine P.denseRange_toCompletion.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [mul_apply_eq_comp, ← map_mul, leftExt_toCompletion, leftExt_toCompletion,
    leftExt_toCompletion, map_mul, mul_apply_eq_comp]

private theorem leftExt_star (a : A) : P.leftExt hA (star a) = star (P.leftExt hA a) := by
  refine P.denseRange_left.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ ?_
  refine AdjointableMap.ext fun u ↦ ?_
  rw [← map_star, leftExt_apply, leftExt_apply, AdjointableMap.star_eq_adjoint, leftOpₗ_apply,
    leftOpₗ_apply, AdjointableMap.ofAdjointPair_apply,
    AdjointableMap.adjoint_ofAdjointPair_apply]

/-- The action of `A` on the completion. -/
private noncomputable def extAction :
    A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ P.Completion P.Completion where
  toFun := P.leftExt hA
  map_smul' c a := map_smul (P.leftExt hA) c a
  map_zero' := map_zero (P.leftExt hA)
  map_add' := map_add (P.leftExt hA)
  map_mul' := P.leftExt_mul hA
  map_star' := P.leftExt_star hA

private theorem continuous_extAction : Continuous (P.extAction hA) := (P.leftExt hA).continuous

private theorem extAction_toCompletion (a : A₀) (x : E₀) :
    P.extAction hA (α a) (P.toCompletion x) = P.toCompletion (P.leftAction a x) :=
  P.leftExt_toCompletion hA a x

private theorem extAction_leftInner (x y : E₀) :
    P.extAction hA (α (P.leftInner x y)) =
      AdjointableMap.rankOne Bᵐᵒᵖ (P.toCompletion x) (P.toCompletion y) := by
  refine AdjointableMap.ext fun u ↦ ?_
  refine P.denseRange_toCompletion.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
  rw [extAction_toCompletion, P.leftAction_leftInner, toCompletion_rightAction,
    AdjointableMap.rankOne_apply, inner_toCompletion]

private theorem extAction_mem_compactOperator (a : A) :
    P.extAction hA a ∈ AdjointableMap.compactOperator Bᵐᵒᵖ P.Completion P.Completion := by
  refine (P.continuous_extAction hA).apply_mem_of_dense_span P.dense_span_leftInner
    AdjointableMap.isClosed_compactOperator ?_ a
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact P.extAction_leftInner hA x y ▸ AdjointableMap.rankOne_mem_compactOperator _ _

private theorem rankOne_mem_range (u v : P.Completion) :
    AdjointableMap.rankOne Bᵐᵒᵖ u v ∈ Set.range (P.extAction hA) := by
  refine P.denseRange_toCompletion.induction_on₂
    ((P.extAction hA).isClosed_setRange.preimage AdjointableMap.continuous_rankOne)
    (fun x y ↦ ?_) u v
  exact ⟨_, P.extAction_leftInner hA x y⟩

/-! ### The left inner product on the completion -/

section LeftInner

variable [StarOrderedRing A] (hB : ∀ (b : B₀) (x : E₀),
  α (P.leftInner (P.rightAction (op b) x) (P.rightAction (op b) x)) ≤
    ‖β b‖ ^ 2 • α (P.leftInner x x))

omit [StarOrderedRing B] in
/-- The Cauchy–Schwarz inequality for the `A`-valued pre-inner product. -/
private theorem norm_leftInner_sq_le (x y : E₀) :
    ‖α (P.leftInner x y)‖ ^ 2 ≤ ‖α (P.leftInner x x)‖ * ‖α (P.leftInner y y)‖ := by
  let := P.leftSMul
  let := P.leftCore.toNorm
  let := P.leftCore.toInner
  have := P.leftCore.toIsPosSemidefCStarModuleAlong
  -- the inner product of `leftCore`, by definition
  have hinner (x y : E₀) : inner A x y = α (P.leftInner y x) := rfl
  have h : ‖α (P.leftInner x y)‖ ≤ ‖y‖ * ‖x‖ := by
    rw [← hinner]
    exact IsPosSemidefCStarModuleAlong.norm_inner_le (ι := α) P.denseRange_left y x
  have hn (x : E₀) : ‖x‖ ^ 2 = ‖α (P.leftInner x x)‖ := by
    rw [← hinner]
    exact IsPosSemidefCStarModuleAlong.norm_sq_eq α x
  rw [← hn x, ← hn y, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

include hB in
omit [StarOrderedRing B] in
/-- The seminorm of the left pre-inner product is at most the one of the right pre-inner
product. -/
private theorem norm_leftInner_self_le (x : E₀) :
    ‖α (P.leftInner x x)‖ ≤ ‖β (P.rightInner x x)‖ := by
  set p := α (P.leftInner x x)
  set b := P.rightInner x x
  obtain h | h := (norm_nonneg p).eq_or_lt'
  · exact h.trans_le (norm_nonneg _)
  -- `p² = _A⟨x ⟨x, x⟩_B, x⟩`
  have hsq : p * p = α (P.leftInner (P.rightAction (op b) x) x) := by
    rw [← P.leftAction_leftInner, P.leftInner_leftAction, map_mul]
  have hs : IsSelfAdjoint p := .of_nonneg (P.leftInner_self_nonneg x)
  have h₁ : (‖p‖ ^ 2) ^ 2 ≤ (‖β b‖ * ‖p‖) ^ 2 :=
    calc (‖p‖ ^ 2) ^ 2 = ‖p * p‖ ^ 2 := by rw [hs.norm_mul_self]
      _ ≤ ‖α (P.leftInner (P.rightAction (op b) x) (P.rightAction (op b) x))‖ * ‖p‖ := by
          rw [hsq]
          exact P.norm_leftInner_sq_le _ _
      _ ≤ ‖β b‖ ^ 2 * ‖p‖ * ‖p‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hB b x)
            (P.leftInner_self_nonneg _)).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = (‖β b‖ * ‖p‖) ^ 2 := by ring
  have h₂ : ‖p‖ * ‖p‖ ≤ ‖β b‖ * ‖p‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (‖p‖ * ‖p‖) ^ 2 = (‖p‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := h₁
  exact le_of_mul_le_mul_right h₂ h

include hB in
private theorem norm_leftInner_le (x y : E₀) :
    ‖α (P.leftInner x y)‖ ≤ ‖P.toCompletion x‖ * ‖P.toCompletion y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_toCompletion_sq, norm_toCompletion_sq]
  exact (P.norm_leftInner_sq_le x y).trans
    (mul_le_mul (P.norm_leftInner_self_le hB x) (P.norm_leftInner_self_le hB y) (norm_nonneg _)
      (norm_nonneg _))

include hB in
private theorem norm_mul_leftInner_le (a : A) (x y : E₀) :
    ‖a * α (P.leftInner x y)‖ ≤
      ‖P.extAction hA a (P.toCompletion x)‖ * ‖P.toCompletion y‖ := by
  have hc : Continuous fun a : A ↦ P.extAction hA a (P.toCompletion x) :=
    by have := P.continuous_extAction hA; fun_prop
  refine P.denseRange_left.induction_on a
    (isClosed_le (by fun_prop) (hc.norm.mul continuous_const)) fun a ↦ ?_
  rw [← map_mul, ← P.leftInner_leftAction, extAction_toCompletion]
  exact P.norm_leftInner_le hB _ _

include hB in
private theorem extAction_injective : Function.Injective (P.extAction hA) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine eq_zero_of_mul_eq_zero_of_dense_span P.dense_span_leftInner ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have := P.norm_mul_leftInner_le hA hB a x y
  rw [ha, zero_apply, norm_zero, zero_mul] at this
  exact norm_le_zero_iff.1 this

/-- **The completion of a pre-imprimitivity bimodule.** If `⟨a x, a x⟩_B ≤ ‖a‖² ⟨x, x⟩_B` and
`_A⟨x b, x b⟩ ≤ ‖b‖² _A⟨x, x⟩`, then the separated completion of an `A₀`–`B₀` pre-imprimitivity
bimodule for its `B`-valued inner product is an `A`–`B` imprimitivity bimodule. -/
noncomputable def imprimitivityBimodule : ImprimitivityBimodule A B P.Completion :=
  .ofAction (P.extAction hA) (P.extAction_injective hA hB) P.isFull_completion
    (P.extAction_mem_compactOperator hA) (P.rankOne_mem_range hA)

/-- The left action on the completion extends the one of `A₀`. -/
@[simp]
theorem action_imprimitivityBimodule_toCompletion (a : A₀) (x : E₀) :
    (P.imprimitivityBimodule hA hB).action (α a) (P.toCompletion x) =
      P.toCompletion (P.leftAction a x) := by
  rw [imprimitivityBimodule, ImprimitivityBimodule.action_ofAction, extAction_toCompletion]

/-- The left inner product on the completion extends the one of the pre-imprimitivity bimodule. -/
@[simp]
theorem leftInner_imprimitivityBimodule_toCompletion (x y : E₀) :
    (P.imprimitivityBimodule hA hB).leftInner (P.toCompletion x) (P.toCompletion y) =
      α (P.leftInner x y) :=
  (P.imprimitivityBimodule hA hB).action_injective <| by
    rw [ImprimitivityBimodule.action_leftInner, imprimitivityBimodule,
      ImprimitivityBimodule.action_ofAction, extAction_leftInner]

open scoped _root_.CStarAlgebra in
/-- A continuous linear map out of the completion intertwines the left actions of `A` if and only if
its restriction to `E₀` intertwines the left actions of `A₀` along `α`. -/
theorem map_action_imprimitivityBimodule_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
    (φ : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ F F) (g : P.Completion →L[ℂ] F) :
    (∀ (a : A) (u : P.Completion),
        g ((P.imprimitivityBimodule hA hB).action a u) = φ a (g u)) ↔
      ∀ (a : A₀) (x : E₀), g (P.toCompletion (P.leftAction a x)) =
        φ (α a) (g (P.toCompletion x)) := by
  refine ⟨fun h a x ↦ by rw [← h, action_imprimitivityBimodule_toCompletion], fun h a u ↦ ?_⟩
  have h₁ := (P.imprimitivityBimodule hA hB).isometry_action.continuous
  have h₂ : Continuous φ := map_continuous φ
  refine P.denseRange_left.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ ?_
  refine P.denseRange_toCompletion.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [action_imprimitivityBimodule_toCompletion, h]

end LeftInner

end LeftAction

end PreImprimitivityBimodule

end TauCeti
