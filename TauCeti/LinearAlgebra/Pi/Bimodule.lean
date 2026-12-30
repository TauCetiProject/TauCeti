/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.Pi.Decomposition
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# Vertex components of a bimodule over a product of semirings

Let `S = ∏ i, D i`, with coordinate idempotents `e i`. The component at target `i` and
source `j` is the part of an `S`-bimodule fixed by `e i` on the left and `e j` on the right.
The projection `x ↦ e i • (op (e j) • x)` is linear for any commuting ground action.
This generalizes the constant family construction from the duality of vertex components,
originally adapted from stage 08 of the unpublished DGAInfinity-11.1-remaining-milestones
formalisation by The Tau Ceti contributors.

The two endpoint actions use the actual factors, which can differ and need not be
commutative. For finitely many vertices the components form a direct sum, indexed in
source–target order. We use `LinearEquiv.ofPiDecomposition` to assemble the projections.
-/

public noncomputable section

open MulOpposite DirectSum

namespace TauCeti.PiBimodule

variable {I : Type*} (D : I → Type*) [∀ i, Semiring (D i)]

local notation "ε" => (fun i : I ↦ Pi.single (M := D) i 1)

/-- Classical equality for the vertex coordinates. -/
local instance vertexComponentsDecidableEq : DecidableEq I := Classical.decEq I

section Components

variable (k : Type*) [Semiring k] (M : Type*) [AddCommMonoid M] [Module k M]
  [Module (∀ i, D i) M] [Module (∀ i, D i)ᵐᵒᵖ M]
  [SMulCommClass (∀ i, D i) k M] [SMulCommClass (∀ i, D i)ᵐᵒᵖ k M]

/-- Vectors fixed by the left idempotent at the target and the right idempotent at the source. -/
def vertexComponent (i j : I) : Submodule k M where
  carrier := {x | ε i • x = x ∧ op (ε j) • x = x}
  zero_mem' := by simp
  add_mem' hx hy := ⟨by rw [smul_add, hx.1, hy.1], by rw [smul_add, hx.2, hy.2]⟩
  smul_mem' c x hx :=
    ⟨(smul_comm _ c x).trans (congrArg (c • ·) hx.1),
     (smul_comm _ c x).trans (congrArg (c • ·) hx.2)⟩

/-- A vector belongs to the component when both endpoint idempotents fix it. -/
theorem mem_vertexComponent_iff [decEq : DecidableEq I] (i j : I) (x : M) :
    x ∈ vertexComponent D k M i j ↔
      @Pi.single I D _ decEq i 1 • x = x ∧
        op (@Pi.single I D _ decEq j 1) • x = x := by
  simp only [Pi.single_decidableEq]
  rfl

variable [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M]

/-- Compress a vector to its two chosen endpoints. -/
def projectVertex (i j : I) : M →ₗ[k] vertexComponent D k M i j where
  toFun x := ⟨ε i • (op (ε j) • x), by
    constructor
    · rw [← mul_smul, (IsIdempotentElem.piSingle_one (α := D) i).eq]
    · rw [← smul_comm (ε i) (op (ε j)), ← mul_smul, ← op_mul,
        (IsIdempotentElem.piSingle_one (α := D) j).eq]⟩
  map_add' x y := Subtype.ext (by simp [smul_add])
  map_smul' c x := Subtype.ext (by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [smul_comm (op (ε j)) c, smul_comm (ε i) c])

/-- Compression acts by the right and left endpoint idempotents on the underlying vector. -/
@[simp] theorem coe_projectVertex [decEq : DecidableEq I] (i j : I) (x : M) :
    (projectVertex D k M i j x : M) =
      @Pi.single I D _ decEq i 1 • (op (@Pi.single I D _ decEq j 1) • x) := by
  simp only [Pi.single_decidableEq]
  rfl

/-- Compression fixes vectors already in the selected component. -/
@[simp] theorem projectVertex_coe (i j : I) (x : vertexComponent D k M i j) :
    projectVertex D k M i j x = x := by
  apply Subtype.ext
  rw [coe_projectVertex, x.property.2, x.property.1]

/-- Distinct vertex pairs have orthogonal projections. -/
theorem projectVertex_coe_of_ne {p q : I × I} (h : p ≠ q)
    (x : vertexComponent D k M q.2 q.1) :
    projectVertex D k M p.2 p.1 x = 0 := by
  apply Subtype.ext
  rw [coe_projectVertex, Submodule.coe_zero]
  by_cases hs : p.1 = q.1
  · have ht : p.2 ≠ q.2 := fun e ↦ h (Prod.ext hs e)
    rw [smul_comm (ε p.2) (op (ε p.1)), ← x.property.1, ← mul_smul,
      Pi.single_mul_single_of_ne ht, zero_smul, smul_zero]
  · rw [← x.property.2, ← mul_smul, ← op_mul, Pi.single_mul_single_of_ne (Ne.symm hs),
      op_zero, zero_smul, smul_zero]

/-- Vertex projections split the module into components indexed by (source, target). -/
theorem isPiDecomposition_projectVertex [Fintype I] :
    LinearMap.IsPiDecomposition
      (fun p : I × I ↦ (vertexComponent D k M p.2 p.1).subtype)
      (fun p ↦ projectVertex D k M p.2 p.1) where
  comp_self _ := LinearMap.ext fun x ↦ projectVertex_coe D k M _ _ x
  comp_of_ne _ _ h := LinearMap.ext fun x ↦ projectVertex_coe_of_ne D k M h x
  sum_comp := by
    have h : ∑ i, ε i = 1 := Finset.univ_sum_single (1 : ∀ i, D i)
    apply LinearMap.ext
    intro x
    simp only [Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, coe_projectVertex, ← Finset.sum_smul, ← Finset.op_sum,
      h, one_smul, op_one, LinearMap.id_apply]

end Components

section Actions

variable (M : Type*) [AddCommGroup M] [Module (∀ i, D i) M] [Module (∀ i, D i)ᵐᵒᵖ M]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M] (i j : I)

-- Use the underlying additive subgroup here. An auxiliary ground action on M
-- need not agree with either endpoint, even for a constant family of rings.
local notation "V" => (vertexComponent D ℤ M i j)

/-- Left scalars are supported at the target. -/
instance : SMul (D i) V where
  smul a x := ⟨Pi.single (M := D) i a • (x : M), by
    constructor
    · rw [← mul_smul, ← Pi.single_mul, one_mul]
    · rw [← smul_comm (Pi.single (M := D) i a) (op (ε j)), x.property.2]⟩

/-- Right scalars are supported at the source. -/
instance : SMul (D j)ᵐᵒᵖ V where
  smul b x := ⟨op (Pi.single (M := D) j b.unop) • (x : M), by
    constructor
    · rw [smul_comm, x.property.1]
    · rw [← mul_smul, ← op_mul, ← Pi.single_mul, mul_one]⟩

@[simp]
theorem coe_smul_vertexComponent [decEq : DecidableEq I] (a : D i) (x : V) :
    (↑(a • x) : M) = @Pi.single I D _ decEq i a • (x : M) := by
  rw [Pi.single_decidableEq]
  rfl

@[simp]
theorem coe_op_smul_vertexComponent [decEq : DecidableEq I] (b : (D j)ᵐᵒᵖ) (x : V) :
    (↑(b • x) : M) = op (@Pi.single I D _ decEq j b.unop) • (x : M) := by
  rw [Pi.single_decidableEq]
  rfl

/-- The target semiring acts unitally on its component. -/
instance : Module (D i) V :=
  Module.ofMinimalAxioms
    (fun a x y ↦ Subtype.ext (smul_add (Pi.single (M := D) i a) x.val y.val))
    (fun a b x ↦ Subtype.ext (by simp [Pi.single_add, add_smul]))
    (fun a b x ↦ Subtype.ext (by simp [Pi.single_mul, mul_smul]))
    (fun x ↦ Subtype.ext ((mem_vertexComponent_iff D ℤ M i j _).mp x.property).1)

/-- The opposite source semiring acts unitally on its component. -/
instance : Module (D j)ᵐᵒᵖ V :=
  Module.ofMinimalAxioms
    (fun a x y ↦ Subtype.ext (smul_add (op (Pi.single (M := D) j a.unop)) x.val y.val))
    (fun a b x ↦ Subtype.ext (by simp [Pi.single_add, add_smul]))
    (fun a b x ↦ Subtype.ext (by simp [Pi.single_mul, mul_smul]))
    (fun x ↦ Subtype.ext ((mem_vertexComponent_iff D ℤ M i j _).mp x.property).2)

instance : SMulCommClass (D i) (D j)ᵐᵒᵖ V where
  smul_comm a b x := Subtype.ext (smul_comm (Pi.single (M := D) i a)
    (op (Pi.single (M := D) j b.unop)) (x : M))

/-- The projection is semilinear for evaluation at the target. -/
@[simp]
theorem projectVertex_smul (s : ∀ i, D i) (x : M) :
    projectVertex D ℤ M i j (s • x) = s i • projectVertex D ℤ M i j x := by
  apply Subtype.ext
  simp only [coe_smul_vertexComponent, coe_projectVertex]
  rw [← smul_comm s (op (ε j))]
  simp only [← mul_smul, Pi.single_eq_same, ← Pi.single_mul_left, one_mul, mul_one]

/-- The projection is semilinear for opposite evaluation at the source. -/
@[simp]
theorem projectVertex_op_smul (s : (∀ i, D i)ᵐᵒᵖ) (x : M) :
    projectVertex D ℤ M i j (s • x) = op (s.unop j) • projectVertex D ℤ M i j x := by
  obtain ⟨s, rfl⟩ := op_surjective s
  apply Subtype.ext
  simp only [coe_op_smul_vertexComponent, coe_projectVertex, unop_op]
  rw [← smul_comm (ε i) (op (Pi.single (M := D) j (s j)))]
  simp only [← mul_smul, ← op_mul, Pi.single_eq_same, ← Pi.single_mul_right, mul_one, one_mul]

/-- Left finite generation descends through the projection at the target. -/
instance [Module.Finite (∀ i, D i) M] : Module.Finite (D i) V :=
  Module.Finite.of_surjective
    (σ := Pi.evalRingHom D i)
    { (projectVertex D ℤ M i j).toAddHom with map_smul' := projectVertex_smul D M i j }
    (fun x ↦ ⟨x, projectVertex_coe D ℤ M i j x⟩)

/-- Right finite generation descends through the projection at the source. -/
instance [Module.Finite (∀ i, D i)ᵐᵒᵖ M] : Module.Finite (D j)ᵐᵒᵖ V :=
  Module.Finite.of_surjective
    (σ := RingHom.op (Pi.evalRingHom D j))
    { (projectVertex D ℤ M i j).toAddHom with map_smul' := projectVertex_op_smul D M i j }
    (fun x ↦ ⟨x, projectVertex_coe D ℤ M i j x⟩)

/-- The product acts on the left through its target factor. -/
instance : Module (∀ i, D i) V := Module.compHom V (Pi.evalRingHom D i)

/-- The product acts on the right through its source factor. -/
instance : Module (∀ i, D i)ᵐᵒᵖ V := Module.compHom V (RingHom.op (Pi.evalRingHom D j))

@[simp]
theorem smul_vertexComponent (s : ∀ i, D i) (x : V) : s • x = s i • x := (rfl)

@[simp]
theorem op_smul_vertexComponent (s : (∀ i, D i)ᵐᵒᵖ) (x : V) :
    s • x = op (s.unop j) • x := (rfl)

instance : SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V where
  smul_comm a b x := smul_comm (a i) (op (b.unop j)) x

section

variable [Finite I]

/-- The bimodule is the direct sum of its vertex components. The equivalence is
left linear and respects the right action by `vertexDirectSumEquiv_op_smul`. -/
def vertexDirectSumEquiv :
    M ≃ₗ[∀ i, D i] ⨁ p : I × I, ↥(vertexComponent D ℤ M p.2 p.1) := by
  let := Fintype.ofFinite I
  let e := LinearEquiv.ofPiDecomposition (isPiDecomposition_projectVertex D ℤ M)
  exact (e.toAddEquiv.toLinearEquiv (R := ∀ i, D i)
    (fun s x ↦ funext fun p ↦ by simp [e, Pi.smul_apply])).trans
      (DirectSum.linearEquivFunOnFintype _ _ _).symm

/-- Each coordinate is the projection at the two endpoints. -/
@[simp]
theorem vertexDirectSumEquiv_apply (x : M) (p : I × I) :
    vertexDirectSumEquiv D M x p = projectVertex D ℤ M p.2 p.1 x := by
  let := Fintype.ofFinite I
  rw [← DirectSum.linearEquivFunOnFintype_apply (∀ i, D i)]
  simp [vertexDirectSumEquiv, -DirectSum.linearEquivFunOnFintype_apply]

/-- The right action is preserved by the component decomposition. -/
@[simp]
theorem vertexDirectSumEquiv_op_smul (s : (∀ i, D i)ᵐᵒᵖ) (x : M) :
    vertexDirectSumEquiv D M (s • x) = s • vertexDirectSumEquiv D M x := by
  exact DirectSum.ext fun p ↦ by simp [DirectSum.smul_apply]

end

/-- Reassemble a bimodule element by adding its components. -/
theorem vertexDirectSumEquiv_symm_apply [Fintype I]
    (x : ⨁ p : I × I, ↥(vertexComponent D ℤ M p.2 p.1)) :
    (vertexDirectSumEquiv D M).symm x = ∑ p, (x p : M) := by
  obtain ⟨y, rfl⟩ := (vertexDirectSumEquiv D M).surjective x
  simpa only [LinearEquiv.symm_apply_apply, vertexDirectSumEquiv_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] using
    (LinearMap.congr_fun (isPiDecomposition_projectVertex D ℤ M).sum_comp y).symm

end Actions

end TauCeti.PiBimodule
