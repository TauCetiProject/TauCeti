/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.Pi.Decomposition
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.FixedSubmodule
import TauCeti.Algebra.Group.Action.Basic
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
commutative. They require only an additive commutative monoid. For finitely many vertices the
components form a direct sum, indexed in source–target order. We use
`LinearEquiv.ofPiDecomposition` to assemble the projections.

For a constant family of semirings, open the scope `TauCeti.PiBimodule` to infer
commutation with ground scalars from a right scalar tower and commuting vertex actions.
-/

public noncomputable section

open MulOpposite DirectSum

attribute [local instance low] Classical.decEq

namespace TauCeti.PiBimodule

section Product

variable {I : Type*} (D : I → Type*) [∀ i, Semiring (D i)]

local notation "ε" => (fun i : I ↦ Pi.single (M := D) i 1)

section Components

variable (k : Type*) [Semiring k] (M : Type*) [AddCommMonoid M] [Module k M]
  [Module (∀ i, D i) M] [Module (∀ i, D i)ᵐᵒᵖ M]
  [SMulCommClass (∀ i, D i) k M] [SMulCommClass (∀ i, D i)ᵐᵒᵖ k M]

/-- Vectors fixed by the left idempotent at the target and the right idempotent at the source. -/
def vertexComponent (i j : I) : Submodule k M :=
  (DistribSMul.toLinearMap k M (ε i)).fixedSubmodule ⊓
    (DistribSMul.toLinearMap k M (op (ε j))).fixedSubmodule

/-- A vector belongs to the component when both endpoint idempotents fix it. -/
@[simp]
theorem mem_vertexComponent_iff [DecidableEq I] (i j : I) (x : M) :
    x ∈ vertexComponent D k M i j ↔ ε i • x = x ∧ op (ε j) • x = x := by
  simp only [vertexComponent, Submodule.mem_inf, LinearMap.mem_fixedSubmodule_iff,
    DistribSMul.toLinearMap_apply, Pi.single_decidableEq]

/-- The target idempotent fixes the inclusion of a component vector. -/
@[simp]
theorem single_one_smul_coe_vertexComponent [DecidableEq I] (i j : I)
    (x : vertexComponent D k M i j) : ε i • (x : M) = (x : M) :=
  ((mem_vertexComponent_iff D k M i j _).mp x.property).1

/-- The source idempotent fixes the inclusion of a component vector. -/
@[simp]
theorem op_single_one_smul_coe_vertexComponent [DecidableEq I] (i j : I)
    (x : vertexComponent D k M i j) : op (ε j) • (x : M) = (x : M) :=
  ((mem_vertexComponent_iff D k M i j _).mp x.property).2

variable [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M]

/-- Compress a vector to its two chosen endpoints. -/
def projectVertex (i j : I) : M →ₗ[k] vertexComponent D k M i j :=
  let L := DistribSMul.toLinearMap k M (ε i)
  let R := DistribSMul.toLinearMap k M (op (ε j))
  (L.comp R).codRestrict _ fun x ↦ by
    simp only [mem_vertexComponent_iff, L, R, LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
    constructor
    · rw [← mul_smul, (IsIdempotentElem.piSingle_one (α := D) i).eq]
    · rw [← smul_comm (ε i) (op (ε j)), ← mul_smul, ← op_mul,
        (IsIdempotentElem.piSingle_one (α := D) j).eq]

/-- Compression acts by the right and left endpoint idempotents on the underlying vector. -/
@[simp] theorem coe_projectVertex [DecidableEq I] (i j : I) (x : M) :
    (projectVertex D k M i j x : M) = ε i • (op (ε j) • x) := by
  simp only [projectVertex, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    DistribSMul.toLinearMap_apply, Pi.single_decidableEq]

/-- Acting first by the target idempotent does not change the projection. -/
@[simp]
theorem projectVertex_single_one_smul [DecidableEq I] (i j : I) (x : M) :
    projectVertex D k M i j (ε i • x) = projectVertex D k M i j x := by
  apply Subtype.ext
  rw [coe_projectVertex, coe_projectVertex, ← smul_comm (ε i) (op (ε j)), ← mul_smul,
    (IsIdempotentElem.piSingle_one (α := D) i).eq]

/-- Acting first by the source idempotent does not change the projection. -/
@[simp]
theorem projectVertex_op_single_one_smul [DecidableEq I] (i j : I) (x : M) :
    projectVertex D k M i j (op (ε j) • x) = projectVertex D k M i j x := by
  apply Subtype.ext
  rw [coe_projectVertex, coe_projectVertex, ← mul_smul, ← op_mul,
    (IsIdempotentElem.piSingle_one (α := D) j).eq]

/-- Compression fixes vectors already in the selected component. -/
@[simp] theorem projectVertex_coe (i j : I) (x : vertexComponent D k M i j) :
    projectVertex D k M i j x = x := by
  apply Subtype.ext
  rw [coe_projectVertex, op_single_one_smul_coe_vertexComponent,
    single_one_smul_coe_vertexComponent]

/-- Distinct vertex pairs have orthogonal projections. -/
theorem projectVertex_coe_of_ne {p q : I × I} (h : p ≠ q)
    (x : vertexComponent D k M q.2 q.1) :
    projectVertex D k M p.2 p.1 x = 0 := by
  have hx := (mem_vertexComponent_iff D k M q.2 q.1 _).mp x.property
  apply Subtype.ext
  rw [coe_projectVertex, Submodule.coe_zero]
  by_cases hs : p.1 = q.1
  · have ht : p.2 ≠ q.2 := fun e ↦ h (Prod.ext hs e)
    rw [smul_comm (ε p.2) (op (ε p.1)), ← hx.1, ← mul_smul,
      Pi.single_mul_single_of_ne ht, zero_smul, smul_zero]
  · rw [← hx.2, ← mul_smul, ← op_mul, Pi.single_mul_single_of_ne (Ne.symm hs),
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

variable (M : Type*) [AddCommMonoid M] [Module (∀ i, D i) M] [Module (∀ i, D i)ᵐᵒᵖ M]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M] (i j : I)

-- Use the underlying additive submonoid here. An auxiliary ground action on M
-- need not agree with either endpoint, even for a constant family of rings.
local notation "V" => (vertexComponent D ℕ M i j)

/-- Left scalars are supported at the target. -/
instance : SMul (D i) V where
  smul a x := ⟨Pi.single (M := D) i a • (x : M), by
    have hx := (mem_vertexComponent_iff D ℕ M i j _).mp x.property
    rw [mem_vertexComponent_iff]
    constructor
    · rw [← mul_smul, ← Pi.single_mul, one_mul]
    · rw [← smul_comm (Pi.single (M := D) i a) (op (ε j)), hx.2]⟩

/-- Right scalars are supported at the source. -/
instance : SMul (D j)ᵐᵒᵖ V where
  smul b x := ⟨op (Pi.single (M := D) j b.unop) • (x : M), by
    have hx := (mem_vertexComponent_iff D ℕ M i j _).mp x.property
    rw [mem_vertexComponent_iff]
    constructor
    · rw [smul_comm, hx.1]
    · rw [← mul_smul, ← op_mul, ← Pi.single_mul, mul_one]⟩

@[simp]
theorem coe_smul_vertexComponent [DecidableEq I] (a : D i) (x : V) :
    (↑(a • x) : M) = Pi.single (M := D) i a • (x : M) := by
  rw [Pi.single_decidableEq]
  rfl

@[simp]
theorem coe_op_smul_vertexComponent [DecidableEq I] (b : (D j)ᵐᵒᵖ) (x : V) :
    (↑(b • x) : M) = op (Pi.single (M := D) j b.unop) • (x : M) := by
  rw [Pi.single_decidableEq]
  rfl

/-- The target semiring acts unitally on its component. -/
instance : Module (D i) V where
  smul_add a x y := Subtype.ext (smul_add (Pi.single (M := D) i a) x.val y.val)
  smul_zero a := Subtype.ext (smul_zero (Pi.single (M := D) i a))
  zero_smul x := Subtype.ext (by simp)
  add_smul a b x := Subtype.ext (by simp [Pi.single_add, add_smul])
  mul_smul a b x := Subtype.ext (by simp [Pi.single_mul, mul_smul])
  one_smul x := Subtype.ext (single_one_smul_coe_vertexComponent D ℕ M i j x)

/-- The opposite source semiring acts unitally on its component. -/
instance : Module (D j)ᵐᵒᵖ V where
  smul_add a x y := Subtype.ext (smul_add (op (Pi.single (M := D) j a.unop)) x.val y.val)
  smul_zero a := Subtype.ext (smul_zero (op (Pi.single (M := D) j a.unop)))
  zero_smul x := Subtype.ext (by simp)
  add_smul a b x := Subtype.ext (by simp [Pi.single_add, add_smul])
  mul_smul a b x := Subtype.ext (by simp [Pi.single_mul, mul_smul])
  one_smul x := Subtype.ext (op_single_one_smul_coe_vertexComponent D ℕ M i j x)

instance : SMulCommClass (D i) (D j)ᵐᵒᵖ V where
  smul_comm a b x := Subtype.ext (smul_comm (Pi.single (M := D) i a)
    (op (Pi.single (M := D) j b.unop)) (x : M))

/-- The projection is semilinear for evaluation at the target. -/
@[simp]
theorem projectVertex_smul (s : ∀ i, D i) (x : M) :
    projectVertex D ℕ M i j (s • x) = s i • projectVertex D ℕ M i j x := by
  apply Subtype.ext
  simp only [coe_smul_vertexComponent, coe_projectVertex]
  rw [← smul_comm s (op (ε j))]
  simp only [← mul_smul, Pi.single_eq_same, ← Pi.single_mul_left, one_mul, mul_one]

/-- The projection is semilinear for opposite evaluation at the source. -/
@[simp]
theorem projectVertex_op_smul (s : (∀ i, D i)ᵐᵒᵖ) (x : M) :
    projectVertex D ℕ M i j (s • x) = op (s.unop j) • projectVertex D ℕ M i j x := by
  obtain ⟨s, rfl⟩ := op_surjective s
  apply Subtype.ext
  simp only [coe_op_smul_vertexComponent, coe_projectVertex, unop_op]
  rw [← smul_comm (ε i) (op (Pi.single (M := D) j (s j)))]
  simp only [← mul_smul, ← op_mul, Pi.single_eq_same, ← Pi.single_mul_right, mul_one, one_mul]

/-- Left finite generation descends through the projection at the target. -/
instance [Module.Finite (∀ i, D i) M] : Module.Finite (D i) V :=
  Module.Finite.of_surjective
    (σ := Pi.evalRingHom D i)
    { (projectVertex D ℕ M i j).toAddHom with map_smul' := projectVertex_smul D M i j }
    (fun x ↦ ⟨x, projectVertex_coe D ℕ M i j x⟩)

/-- Right finite generation descends through the projection at the source. -/
instance [Module.Finite (∀ i, D i)ᵐᵒᵖ M] : Module.Finite (D j)ᵐᵒᵖ V :=
  Module.Finite.of_surjective
    (σ := RingHom.op (Pi.evalRingHom D j))
    { (projectVertex D ℕ M i j).toAddHom with map_smul' := projectVertex_op_smul D M i j }
    (fun x ↦ ⟨x, projectVertex_coe D ℕ M i j x⟩)

/-- The product acts on the left through its target factor. -/
instance : Module (∀ i, D i) V := Module.compHom V (Pi.evalRingHom D i)

/-- The product acts on the right through its source factor. -/
instance : Module (∀ i, D i)ᵐᵒᵖ V := Module.compHom V (RingHom.op (Pi.evalRingHom D j))

@[simp]
theorem smul_vertexComponent (s : ∀ i, D i) (x : V) : s • x = s i • x := (rfl)

@[simp]
theorem op_smul_vertexComponent (s : (∀ i, D i)ᵐᵒᵖ) (x : V) :
    s • x = op (s.unop j) • x := (rfl)

-- Simplify the coercion before the action on the component reduces to a single coordinate.
/-- The inclusion of a component respects the left product action. -/
@[simp↓]
theorem coe_pi_smul_vertexComponent (s : ∀ i, D i) (x : V) :
    (↑(s • x) : M) = s • (x : M) := by
  rw [smul_vertexComponent, coe_smul_vertexComponent]
  simpa only [← mul_smul, ← Pi.single_mul_right, mul_one] using
    congrArg (s • ·) (single_one_smul_coe_vertexComponent D ℕ M i j x)

/-- The inclusion of a component respects the right product action. -/
@[simp↓]
theorem coe_op_pi_smul_vertexComponent (s : (∀ i, D i)ᵐᵒᵖ) (x : V) :
    (↑(s • x) : M) = s • (x : M) := by
  obtain ⟨s, rfl⟩ := op_surjective s
  simp only [op_smul_vertexComponent, coe_op_smul_vertexComponent, unop_op]
  simpa only [← mul_smul, ← op_mul, ← Pi.single_mul_left, one_mul] using
    congrArg (op s • ·) (op_single_one_smul_coe_vertexComponent D ℕ M i j x)

instance : SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V where
  smul_comm a b x := smul_comm (a i) (op (b.unop j)) x

section

variable [Finite I]

/-- The bimodule is the direct sum of its vertex components. The equivalence is
left linear and respects the right action by `vertexDirectSumEquiv_op_smul`. -/
def vertexDirectSumEquiv :
    M ≃ₗ[∀ i, D i] ⨁ p : I × I, ↥(vertexComponent D ℕ M p.2 p.1) := by
  let := Fintype.ofFinite I
  let e := LinearEquiv.ofPiDecomposition (isPiDecomposition_projectVertex D ℕ M)
  exact (e.toAddEquiv.toLinearEquiv (R := ∀ i, D i)
    (fun s x ↦ funext fun p ↦ by simp [e, Pi.smul_apply])).trans
      (DirectSum.linearEquivFunOnFintype _ _ _).symm

/-- Each coordinate is the projection at the two endpoints. -/
@[simp]
theorem vertexDirectSumEquiv_apply (x : M) (p : I × I) :
    vertexDirectSumEquiv D M x p = projectVertex D ℕ M p.2 p.1 x := by
  let := Fintype.ofFinite I
  rw [← DirectSum.linearEquivFunOnFintype_apply (∀ i, D i)]
  simp [vertexDirectSumEquiv, -DirectSum.linearEquivFunOnFintype_apply]

/-- The right action is preserved by the component decomposition. -/
@[simp]
theorem vertexDirectSumEquiv_op_smul (s : (∀ i, D i)ᵐᵒᵖ) (x : M) :
    vertexDirectSumEquiv D M (s • x) = s • vertexDirectSumEquiv D M x := by
  exact DirectSum.ext fun p ↦ by simp [DirectSum.smul_apply]

/-- Reassembly respects the right action as well as the bundled left action. -/
@[simp]
theorem vertexDirectSumEquiv_symm_op_smul (s : (∀ i, D i)ᵐᵒᵖ)
    (x : ⨁ p : I × I, ↥(vertexComponent D ℕ M p.2 p.1)) :
    (vertexDirectSumEquiv D M).symm (s • x) = s • (vertexDirectSumEquiv D M).symm x := by
  apply (vertexDirectSumEquiv D M).injective
  simp

variable [DecidableEq (I × I)]

/-- Including a component gives the corresponding single summand. -/
@[simp]
theorem vertexDirectSumEquiv_coe (x : V) :
    vertexDirectSumEquiv D M (x : M) =
      DirectSum.of (fun p : I × I ↦ ↥(vertexComponent D ℕ M p.2 p.1)) (j, i) x := by
  apply DirectSum.ext
  intro p
  rcases eq_or_ne p (j, i) with rfl | h
  · simp
  · rw [vertexDirectSumEquiv_apply, projectVertex_coe_of_ne D ℕ M h,
      DirectSum.of_eq_of_ne _ _ _ h]

-- The domain of `DirectSum.of` contains projections of `p`. Indexing on it would
-- prevent `simp` from recognizing a concrete pair `(j, i)` after those projections reduce.
/-- Reassembling a single summand is the inclusion of that component. -/
@[simp]
theorem vertexDirectSumEquiv_symm_of (p : I × I) (x : vertexComponent D ℕ M p.2 p.1) :
    (vertexDirectSumEquiv D M).symm
      (no_index (DirectSum.of (fun q : I × I ↦ ↥(vertexComponent D ℕ M q.2 q.1)) p x)) =
        (x : M) := by
  rw [LinearEquiv.symm_apply_eq, vertexDirectSumEquiv_coe]

end

/-- Reassemble a bimodule element by adding its components. -/
theorem vertexDirectSumEquiv_symm_apply [Fintype I]
    (x : ⨁ p : I × I, ↥(vertexComponent D ℕ M p.2 p.1)) :
    (vertexDirectSumEquiv D M).symm x = ∑ p, (x p : M) := by
  obtain ⟨y, rfl⟩ := (vertexDirectSumEquiv D M).surjective x
  simpa only [LinearEquiv.symm_apply_apply, vertexDirectSumEquiv_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] using
    (LinearMap.congr_fun (isPiDecomposition_projectVertex D ℕ M).sum_comp y).symm

end Actions

end Product

/-- Over a product of rings the target action supplies additive inverses on each component. -/
instance {I : Type*} (D : I → Type*) [∀ i, Ring (D i)] (M : Type*) [AddCommMonoid M]
    [Module (∀ i, D i) M] [Module (∀ i, D i)ᵐᵒᵖ M]
    [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M] (i j : I) :
    AddCommGroup (vertexComponent D ℕ M i j) :=
  Module.addCommMonoidToAddCommGroup (D i)

section Additive

variable {I : Type*} (D : I → Type*) [∀ i, Ring (D i)] (M : Type*) [AddCommGroup M]
  [Module (∀ i, D i) M] [Module (∀ i, D i)ᵐᵒᵖ M]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M] (i j : I)

@[simp]
theorem coe_neg_vertexComponent (x : vertexComponent D ℕ M i j) :
    (↑(-x) : M) = -(x : M) :=
  map_neg (vertexComponent D ℕ M i j).subtype x

@[simp]
theorem coe_sub_vertexComponent (x y : vertexComponent D ℕ M i j) :
    (↑(x - y) : M) = (x : M) - (y : M) :=
  map_sub (vertexComponent D ℕ M i j).subtype x y

@[simp]
theorem coe_zsmul_vertexComponent (n : ℤ) (x : vertexComponent D ℕ M i j) :
    (↑(n • x) : M) = n • (x : M) :=
  map_zsmul (vertexComponent D ℕ M i j).subtype n x

end Additive

section ScalarTower

variable (k I : Type*)
local notation "S" => I → k
local notation "K" => (fun _ : I ↦ k)
local notation "ε" => (fun i : I ↦ (Pi.single i (1 : k) : I → k))

/-- Ground scalars act through the right vertex action, so they commute with the left action. -/
scoped instance (priority := 100) leftSMulCommClass [Monoid k] (M : Type*) [SMul k M]
    [SMul (I → k) M] [MulAction (I → k)ᵐᵒᵖ M] [IsScalarTower k (I → k)ᵐᵒᵖ M]
    [SMulCommClass (I → k) (I → k)ᵐᵒᵖ M] : SMulCommClass S k M :=
  smulCommClass_of_isScalarTower Sᵐᵒᵖ

/-- For the opposite vertex algebra, left multiplication by a ground scalar on
coefficients commutes with the right vertex action. -/
scoped instance (priority := 100) rightSMulCommClass [Monoid k] (M : Type*) [SMul k M]
    [MulAction (I → k)ᵐᵒᵖ M] [IsScalarTower k (I → k)ᵐᵒᵖ M] : SMulCommClass Sᵐᵒᵖ k M where
  smul_comm s c x := by
    rw [← smul_one_smul Sᵐᵒᵖ c x, ← mul_smul, mul_smul_one, smul_assoc]

variable [Semiring k] (M : Type*) [AddCommMonoid M] [Module k M]
  [Module (I → k) M] [Module (I → k)ᵐᵒᵖ M] [SMulCommClass (I → k) (I → k)ᵐᵒᵖ M]

/-- The right action on the compressed vector uses only its source coordinate. -/
@[simp low]
theorem projectVertex_op_smul_of_isScalarTower [IsScalarTower k (I → k)ᵐᵒᵖ M]
    (i j : I) (s : Sᵐᵒᵖ) (x : M) :
    projectVertex K k M i j (s • x) = s.unop j • projectVertex K k M i j x := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_projectVertex, coe_projectVertex]
  rw [← mul_smul, ← smul_comm (ε i) (s.unop j), ← smul_assoc (s.unop j) (op (ε j)) x]
  congr 1
  apply congrArg (· • x)
  apply unop_injective
  rw [unop_mul, unop_smul, unop_op, Pi.smul_single_one, ← Pi.single_mul_right, mul_one]

end ScalarTower

end TauCeti.PiBimodule
