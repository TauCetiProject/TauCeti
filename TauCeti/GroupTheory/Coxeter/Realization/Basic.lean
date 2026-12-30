/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Reflection
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Realizations of a Coxeter matrix

Let `M` be a Coxeter matrix on `B` and `k` a commutative ring. A *realization* of `M` on a
`k`-module `X` consists of roots `α_s ∈ X` and coroots `α_s^∨ ∈ X* = Hom_k(X, k)`, for `s ∈ B`, with
`α_s^∨(α_s) = 2`, such that the reflections `s(x) = x - α_s^∨(x) α_s` satisfy the relations of `M`.
It is the linear datum from which Soergel bimodules and the diagrammatic Hecke category of a
Coxeter system are built: the polynomial ring of the theory is the symmetric algebra of `X`, with
the action of the Coxeter group induced from `X`.

The definition makes sense over every commutative ring, and the reflections need not be
distinct or nontrivial, so a realization can be reduced modulo a prime. This file constructs the
representation attached to a realization, the dual realization and the base change of a
realization. No finiteness or freeness of `X` is assumed; the literature asks `X` to be free of
finite rank.

Apart from that, a realization here is given by the conditions (1)–(2) of Definition 3.1 of Elias
and Williamson, or (i)–(ii) of Definition 5.1 of Hazi. The module `X` is the `𝔥*` of Elias and
Williamson, who put the coroots in `𝔥` and the roots in `𝔥*`; for `X` free of finite rank this is
equivalent, with `𝔥 = X*`. Two further conditions, on the two-colored quantum numbers and binomials
of the Cartan matrix, are not part of the structure and are separate hypotheses where they are
needed: the technical condition (3.3) of Elias and Williamson, which is their Definition 3.1 (3),
and the condition of Abe, which is Hazi's Definition 5.1 (iii).

## Main definitions

* `CoxeterMatrix.Realization M k X`: realizations of `M` over `k` on `X`.
* `CoxeterMatrix.Realization.cartanMatrix`: the Cartan matrix `a_st = α_s^∨(α_t)`.
* `CoxeterMatrix.Realization.reflection`: the reflection `s(x) = x - α_s^∨(x) α_s`.
* `CoxeterMatrix.Realization.representation`: the representation on `X` of the group of a Coxeter
  system with matrix `M`.
* `CoxeterMatrix.Realization.dual`: the realization on `X*` with roots and coroots exchanged.
* `CoxeterMatrix.Realization.baseChange`: the realization on `A ⊗[k] X`.
* `CoxeterMatrix.Realization.IsSymmetric`, `CoxeterMatrix.Realization.IsFaithful`: the Cartan matrix
  is symmetric, respectively the representation is injective.

## Main results

* `CoxeterMatrix.Realization.representation_dual`: the dual realization gives the contragredient
  representation.
* `CoxeterMatrix.Realization.representation_baseChange`: the representation commutes with base
  change.
* `CoxeterMatrix.Realization.IsSymmetric.baseChange`: base change preserves symmetry.
* `CoxeterMatrix.Realization.IsFaithful.of_baseChange`,
  `CoxeterMatrix.Realization.isFaithful_baseChange_iff`: a realization with a faithful base change
  is faithful, and the converse holds for flat `X` and an injective `k → A`. It fails for
  `ℤ → ℤ/2`.

## References

* B. Elias and G. Williamson, *Soergel calculus*, Representation Theory 20 (2016), Section 3.1.
* A. Hazi, *Existence and rotatability of the two-colored Jones–Wenzl projector*, Definition 5.1.
-/

public section

noncomputable section

open Module TensorProduct

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B) (k : Type*) [CommRing k] (X : Type*) [AddCommGroup X]
  [Module k X]

/-- A **realization** of the Coxeter matrix `M` over `k` on the module `X`: roots `α_s ∈ X` and
coroots `α_s^∨ ∈ X*` with `α_s^∨(α_s) = 2`, such that the reflections `x ↦ x - α_s^∨(x) α_s` satisfy
the relations of `M`. This is Elias–Williamson, Definition 3.1 (1)–(2), with `X` in the role of
their `𝔥*` and not assumed free of finite rank. Their technical condition (3.3) and the Abe
condition are not included, and are separate hypotheses where they are needed. -/
@[ext]
structure Realization where
  /-- The root `α_s`. -/
  root : B → X
  /-- The coroot `α_s^∨`. -/
  coroot : B → Dual k X
  /-- A coroot takes the value `2` on its root. -/
  coroot_root (s : B) : coroot s (root s) = 2
  /-- The reflections satisfy the Coxeter relations. -/
  isLiftable : M.IsLiftable fun s ↦ preReflection (root s) (coroot s)

variable {M k X}

namespace Realization

variable (P : Realization M k X)

attribute [simp] coroot_root

/-! ### The Cartan matrix and the reflections -/

/-- The **Cartan matrix** `a_st = α_s^∨(α_t)` of a realization. -/
def cartanMatrix : Matrix B B k :=
  .of fun s t ↦ P.coroot s (P.root t)

/-- The entries of the Cartan matrix. -/
theorem cartanMatrix_apply (s t : B) : P.cartanMatrix s t = P.coroot s (P.root t) := (rfl)

/-- The diagonal entries of the Cartan matrix are `2`. -/
@[simp]
theorem cartanMatrix_apply_self (s : B) : P.cartanMatrix s s = 2 := by
  rw [cartanMatrix_apply, coroot_root]

/-- The **reflection** `s(x) = x - α_s^∨(x) α_s` of a realization. -/
def reflection (s : B) : Module.End k X :=
  preReflection (P.root s) (P.coroot s)

/-- The reflection as a `Module.preReflection`. -/
theorem reflection_def (s : B) : P.reflection s = preReflection (P.root s) (P.coroot s) := (rfl)

/-- The formula `s(x) = x - α_s^∨(x) α_s`. -/
theorem reflection_apply (s : B) (x : X) :
    P.reflection s x = x - P.coroot s x • P.root s :=
  preReflection_apply ..

/-- The reflection `s` moves `x` by `α_s^∨(x) α_s`: `x - s(x) = α_s^∨(x) α_s`. -/
theorem sub_reflection_apply (s : B) (x : X) :
    x - P.reflection s x = P.coroot s x • P.root s := by
  rw [reflection_apply, sub_sub_cancel]

/-- The reflections of a realization satisfy the Coxeter relations. -/
theorem isLiftable_reflection : M.IsLiftable P.reflection :=
  P.isLiftable

/-- The reflection `s` sends the root `α_t` to `α_t - a_st α_s`. -/
theorem reflection_root (s t : B) :
    P.reflection s (P.root t) = P.root t - P.cartanMatrix s t • P.root s := by
  rw [reflection_apply, cartanMatrix_apply]

/-- The reflection `s` negates the root `α_s`. -/
@[simp]
theorem reflection_root_self (s : B) : P.reflection s (P.root s) = -P.root s :=
  preReflection_apply_self (P.coroot_root s)

/-- The reflection `s` fixes the kernel of `α_s^∨` pointwise. -/
theorem reflection_apply_of_coroot_eq_zero {s : B} {x : X} (hx : P.coroot s x = 0) :
    P.reflection s x = x :=
  preReflection_apply_of_eq_zero hx

/-- The reflection `s` translates a vector `x` with `α_s^∨(x) = 1` by `-α_s`. -/
theorem reflection_apply_of_coroot_eq_one {s : B} {x : X} (hx : P.coroot s x = 1) :
    P.reflection s x = x - P.root s := by
  rw [reflection_apply, hx, one_smul]

/-- The reflection `s` moves every vector by a multiple of `α_s`. -/
theorem reflection_apply_sub_mem_span (s : B) (x : X) :
    P.reflection s x - x ∈ Submodule.span k {P.root s} := by
  rw [reflection_apply, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Each reflection of a realization is an involution. -/
theorem involutive_reflection (s : B) : Function.Involutive (P.reflection s) :=
  involutive_preReflection (P.coroot_root s)

/-- The square of a reflection in the endomorphism ring is the identity. -/
@[simp]
theorem reflection_mul_self (s : B) : P.reflection s * P.reflection s = 1 :=
  LinearMap.ext (P.involutive_reflection s)

/-! ### The representation -/

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The **representation of a realization**: the group `W` of a Coxeter system with matrix `M` acts
on `X`, with the simple reflections acting by the reflections of the realization. -/
def representation : Representation k W X :=
  cs.lift ⟨P.reflection, P.isLiftable_reflection⟩

/-- A simple reflection acts by the corresponding reflection of the realization. -/
@[simp]
theorem representation_simple (s : B) : P.representation cs (cs.simple s) = P.reflection s :=
  cs.lift_apply_simple P.isLiftable_reflection s

/-- The representation of a realization is the only one in which the simple reflections act by the
reflections of the realization. -/
theorem eq_representation_iff {ρ : Representation k W X} :
    ρ = P.representation cs ↔ ∀ s, ρ (cs.simple s) = P.reflection s := by
  refine ⟨fun h s ↦ by rw [h, representation_simple], fun h ↦ cs.ext_simple fun s ↦ ?_⟩
  rw [h, representation_simple]

/-! ### The dual realization -/

/-- The contragredient representation at a simple reflection. -/
private theorem dual_representation_simple (s : B) :
    (P.representation cs).dual (cs.simple s) =
      preReflection (P.coroot s) (Dual.eval k X (P.root s)) := by
  rw [Representation.dual_apply, cs.inv_simple, representation_simple, reflection_def,
    transpose_preReflection]

/-- The **dual realization** on `X*`: its roots are the coroots `α_s^∨`, and its coroots are the
evaluations at the roots `α_s`. -/
def dual : Realization M k (Dual k X) where
  root := P.coroot
  coroot s := Dual.eval k X (P.root s)
  coroot_root := P.coroot_root
  isLiftable := M.toCoxeterSystem.isLiftable_of_monoidHom _
    (P.dual_representation_simple M.toCoxeterSystem)

/-- The roots of the dual realization are the coroots. -/
@[simp]
theorem root_dual (s : B) : P.dual.root s = P.coroot s := (rfl)

/-- The coroots of the dual realization are the evaluations at the roots. -/
@[simp]
theorem coroot_dual (s : B) : P.dual.coroot s = Dual.eval k X (P.root s) := (rfl)

/-- The Cartan matrix of the dual realization is the transpose of the Cartan matrix. -/
@[simp]
theorem cartanMatrix_dual : P.dual.cartanMatrix = P.cartanMatrix.transpose := by
  ext s t
  simp [cartanMatrix_apply]

/-- The reflections of the dual realization are the transposes of the reflections. -/
@[simp]
theorem reflection_dual (s : B) :
    P.dual.reflection s = Dual.transpose (R := k) (P.reflection s) :=
  (transpose_preReflection _ _).symm

/-- The dual action of a reflection: `s(f) = f - f(α_s) α_s^∨`. -/
theorem reflection_dual_apply (s : B) (f : Dual k X) :
    P.dual.reflection s f = f - f (P.root s) • P.coroot s := by
  rw [P.dual.reflection_apply, coroot_dual, root_dual, Dual.eval_apply]

/-- The representation of the dual realization is the contragredient of the representation of the
realization. -/
@[simp]
theorem representation_dual : P.dual.representation cs = (P.representation cs).dual :=
  ((P.dual.eq_representation_iff cs).2 fun s ↦ P.dual_representation_simple cs s).symm

/-! ### Base change -/

variable (A : Type*) [CommRing A] [Algebra k A]

/-- The **base change** of a realization along `k → A`: the realization on `A ⊗[k] X` with roots
`1 ⊗ α_s` and the base-changed coroots. -/
def baseChange : Realization M A (A ⊗[k] X) where
  root s := 1 ⊗ₜ[k] P.root s
  coroot s := (P.coroot s).baseChange A
  coroot_root s := by
    rw [Dual.baseChange_apply_tmul, coroot_root, ofNat_smul_eq_nsmul, nsmul_one, Nat.cast_ofNat]
  isLiftable := M.toCoxeterSystem.isLiftable_of_monoidHom
    ((P.representation M.toCoxeterSystem).baseChange A) fun s ↦ by
      rw [Representation.baseChange_apply, representation_simple, reflection_def,
        baseChange_preReflection]

/-- The roots of the base change. -/
@[simp]
theorem root_baseChange (s : B) : (P.baseChange A).root s = 1 ⊗ₜ[k] P.root s := (rfl)

/-- The coroots of the base change. -/
@[simp]
theorem coroot_baseChange (s : B) :
    (P.baseChange A).coroot s = (P.coroot s).baseChange A := (rfl)

/-- The Cartan matrix of the base change is the image of the Cartan matrix. -/
@[simp]
theorem cartanMatrix_baseChange :
    (P.baseChange A).cartanMatrix = P.cartanMatrix.map (algebraMap k A) := by
  ext s t
  simp [cartanMatrix_apply, Algebra.algebraMap_eq_smul_one]

/-- The reflections of the base change are the base changes of the reflections. -/
@[simp]
theorem reflection_baseChange (s : B) :
    (P.baseChange A).reflection s = (P.reflection s).baseChange A :=
  (baseChange_preReflection A _ _).symm

/-- The representation of the base change is the base change of the representation. -/
@[simp]
theorem representation_baseChange :
    (P.baseChange A).representation cs = (P.representation cs).baseChange A :=
  (((P.baseChange A).eq_representation_iff cs).2 fun s ↦ by simp).symm

/-! ### Symmetric and faithful realizations -/

/-- A realization is **symmetric** if `a_st = a_ts` for all `s` and `t`. -/
def IsSymmetric : Prop :=
  P.cartanMatrix.IsSymm

/-- A realization is symmetric exactly when its Cartan matrix is a symmetric matrix. -/
theorem isSymmetric_def : P.IsSymmetric ↔ P.cartanMatrix.IsSymm := Iff.rfl

/-- A realization is symmetric exactly when `α_s^∨(α_t) = α_t^∨(α_s)` for all `s` and `t`. -/
theorem isSymmetric_iff :
    P.IsSymmetric ↔ ∀ s t, P.coroot s (P.root t) = P.coroot t (P.root s) := by
  simp only [IsSymmetric, Matrix.IsSymm.ext_iff, cartanMatrix_apply]
  exact forall_comm

/-- The dual realization is symmetric exactly when the realization is. -/
@[simp]
theorem isSymmetric_dual_iff : P.dual.IsSymmetric ↔ P.IsSymmetric := by
  simp only [isSymmetric_iff, root_dual, coroot_dual, Dual.eval_apply]
  exact forall_comm

/-- A realization is **faithful** if the group of the Coxeter system acts faithfully on `X`. -/
def IsFaithful : Prop :=
  Function.Injective (P.representation cs)

/-- A realization is faithful exactly when its representation is injective. -/
theorem isFaithful_def : P.IsFaithful cs ↔ Function.Injective (P.representation cs) := Iff.rfl

/-- A realization is faithful exactly when only the identity of `W` acts as the identity. -/
theorem isFaithful_iff :
    P.IsFaithful cs ↔ ∀ w, P.representation cs w = 1 → w = 1 :=
  injective_iff_map_eq_one _

/-- A realization is faithful exactly when its representation has trivial kernel. -/
theorem isFaithful_iff_ker_eq_bot :
    P.IsFaithful cs ↔ (P.representation cs).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).symm

variable {P cs}

/-- Base change preserves symmetric realizations. -/
theorem IsSymmetric.baseChange (h : P.IsSymmetric) : (P.baseChange A).IsSymmetric := by
  rw [IsSymmetric, cartanMatrix_baseChange]
  exact Matrix.IsSymm.map h _

variable {A} in
/-- A realization is faithful if one of its base changes is. -/
theorem IsFaithful.of_baseChange (h : (P.baseChange A).IsFaithful cs) : P.IsFaithful cs := by
  rw [isFaithful_iff_ker_eq_bot, representation_baseChange] at h
  rw [isFaithful_iff_ker_eq_bot, eq_bot_iff, ← h]
  exact Representation.ker_le_ker_baseChange A _

variable (P cs) in
/-- On a flat module, base change along an injective map `k → A` preserves and reflects
faithfulness. For `k → A` not injective it need not preserve it: the realization of a single
reflection on `ℤ` is faithful, and its reduction modulo `2` is not. -/
@[simp]
theorem isFaithful_baseChange_iff [FaithfulSMul k A] [Flat k X] :
    (P.baseChange A).IsFaithful cs ↔ P.IsFaithful cs := by
  rw [isFaithful_iff_ker_eq_bot, isFaithful_iff_ker_eq_bot, representation_baseChange,
    Representation.ker_baseChange]

end Realization

end CoxeterMatrix
