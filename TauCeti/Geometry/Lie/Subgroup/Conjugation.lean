/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Units.Conjugation
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Algebra.Lie.Normalizer
public import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.Geometry.Lie.Adjoint.InvariantSubmodule

/-!
# Conjugation and the linear Lie algebra of a subgroup

The normalizer acts by Lie algebra automorphisms. If a subgroup fixes the vectors
of one submodule modulo another, its Lie algebra acts trivially on the same vectors
modulo that submodule. This condition characterizes the Lie algebra of the kernel.

For a closed subgroup, `Subgroup.conj_sub_mem_of_commutator_mem` gives the converse
on the identity component. If the Lie algebra commutes with an element modulo an
invariant submodule, conjugation by the identity component fixes that element
modulo the submodule.

Suppose that every commutator of an element of `H` with `s` belongs to `N`.
For a real eigenvector of conjugation by `s` with eigenvalue other than one,
`Subgroup.mem_linearLieAlgebra_of_commutator_mem_of_conjLinear_eq_smul` transfers its
exponential line from `H` to `N`. This gives the corresponding inclusion of Lie algebra
vectors.

For a closed subspace of a complete real normed algebra, the Lie algebra of its
conjugation stabilizer consists of the vectors whose commutators preserve that subspace.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Proposition 8.2(c) and
  §10, pp. 386–387.

* Dave Witte Morris, *Ratner’s Theorems on Unipotent Flows*,
  [§4.9](https://arxiv.org/pdf/math/0310402#page=159), Proposition 4.9.12, Definition 4.9.18 and
  Corollary 4.9.21, on one-parameter subgroups and the adjoint action.
-/

public section

open NormedSpace Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- If all commutators of elements of `H` with `s` lie in `N`, the whole exponential line of
each eigenvector of conjugation by `s` with eigenvalue other than one lies in `N` whenever
it lies in `H`. Neither subgroup needs to be closed. -/
theorem mem_linearLieAlgebra_of_commutator_mem_of_conjLinear_eq_smul
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {H N : Subgroup Aˣ} {s : Aˣ} {x : A} {r : ℝ}
    (hc : ∀ a ∈ H, a * s * a⁻¹ * s⁻¹ ∈ N) (hx : x ∈ H.linearLieAlgebra)
    (hr : r ≠ 1) (hw : Units.conjLinear ℝ s x = r • x) : x ∈ N.linearLieAlgebra := by
  rw [mem_linearLieAlgebra_iff]
  intro t
  let a := t / (1 - r)
  have ha : a + -a * r = t := by
    have hne := sub_ne_zero.mpr hr.symm
    dsimp [a]
    field_simp
    ring
  have hconj : Units.conjLinear ℝ s (-(a • x)) = (-a * r) • x := by
    rw [← neg_smul, map_smul, hw, smul_smul]
  have he : s * (TauCeti.expUnit (a • x))⁻¹ * s⁻¹ = TauCeti.expUnit ((-a * r) • x) := by
    rw [← TauCeti.expUnit_neg, ← TauCeti.expUnit_units_conj]
    exact congrArg TauCeti.expUnit (by simpa only [Units.conjLinear_apply,
      Units.inv_eq_val_inv] using hconj)
  have hm := hc _ (mem_linearLieAlgebra_iff.mp hx a)
  have heq : TauCeti.expUnit (a • x) * s * (TauCeti.expUnit (a • x))⁻¹ * s⁻¹ =
      TauCeti.expUnit (t • x) := by
    calc
      _ = TauCeti.expUnit (a • x) * (s * (TauCeti.expUnit (a • x))⁻¹ * s⁻¹) := by
        simp only [mul_assoc]
      _ = _ := by rw [he, ← TauCeti.expUnit_add_smul, ha]
  exact heq ▸ hm

/-- For `g` in the normalizer of `H`, the conjugate of `x` by `g` lies in the linear Lie algebra of
`H` if and only if `x` does. -/
theorem toConjAct_smul_mem_linearLieAlgebra_iff
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {H : Subgroup Aˣ} {g : Aˣ}
    {x : A} (hg : g ∈ normalizer (H : Set Aˣ)) :
    ConjAct.toConjAct g • x ∈ H.linearLieAlgebra ↔ x ∈ H.linearLieAlgebra := by
  rw [mem_linearLieAlgebra_iff, mem_linearLieAlgebra_iff]
  refine forall_congr' fun t ↦ ?_
  rw [mem_normalizer_iff.1 hg (TauCeti.expUnit (t • x)), ← TauCeti.expUnit_units_conj,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, mul_smul_comm, smul_mul_assoc]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N : Subgroup Aˣ} {x y : A} {g : Aˣ} {V W : Submodule ℝ A}

local instance : CompleteSpace A := FiniteDimensional.completeSpace ℝ A

/-- If the commutators of a subgroup `H` with `s` lie in `N`, every eigenvector
in the Lie algebra of `H` for conjugation by `s` with eigenvalue other than one belongs
to the Lie algebra of `N`. -/
theorem mem_linearLieSubalgebra_of_commutator_mem_of_conjLinear_eq_smul
    {s : Aˣ} {r : ℝ} (hc : ∀ a ∈ H, a * s * a⁻¹ * s⁻¹ ∈ N)
    (hx : x ∈ H.linearLieSubalgebra) (hr : r ≠ 1) (hw : Units.conjLinear ℝ s x = r • x) :
    x ∈ N.linearLieSubalgebra := by
  have h := mem_linearLieAlgebra_of_commutator_mem_of_conjLinear_eq_smul hc
    (mem_linearLieSubalgebra_iff.mp hx) hr hw
  rw [mem_linearLieAlgebra_iff] at h
  rw [mem_linearLieSubalgebra]
  apply TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_forall
  simpa only [map_smul] using
    (TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff N x).mpr h

/-- Each member of the normalizer induces an automorphism of the linear Lie algebra. -/
noncomputable def linearLieSubalgebraAd (hg : g ∈ Subgroup.normalizer (H : Set Aˣ)) :
    H.linearLieSubalgebra ≃ₗ⁅ℝ⁆ H.linearLieSubalgebra := by
  let e := (MulSemiringAction.toAlgEquiv ℝ A (ConjAct.toConjAct g)).toLieEquiv
  refine e.ofSubalgebras _ _ (LieSubalgebra.map_eq_of_mem e ?_ ?_)
  · intro z hz
    simpa [e, ConjAct.units_smul_def] using conj_mem_linearLieSubalgebra_of_mem_normalizer hg hz
  · intro z hz
    have hi : g⁻¹ ∈ Subgroup.normalizer (H : Set Aˣ) := (Subgroup.normalizer _).inv_mem hg
    simpa [e, ConjAct.units_smul_def] using conj_mem_linearLieSubalgebra_of_mem_normalizer hi hz

/-- The normalizer action in the ambient algebra is conjugation by the unit. -/
@[simp] theorem linearLieSubalgebraAd_apply (hg : g ∈ Subgroup.normalizer (H : Set Aˣ))
    (z : H.linearLieSubalgebra) : (linearLieSubalgebraAd hg z).val = g.val * z.val * ↑(g⁻¹) := by
  simp only [linearLieSubalgebraAd, LieEquiv.ofSubalgebras_apply, AlgEquiv.toLieEquiv_apply,
    MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]

/-- The normalizer of a subgroup preserves its Lie algebra under conjugation. -/
theorem normalizer_le_conjStabilizer_linearLieSubalgebra (P : Subgroup Aˣ) :
    normalizer (P : Set Aˣ) ≤ P.linearLieSubalgebra.toSubmodule.conjStabilizer := by
  intro g hg
  exact Submodule.mem_conjStabilizer_iff_forall_mul_mul_inv_mem.mpr fun _ hx ↦
    conj_mem_linearLieSubalgebra_of_mem_normalizer hg hx

/-- Invariance of a closed subspace under a subgroup extends to its closure. -/
theorem conj_mem_of_mem_topologicalClosure
    (hV : ∀ g ∈ H, ∀ z ∈ V, g.val * z * ↑(g⁻¹) ∈ V)
    (hg : g ∈ H.topologicalClosure) (hy : y ∈ V) : g.val * y * ↑(g⁻¹) ∈ V := by
  exact closure_minimal (fun a ha ↦ hV a ha y hy)
    (V.isClosed_of_finiteDimensional.preimage (Units.continuous_conj_apply y)) hg

/-- An exponential in the direction of the subgroup Lie algebra preserves each
invariant subspace, even if the subgroup is not closed. -/
theorem conj_expUnit_mem_of_conj_mem
    (hV : ∀ g ∈ H, ∀ z ∈ V, g.val * z * ↑(g⁻¹) ∈ V)
    (hx : x ∈ H.linearLieSubalgebra) (hy : y ∈ V) (t : ℝ) :
    (TauCeti.expUnit (t • x)).val * y * ↑((TauCeti.expUnit (t • x))⁻¹) ∈ V := by
  have hm := mem_linearLieAlgebra_iff.mp
    (mem_linearLieSubalgebra_iff.mp
      (linearLieSubalgebra_mono H.le_topologicalClosure hx))
  exact conj_mem_of_mem_topologicalClosure hV (hm t) hy

/-- Invariance under conjugation implies invariance under commutators
with the linear Lie algebra. -/
theorem commutator_mem_of_conj_mem
    (hV : ∀ g ∈ H, ∀ z ∈ V, g.val * z * ↑(g⁻¹) ∈ V)
    (hx : x ∈ H.linearLieSubalgebra) (hy : y ∈ V) : x * y - y * x ∈ V := by
  refine (TauCeti.Lie.forall_exp_smul_mul_mem_iff_forall_commutator_mem x
    V.isClosed_of_finiteDimensional).mp ?_ y hy
  intro t z hz
  simpa only [TauCeti.expUnit_conj_eq]
    using conj_expUnit_mem_of_conj_mem hV hx hz t

/-- The linear Lie algebra of a subgroup normalizes that of any subgroup it normalizes. -/
theorem linearLieSubalgebra_le_normalizer (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) :
    H.linearLieSubalgebra ≤ N.linearLieSubalgebra.normalizer := by
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff]
  intro y hy
  rw [Ring.lie_def]
  exact commutator_mem_of_conj_mem (V := N.linearLieSubalgebra.toSubmodule)
    (fun _ hg _ hz ↦ conj_mem_linearLieSubalgebra_of_mem_normalizer (hn hg) hz) hx hy

/-- If a commutator belongs to an invariant subspace, the corresponding
exponential acts trivially on the vector modulo this subspace. -/
theorem conj_expUnit_sub_mem_of_commutator_mem
    (hV : ∀ g ∈ H, ∀ y ∈ V, g.val * y * ↑(g⁻¹) ∈ V)
    (hx : x ∈ H.linearLieSubalgebra) (hy : x * y - y * x ∈ V) (t : ℝ) :
    (TauCeti.expUnit (t • x)).val * y * ↑((TauCeti.expUnit (t • x))⁻¹) - y ∈ V := by
  -- The norm on the quotient A ⧸ V requires a closed subspace.
  have hVclosed : IsClosed (V : Set A) := V.isClosed_of_finiteDimensional
  let f := fun u : ℝ ↦ V.mkQL (exp (u • x) * y * exp (-(u • x)))
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have h := V.mkQL.comp_hasDerivAt (TauCeti.hasDerivAt_exp_smul_conj x y u)
    convert h using 1
    symm
    apply (Submodule.Quotient.mk_eq_zero V).mpr
    simpa only [TauCeti.expUnit_conj_eq] using
      conj_expUnit_mem_of_conj_mem hV hx hy u
  have he : f t = f 0 := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0
  rw [TauCeti.expUnit_conj_eq]
  apply (Submodule.Quotient.eq V).mp
  simp only [f, zero_smul, neg_zero, exp_zero, one_mul, mul_one] at he
  exact he

/-- The Lie algebra of the conjugation kernel consists of elements
of the Lie algebra of `H` whose commutators with `V` belong to `W`. -/
theorem mem_linearLieSubalgebra_conjugationKernel_iff
    {hW : ∀ g ∈ H, ∀ z ∈ W, g.val * z * ↑(g⁻¹) ∈ W} :
    x ∈ (conjugationKernel H V W hW).linearLieSubalgebra ↔
      x ∈ H.linearLieSubalgebra ∧ ∀ y ∈ V, x * y - y * x ∈ W := by
  have hw : IsClosed (W : Set A) := W.isClosed_of_finiteDimensional
  rw [mem_linearLieSubalgebra_iff, mem_linearLieAlgebra_iff]
  constructor
  · intro hm
    refine ⟨mem_linearLieSubalgebra_iff.mpr (mem_linearLieAlgebra_iff.mpr
      fun t ↦ (mem_conjugationKernel_iff.mp (hm t)).1), ?_⟩
    intro y hy
    have he (t : ℝ) : W.mkQL (exp (t • x) * y * exp (-(t • x)) - y) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      simpa only [TauCeti.expUnit_conj_eq] using
        (mem_conjugationKernel_iff.mp (hm t)).2 y hy
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : A ⧸ W)) (W.mkQL (x * y - y * x)) 0 := by
      simpa only [he, zero_smul, neg_zero, exp_zero, one_mul, mul_one] using
        W.mkQL.comp_hasDerivAt ((TauCeti.hasDerivAt_exp_smul_conj x y 0).sub_const y)
    exact (Submodule.Quotient.mk_eq_zero W).mp (hd.unique (hasDerivAt_const _ _))
  · rintro ⟨hx, hx'⟩ t
    have hm := mem_linearLieAlgebra_iff.mp (mem_linearLieSubalgebra_iff.mp hx)
    exact mem_conjugationKernel_iff.mpr ⟨hm t,
      fun y hy ↦ conj_expUnit_sub_mem_of_commutator_mem hW hx (hx' y hy) t⟩

/-- A commutator condition on a Lie algebra gives the corresponding
conjugation condition on the identity component. -/
theorem conj_sub_mem_of_commutator_mem
    (hH : IsClosed (H : Set Aˣ)) (hg : g ∈ H.ambientConnectedComponentOfOne)
    (hw : ∀ a ∈ H, ∀ y ∈ W, a.val * y * ↑(a⁻¹) ∈ W)
    (hx : ∀ y ∈ H.linearLieSubalgebra, y * x - x * y ∈ W) :
    g.val * x * ↑(g⁻¹) - x ∈ W := by
  have hle : H.ambientConnectedComponentOfOne ≤
      conjugationKernel H (Submodule.span ℝ {x}) W hw := by
    apply Subgroup.le_of_linearLieSubalgebra_le
      (Subgroup.isClosed_ambientConnectedComponentOfOne hH)
      H.isPreconnected_ambientConnectedComponentOfOne
    apply le_trans (Subgroup.linearLieSubalgebra_mono H.ambientConnectedComponentOfOne_le)
    intro y hy
    refine mem_linearLieSubalgebra_conjugationKernel_iff.mpr ⟨hy, ?_⟩
    intro z hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact W.smul_mem _ (hx y hy)
  exact (mem_conjugationKernel_iff.mp (hle hg)).2 x (Submodule.subset_span (Set.mem_singleton x))

end Subgroup

open Subgroup

namespace Submodule

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- For a closed subspace `D` of a complete real normed algebra, `x` lies in the Lie algebra
of the conjugation stabilizer of `D` if and only if `x * y - y * x ∈ D` for all `y ∈ D`. -/
@[simp] theorem mem_linearLieAlgebra_conjStabilizer_iff [CompleteSpace E]
    (D : Submodule ℝ E) (hD : IsClosed (D : Set E)) {x : E} :
    x ∈ D.conjStabilizer.linearLieAlgebra ↔ ∀ y ∈ D, x * y - y * x ∈ D := by
  rw [mem_linearLieAlgebra_iff,
    ← TauCeti.Lie.forall_exp_smul_mul_mem_iff_forall_commutator_mem x hD]
  have he (t : ℝ) (y : E) :
      Units.conjLinear ℝ (TauCeti.expUnit (t • x)) y =
        NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)) := by
    rw [Units.conjLinear_apply, Units.inv_eq_val_inv, TauCeti.expUnit_conj_eq]
  constructor
  · intro h t y hy
    rw [← he]
    exact (mem_conjStabilizer_iff.mp (h t)).1 y hy
  · intro h t
    apply mem_conjStabilizer_iff.mpr
    refine ⟨fun y hy ↦ by rw [he]; exact h t y hy, ?_⟩
    intro y hy
    rw [← TauCeti.expUnit_neg, ← neg_smul, he]
    exact h (-t) y hy

/-- In a finite-dimensional real normed algebra, `x` lies in the Lie subalgebra of the
conjugation stabilizer of `D` if and only if `x * y - y * x ∈ D` for all `y ∈ D`. -/
@[simp] theorem mem_linearLieSubalgebra_conjStabilizer_iff [FiniteDimensional ℝ E]
    {D : Submodule ℝ E} {x : E} :
    x ∈ D.conjStabilizer.linearLieSubalgebra ↔ ∀ y ∈ D, x * y - y * x ∈ D := by
  have := FiniteDimensional.completeSpace ℝ E
  have hD : IsClosed (D : Set E) := D.isClosed_of_finiteDimensional
  rw [mem_linearLieSubalgebra_iff,
    mem_linearLieAlgebra_conjStabilizer_iff D hD]

end Submodule
