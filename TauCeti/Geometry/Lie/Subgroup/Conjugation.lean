/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Algebra.Lie.Subalgebra.Normalizer
import TauCeti.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.Geometry.Lie.Adjoint.InvariantSubmodule
import TauCeti.Topology.Algebra.Group.Units

/-!
# Conjugation and the linear Lie algebra of a subgroup

The normalizer acts by Lie algebra automorphisms. If a subgroup fixes the vectors
of one submodule modulo another, its Lie algebra acts trivially on the same vectors
modulo that submodule. For a closed subgroup this condition characterizes the Lie
algebra of the kernel.

## References

* Dave Witte Morris, *Ratner’s Theorems on Unipotent Flows*,
  [§4.9](https://arxiv.org/pdf/math/0310402#page=159), Proposition 4.9.12, Definition 4.9.18 and
  Corollary 4.9.21, on one-parameter subgroups and the adjoint action.
-/

public section

open NormedSpace Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Module R A] {H : Subgroup Aˣ}
  {V W : Submodule R A} {g : Aˣ}

private theorem units_conj_mul {M : Type*} [Monoid M] (a b : Mˣ) (y : M) :
    a.val * (b.val * y * ↑(b⁻¹)) * ↑(a⁻¹) = (a * b).val * y * ↑((a * b)⁻¹) := by
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- The subgroup of `H` that fixes each vector of `V` modulo `W`. -/
noncomputable def conjugationKernel (H : Subgroup Aˣ) (V W : Submodule R A)
    (hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * ↑(g⁻¹) ∈ W) : Subgroup Aˣ where
  carrier := {g | g ∈ H ∧ ∀ y ∈ V, g.val * y * ↑(g⁻¹) - y ∈ W}
  one_mem' := ⟨H.one_mem, fun y _ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    intro y hy
    have h := W.add_mem (hW a ha _ (hb' y hy)) (ha' y hy)
    simpa only [mul_sub, sub_mul, sub_add_sub_cancel, units_conj_mul] using h
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.inv_mem ha, ?_⟩
    intro y hy
    have h := W.neg_mem (hW _ (H.inv_mem ha) _ (ha' y hy))
    simpa only [mul_sub, sub_mul, units_conj_mul, inv_mul_cancel, inv_one, Units.val_one,
      one_mul, mul_one, neg_sub] using h

variable {hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * ↑(g⁻¹) ∈ W}

/-- Membership in the kernel is the conjugation condition on each vector. -/
theorem mem_conjugationKernel_iff :
    g ∈ conjugationKernel H V W hW ↔ g ∈ H ∧ ∀ y ∈ V, g.val * y * ↑(g⁻¹) - y ∈ W := (Iff.rfl)

/-- The kernel of the conjugation action is contained in the acting subgroup. -/
theorem conjugationKernel_le : conjugationKernel H V W hW ≤ H :=
  fun _ h ↦ h.1

/-- The kernel is closed if the ambient subgroup and the submodule `W` are closed. -/
theorem isClosed_conjugationKernel [TopologicalSpace A] [IsTopologicalRing A]
    (hH : IsClosed (H : Set Aˣ)) (hw : IsClosed (W : Set A)) :
    IsClosed (conjugationKernel H V W hW : Set Aˣ) := by
  have he : (conjugationKernel H V W hW : Set Aˣ) = (H : Set Aˣ) ∩
      ⋂ y ∈ V, (fun g : Aˣ ↦ g.val * y * ↑(g⁻¹) - y) ⁻¹' (W : Set A) := by
    ext g
    simp only [mem_inter_iff, mem_iInter, mem_preimage, SetLike.mem_coe,
      mem_conjugationKernel_iff]
  rw [he]
  exact hH.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    hw.preimage ((Units.continuous_conj_apply _).sub continuous_const))

/-- The kernel is normal in `H` if `V` is invariant. -/
theorem le_normalizer_conjugationKernel (hV : ∀ g ∈ H, ∀ y ∈ V, g.val * y * ↑(g⁻¹) ∈ V) :
    H ≤ Subgroup.normalizer (conjugationKernel H V W hW : Set Aˣ) := by
  have hc {a b : Aˣ} (ha : a ∈ H) (hb : b ∈ conjugationKernel H V W hW) :
      a * b * a⁻¹ ∈ conjugationKernel H V W hW := by
    obtain ⟨hb, hk⟩ := mem_conjugationKernel_iff.mp hb
    refine ⟨H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha), ?_⟩
    intro y hy
    have h := hW a ha _ (hk _ (hV _ (H.inv_mem ha) _ hy))
    simpa only [mul_sub, sub_mul, units_conj_mul, mul_inv_cancel, inv_one, Units.val_one,
      one_mul, mul_one, ← mul_assoc a b a⁻¹] using h
  exact Subgroup.le_normalizer_iff.mpr (fun _ ha _ hb ↦ hc ha hb)

end Algebra

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N : Subgroup Aˣ} {x y : A} {g : Aˣ} {V W : Submodule ℝ A}

local instance : CompleteSpace A := FiniteDimensional.completeSpace ℝ A

private theorem expUnit_conj_eq (x y : A) (t : ℝ) :
    (TauCeti.expUnit (t • x)).val * y * ↑((TauCeti.expUnit (t • x))⁻¹) =
      exp (t • x) * y * exp (-(t • x)) := by
  rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, TauCeti.expUnit_coe]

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
  simp [linearLieSubalgebraAd, ConjAct.units_smul_def]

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
    ((mem_linearLieSubalgebra_iff H.isClosed_topologicalClosure).mp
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
  simpa only [expUnit_conj_eq]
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
  have : IsClosed (V : Set A) := V.isClosed_of_finiteDimensional
  let f := fun u : ℝ ↦ V.mkQL (exp (u • x) * y * exp (-(u • x)))
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have h := V.mkQL.comp_hasDerivAt (TauCeti.hasDerivAt_exp_smul_conj x y u)
    convert h using 1
    symm
    apply (Submodule.Quotient.mk_eq_zero V).mpr
    simpa only [expUnit_conj_eq] using
      conj_expUnit_mem_of_conj_mem hV hx hy u
  have he : f t = f 0 := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0
  apply (Submodule.Quotient.mk_eq_zero V).mp
  rw [← V.mkQ_apply, ← V.mkQL_apply, map_sub, sub_eq_zero]
  rw [expUnit_conj_eq]
  simpa only [f, zero_smul, neg_zero, exp_zero, one_mul, mul_one] using he

/-- For closed `H`, the Lie algebra of the conjugation kernel consists of elements
of the Lie algebra of `H` whose commutators with `V` belong to `W`. -/
theorem mem_linearLieSubalgebra_conjugationKernel_iff (hH : IsClosed (H : Set Aˣ))
    {hW : ∀ g ∈ H, ∀ z ∈ W, g.val * z * ↑(g⁻¹) ∈ W} :
    x ∈ (conjugationKernel H V W hW).linearLieSubalgebra ↔
      x ∈ H.linearLieSubalgebra ∧ ∀ y ∈ V, x * y - y * x ∈ W := by
  have hw : IsClosed (W : Set A) := W.isClosed_of_finiteDimensional
  rw [mem_linearLieSubalgebra_iff (isClosed_conjugationKernel hH hw), mem_linearLieAlgebra_iff]
  constructor
  · intro hm
    refine ⟨(mem_linearLieSubalgebra_iff hH).mpr (mem_linearLieAlgebra_iff.mpr
      fun t ↦ (mem_conjugationKernel_iff.mp (hm t)).1), ?_⟩
    intro y hy
    have he (t : ℝ) : W.mkQL (exp (t • x) * y * exp (-(t • x)) - y) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      simpa only [expUnit_conj_eq] using
        (mem_conjugationKernel_iff.mp (hm t)).2 y hy
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : A ⧸ W)) (W.mkQL (x * y - y * x)) 0 := by
      simpa only [he, zero_smul, neg_zero, exp_zero, one_mul, mul_one] using
        W.mkQL.comp_hasDerivAt ((TauCeti.hasDerivAt_exp_smul_conj x y 0).sub_const y)
    exact (Submodule.Quotient.mk_eq_zero W).mp (hd.unique (hasDerivAt_const _ _))
  · rintro ⟨hx, hx'⟩ t
    have hm := mem_linearLieAlgebra_iff.mp ((mem_linearLieSubalgebra_iff hH).mp hx)
    exact mem_conjugationKernel_iff.mpr ⟨hm t,
      fun y hy ↦ conj_expUnit_sub_mem_of_commutator_mem hW hx (hx' y hy) t⟩

end Subgroup
