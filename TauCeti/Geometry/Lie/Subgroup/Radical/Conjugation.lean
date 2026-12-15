/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Basic
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Trivial action on a quotient of invariant matrix spaces

Differentiate a conjugation along an exponential path to relate the
group action and the Lie bracket. A subspace invariant under the group
is invariant under the Lie algebra. The converse used here concerns the
action of the identity component on a quotient.
-/

public section

open NormedSpace Set
open scoped Topology

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H : Subgroup Aˣ} {x y : A} {g : Aˣ} {V W : Submodule ℝ A}

private theorem hasDerivAt_conj_expUnit (x y : A) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (TauCeti.expUnit (u • x)).val * y * (TauCeti.expUnit (u • x)).inv)
      ((TauCeti.expUnit (t • x)).val * (x * y - y * x) * (TauCeti.expUnit (t • x)).inv) t := by
  have := FiniteDimensional.completeSpace ℝ A
  have h := ((hasDerivAt_exp_smul_const x t).mul_const y).mul
    (hasDerivAt_exp_smul_const' (-x) t)
  have he (u : ℝ) : (TauCeti.expUnit (u • x)).inv = exp (u • -x) := by
    rw [smul_neg, ← TauCeti.expUnit_coe, TauCeti.expUnit_neg]
    rfl
  simp only [he, TauCeti.expUnit_coe, mul_sub, sub_mul, mul_assoc]
  simpa only [Pi.mul_def, neg_mul, mul_neg, mul_assoc, sub_eq_add_neg] using h

/-- Invariance under conjugation implies invariance under commutators
with the Lie algebra. -/
theorem commutator_mem_of_conj_mem (hH : IsClosed (H : Set Aˣ))
    (hV : ∀ g ∈ H, ∀ y ∈ V, g.val * y * g.inv ∈ V)
    (hx : x ∈ H.linearLieSubalgebra) (hy : y ∈ V) : x * y - y * x ∈ V := by
  have : IsClosed (V : Set A) := V.isClosed_of_finiteDimensional
  have hm := Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hH).mp hx)
  have h := V.mkQL.comp_hasDerivAt (hasDerivAt_conj_expUnit x y 0)
  have he (t : ℝ) : V.mkQL
      ((TauCeti.expUnit (t • x)).val * y * (TauCeti.expUnit (t • x)).inv) = 0 :=
    (Submodule.Quotient.mk_eq_zero V).mpr (hV _ (hm t) _ hy)
  simp only [he] at h
  simp [TauCeti.expUnit_zero] at h
  exact (Submodule.Quotient.mk_eq_zero V).mp (h.unique (hasDerivAt_const _ _))

/-- If a commutator belongs to an invariant subspace, the corresponding
exponential acts trivially on the vector modulo this subspace. -/
theorem conj_expUnit_sub_mem_of_commutator_mem (hH : IsClosed (H : Set Aˣ))
    (hV : ∀ g ∈ H, ∀ y ∈ V, g.val * y * g.inv ∈ V)
    (hx : x ∈ H.linearLieSubalgebra) (hy : x * y - y * x ∈ V) (t : ℝ) :
    (TauCeti.expUnit (t • x)).val * y * (TauCeti.expUnit (t • x)).inv - y ∈ V := by
  have : IsClosed (V : Set A) := V.isClosed_of_finiteDimensional
  have hm := Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hH).mp hx)
  let f := fun u : ℝ ↦ V.mkQL
    ((TauCeti.expUnit (u • x)).val * y * (TauCeti.expUnit (u • x)).inv)
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have h := V.mkQL.comp_hasDerivAt (hasDerivAt_conj_expUnit x y u)
    convert h using 1
    exact ((Submodule.Quotient.mk_eq_zero V).mpr (hV _ (hm u) _ hy)).symm
  have he : f t = f 0 := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0
  apply (Submodule.Quotient.mk_eq_zero V).mp
  rw [← V.mkQ_apply, ← V.mkQL_apply, map_sub, sub_eq_zero]
  simpa [f, TauCeti.expUnit_zero] using he

/-- The subgroup of `H` that fixes each vector of `V` modulo `W`. -/
noncomputable def conjugationKernel (H : Subgroup Aˣ) (V W : Submodule ℝ A)
    (hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * g.inv ∈ W) : Subgroup Aˣ where
  carrier := {g | g ∈ H ∧ ∀ y ∈ V, g.val * y * g.inv - y ∈ W}
  one_mem' := ⟨H.one_mem, fun y _ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    intro y hy
    have h := W.add_mem (hW a ha _ (hb' y hy)) (ha' y hy)
    simpa only [mul_sub, sub_mul, sub_add_sub_cancel, mul_assoc, Units.val_mul] using! h
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.inv_mem ha, ?_⟩
    intro y hy
    have h := W.neg_mem (hW _ (H.inv_mem ha) _ (ha' y hy))
    change -(a.inv * (a.val * y * a.inv - y) * a.val) ∈ W at h
    simpa [mul_sub, sub_mul, mul_assoc] using h

variable {hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * g.inv ∈ W}

omit [FiniteDimensional ℝ A] in
/-- Membership in the kernel is the conjugation condition on each vector. -/
theorem mem_conjugationKernel_iff :
    g ∈ conjugationKernel H V W hW ↔ g ∈ H ∧ ∀ y ∈ V, g.val * y * g.inv - y ∈ W := Iff.rfl

/-- The kernel is closed if the ambient subgroup is closed. -/
theorem isClosed_conjugationKernel (hH : IsClosed (H : Set Aˣ)) :
    IsClosed (conjugationKernel H V W hW : Set Aˣ) := by
  have he : (conjugationKernel H V W hW : Set Aˣ) = (H : Set Aˣ) ∩
      ⋂ y ∈ V, (fun g : Aˣ ↦ g.val * y * g.inv - y) ⁻¹' (W : Set A) := by
    ext g
    simp only [mem_inter_iff, mem_iInter, mem_preimage, SetLike.mem_coe,
      mem_conjugationKernel_iff]
  rw [he]
  exact hH.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    W.isClosed_of_finiteDimensional.preimage
      (((Units.continuous_val.mul continuous_const).mul
        (Units.continuous_val.comp continuous_inv)).sub continuous_const))

omit [FiniteDimensional ℝ A] in
/-- The kernel is normal in `H` if `V` is invariant. -/
theorem le_normalizer_conjugationKernel (hV : ∀ g ∈ H, ∀ y ∈ V, g.val * y * g.inv ∈ V) :
    H ≤ Subgroup.normalizer (conjugationKernel H V W hW : Set Aˣ) := by
  have hc {a b : Aˣ} (ha : a ∈ H) (hb : b ∈ conjugationKernel H V W hW) :
      a * b * a⁻¹ ∈ conjugationKernel H V W hW := by
    obtain ⟨hb, hk⟩ := mem_conjugationKernel_iff.mp hb
    refine ⟨H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha), ?_⟩
    intro y hy
    have h := hW a ha _ (hk _ (hV _ (H.inv_mem ha) _ hy))
    change a.val * (b.val * (a.inv * y * a.val) * b.inv - a.inv * y * a.val) * a.inv ∈ W at h
    change a.val * b.val * a.inv * y * (a.val * (b.inv * a.inv)) - y ∈ W
    simpa [mul_sub, sub_mul, mul_assoc] using h
  intro a ha
  apply Subgroup.mem_normalizer_iff.mpr
  intro b
  exact ⟨hc ha, fun h ↦ by simpa [mul_assoc] using hc (H.inv_mem ha) h⟩

/-- An element of the Lie algebra belongs to the kernel Lie algebra
if it acts trivially on each vector modulo the invariant subspace. -/
theorem mem_linearLieSubalgebra_conjugationKernel (hH : IsClosed (H : Set Aˣ))
    (hx : x ∈ H.linearLieSubalgebra) (hx' : ∀ y ∈ V, x * y - y * x ∈ W) :
    x ∈ (conjugationKernel H V W hW).linearLieSubalgebra := by
  rw [Subgroup.mem_linearLieSubalgebra_iff (isClosed_conjugationKernel hH),
    Subgroup.mem_linearLieAlgebra_iff]
  have hm := Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hH).mp hx)
  exact fun t ↦ ⟨hm t, fun y hy ↦ conj_expUnit_sub_mem_of_commutator_mem hH hW hx (hx' y hy) t⟩

/-- The identity component acts trivially on the radical modulo its
bracket with the ambient Lie algebra. -/
theorem conj_sub_mem_matrixDerivedRadical (hH : IsClosed (H : Set Aˣ))
    (hg : g ∈ H.ambientConnectedComponentOfOne) (hx : x ∈ matrixRadical H) :
    g.val * x * g.inv - x ∈ matrixDerivedRadical H := by
  have hw : ∀ a ∈ H, ∀ y ∈ matrixDerivedRadical H, a.val * y * a.inv ∈ matrixDerivedRadical H :=
    fun _ ha _ hy ↦ conj_mem_matrixDerivedRadical ha hy
  have hle : H.ambientConnectedComponentOfOne ≤
      conjugationKernel H (matrixRadical H) (matrixDerivedRadical H) hw := by
    apply Subgroup.le_of_linearLieSubalgebra_le
      (Subgroup.isClosed_ambientConnectedComponentOfOne hH)
      H.isPreconnected_ambientConnectedComponentOfOne (isClosed_conjugationKernel hH)
    apply le_trans (Subgroup.linearLieSubalgebra_mono H.ambientConnectedComponentOfOne_le)
    exact fun _ hy ↦ mem_linearLieSubalgebra_conjugationKernel hH hy
      fun _ hz ↦ commutator_mem_matrixDerivedRadical hy hz
  exact (mem_conjugationKernel_iff.mp (hle hg)).2 x hx

end Subgroup
