/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.Algebra.Lie.Symplectic.Automorphism.Extremal
import TauCeti.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Conjugation realizes Lie equivalences of symplectic Lie algebras

Over a field of characteristic different from two, a Lie equivalence between the skew-adjoint
endomorphisms of two alternating spaces is induced by a linear similitude if either form is
nondegenerate. When every scalar is a square, the similitude can be chosen to be an isometry.
The spaces can have arbitrary dimension.

For a vector `v`, write `N(v)` for the transvection generator `x ↦ B x v • v`.
Fix a nonzero vector `e`. The Lie equivalence sends `N(e)` to a nonzero multiple of `N(d)`.
The centralizer of `N(e)` is the kernel of evaluation at `e`. Descending along evaluation
therefore gives a linear bijection `A` between the spaces. The double-bracket formula identifies
the images of all `N(v)` with the same scalar multiple of `N(A v)`, first off the orthogonal
hyperplane of `e`, then everywhere by the parallelogram identity. Polarization now identifies
the Lie equivalence with conjugation by `A`, and comparison on generators gives the multiplier.

## References

* J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, the symplectic Lie algebra
  and automorphisms of split semisimple Lie algebras.
-/

public section

namespace LinearMap.BilinForm
open LinearMap (BilinForm)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {B : BilinForm K V} {C : BilinForm K W}

private theorem exists_linearEquiv_eval [NeZero (2 : K)] (hB : B.IsAlt) (hC : C.IsAlt)
    {e : V} {d : W} (he : B.flip e ≠ 0) (hd : C.flip d ≠ 0)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C) {c : K} (hc : c ≠ 0)
    (hED : f (transvectionGenerator hB e) = c • transvectionGenerator hC d) :
    ∃ A : V ≃ₗ[K] W, ∀ X : skewAdjointLieSubalgebra B, A (X.val e) = (f X).val d := by
  let p := (LinearMap.applyₗ e).comp (skewAdjointLieSubalgebra B).incl.toLinearMap
  let q := ((LinearMap.applyₗ d).comp (skewAdjointLieSubalgebra C).incl.toLinearMap).comp
    f.toLinearEquiv.toLinearMap
  have hp_eval (X : skewAdjointLieSubalgebra B) : p X = X.val e := by
    simp only [p, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl]
  have hq_eval (X : skewAdjointLieSubalgebra B) : q X = (f X).val d := by
    simp only [q, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
  have hp : Function.Surjective p := by
    intro v
    obtain ⟨X, hX⟩ := skewAdjointLieSubalgebra_apply_surjective hB he v
    exact ⟨X, (hp_eval X).trans hX⟩
  have hq : Function.Surjective q := by
    intro w
    obtain ⟨X, hX⟩ := (skewAdjointLieSubalgebra_apply_surjective hC hd).comp f.surjective w
    exact ⟨X, (hq_eval X).trans hX⟩
  have hker : ker p = ker q := by
    ext X
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hp_eval, hq_eval]
    rw [← lie_transvectionGenerator_eq_zero_iff hB he,
      ← lie_transvectionGenerator_eq_zero_iff hC hd]
    have hh : f ⁅X, transvectionGenerator hB e⁆ = f 0 ↔ ⁅X, transvectionGenerator hB e⁆ = 0 :=
      f.injective.eq_iff
    simpa only [LieEquiv.map_lie, hED, lie_smul, map_zero, smul_eq_zero, or_iff_right hc]
      using hh.symm
  refine ⟨((p.quotKerEquivOfSurjective hp).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans (q.quotKerEquivOfSurjective hq), fun X ↦ ?_⟩
  rw [← hp_eval, ← hq_eval]
  simp

/-- A linear identity on generators off the hyperplane `B e v = 0` holds on every generator.
The scalar and the linear map on the underlying vector spaces are arbitrary. -/
private theorem map_generator_eq_of_pairing_ne_zero [NeZero (2 : K)] (hB : B.IsAlt) (hC : C.IsAlt)
    {e : V} (he : B e ≠ 0)
    (F : skewAdjointLieSubalgebra B →ₗ[K] skewAdjointLieSubalgebra C)
    (A : V →ₗ[K] W) (c : K)
    (h : ∀ v, B e v ≠ 0 → F (transvectionGenerator hB v) = c • transvectionGenerator hC (A v))
    (v : V) :
    F (transvectionGenerator hB v) = c • transvectionGenerator hC (A v) := by
  by_cases hv : B e v = 0
  · obtain ⟨w, hw⟩ : ∃ w, B e w ≠ 0 := DFunLike.ne_iff.mp he
    have hp := h (v + w) (by simpa only [map_add, hv, zero_add] using hw)
    have hm := h (v - w) (by simpa only [map_sub, hv, zero_sub, neg_ne_zero] using hw)
    have H := congrArg F (transvectionGenerator_add_sub hB v w)
    simp only [map_add, map_smul, hp, hm, h w hw, map_sub] at H
    have hpar := congrArg (c • ·) (transvectionGenerator_add_sub hC (A v) (A w))
    simp only [smul_add, smul_comm c (2 : K)] at hpar
    rw [hpar] at H
    exact (smul_right_injective _ (NeZero.ne (2 : K))) (add_right_cancel H.symm)
  · exact h v hv

private theorem map_generator_off_hyperplane [NeZero (2 : K)] (hB : B.IsAlt) (hC : C.IsAlt)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C)
    (A : V ≃ₗ[K] W) (e : V) (d : W) {c : K}
    (hED : f (transvectionGenerator hB e) = c • transvectionGenerator hC d)
    (hA : ∀ X : skewAdjointLieSubalgebra B,
      A (X.val e) = (f X).val d)
    (hsq : ∀ (a : K) (v : V),
      (f (a • transvectionGenerator hB v)).val * (f (a • transvectionGenerator hB v)).val = 0)
    (v : V) (hv : B e v ≠ 0) :
    f (transvectionGenerator hB v) = c • transvectionGenerator hC (A v) := by
  let a := (B e v)⁻¹
  let X := a • transvectionGenerator hB v
  have hXe : X.val e = v := by
    simpa only [X, a, SetLike.val_smul, coe_transvectionGenerator, LinearMap.smul_apply,
      smulRight_apply, flip_apply] using inv_smul_smul₀ hv v
  have hfd : (f X).val d = A v := by
    rw [← hA, hXe]
  have hs : ⁅X, ⁅X, transvectionGenerator hB e⁆⁆ = (2 : K) • transvectionGenerator hB (X.val e) :=
    lie_lie_transvectionGenerator_of_apply_apply_eq_zero hB X e
      (LinearMap.congr_fun (smul_transvectionGenerator_mul_self hB a v) e)
  have ht : ⁅f X, ⁅f X, transvectionGenerator hC d⁆⁆ =
      (2 : K) • transvectionGenerator hC ((f X).val d) :=
    lie_lie_transvectionGenerator_of_apply_apply_eq_zero hC (f X) d
      (LinearMap.congr_fun (hsq a v) d)
  have h : f ⁅X, ⁅X, transvectionGenerator hB e⁆⁆ =
      f ((2 : K) • transvectionGenerator hB (X.val e)) := congrArg f hs
  simp only [LieEquiv.map_lie, hED, lie_smul, ht, hfd, hXe, map_smul, smul_comm c (2 : K)] at h
  exact (smul_right_injective _ (NeZero.ne (2 : K))) h.symm

private theorem intertwines_of_map_transvectionGenerator [NeZero (2 : K)]
    (hB : B.IsAlt) (hC : C.IsAlt) (hmd : C.Nondegenerate)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C) (A : V ≃ₗ[K] W)
    {c : K} (hc : c ≠ 0)
    (hN : ∀ v, f (transvectionGenerator hB v) = c • transvectionGenerator hC (A v))
    (X : skewAdjointLieSubalgebra B) (v : V) :
    A (X.val v) = (f X).val (A v) := by
  by_cases hz : v = 0
  · simp [hz]
  have hv : A v ≠ 0 := A.map_ne_zero_iff.mpr hz
  apply transvectionPolar_injective
    ((flip_apply_eq_zero_iff_of_separatingRight hmd.2 _).not.mpr hv)
  have hh : ⁅X, transvectionGenerator hB v⁆ = transvectionGenerator hB (v + X.val v) -
      transvectionGenerator hB v - transvectionGenerator hB (X.val v) := by
    apply Subtype.ext
    simpa only [LieSubalgebra.coe_bracket, AddSubgroupClass.coe_sub, coe_transvectionGenerator]
      using (lie_smulRight_flip_eq_transvectionPolar B _ X.property v).trans
        (transvectionPolar_eq_smulRight_flip_sub B v _)
  have h : f ⁅X, transvectionGenerator hB v⁆ =
      f (transvectionGenerator hB _ - transvectionGenerator hB v - transvectionGenerator hB _) :=
    congrArg f hh
  simp only [LieEquiv.map_lie, map_sub, hN, map_add, lie_smul, ← smul_sub] at h
  have hh' := (smul_right_injective _ hc) h
  have he := congrArg (fun Z : skewAdjointLieSubalgebra C ↦ (Z : Module.End K W)) hh'
  simp only [AddSubgroupClass.coe_sub, LieSubalgebra.coe_bracket, coe_transvectionGenerator] at he
  exact (transvectionPolar_eq_smulRight_flip_sub C _ _).trans <|
    he.symm.trans (lie_smulRight_flip_eq_transvectionPolar C _ (f X).property _)

variable [NeZero (2 : K)]

private theorem form_ne_zero_of_lieEquiv [Nontrivial V]
    (hC : C.IsAlt) (hmd : C.Nondegenerate)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C) : B ≠ 0 := by
  rintro rfl
  let I : skewAdjointLieSubalgebra (0 : BilinForm K V) :=
    ⟨1, (mem_skewAdjointSubmodule _).mpr (by intro x y; simp)⟩
  have hcentral (Y : skewAdjointLieSubalgebra (0 : BilinForm K V)) : ⁅I, Y⁆ = 0 :=
    Subtype.ext <| by simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, I]
  have hcentral' (Z : skewAdjointLieSubalgebra C) : ⁅f I, Z⁆ = 0 := by
    obtain ⟨Y, rfl⟩ := f.surjective Z
    exact (f.map_lie I Y).symm.trans ((congrArg f (hcentral Y)).trans f.map_zero)
  have hf : f I = 0 := by
    apply Subtype.ext
    ext w
    by_cases hw : w = 0
    · simp [hw]
    have hcw := (flip_apply_eq_zero_iff_of_separatingRight hmd.2 _).not.mpr hw
    exact (lie_transvectionGenerator_eq_zero_iff hC hcw (f I)).mp
      (hcentral' (transvectionGenerator hC w))
  have hI : I = 0 := (map_eq_zero_iff f f.injective).mp hf
  exact one_ne_zero (congrArg Subtype.val hI : (1 : Module.End K V) = 0)

private theorem exists_similitude_intertwining_of_nontrivial [Nontrivial V]
    (hB : B.IsAlt) (hC : C.IsAlt) (hmd : C.Nondegenerate)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C) :
    ∃ (c : Kˣ) (A : V ≃ₗ[K] W), (∀ x y, B x y = c * C (A x) (A y)) ∧
      ∀ (X : skewAdjointLieSubalgebra B) (v : V), (f X).val (A v) = A (X.val v) := by
  have hne := form_ne_zero_of_lieEquiv hC hmd f
  obtain ⟨e, heB⟩ : ∃ e, B e ≠ 0 := DFunLike.ne_iff.mp hne
  obtain ⟨w, hw⟩ : ∃ w, B e w ≠ 0 := DFunLike.ne_iff.mp heB
  have hef : B.flip e ≠ 0 := DFunLike.ne_iff.mpr ⟨w, by
    simpa only [flip_apply, LinearMap.zero_apply, ← hB.neg_eq e w, neg_ne_zero] using hw⟩
  obtain ⟨c, d, hc, hd, hED⟩ := exists_map_transvectionGenerator_eq_smul hB hC hmd f hef
  have hdf := (flip_apply_eq_zero_iff_of_separatingRight hmd.2 _).not.mpr hd
  obtain ⟨A, hA⟩ := exists_linearEquiv_eval hB hC hef hdf f hc hED
  have hN : ∀ v, f (transvectionGenerator hB v) = c • transvectionGenerator hC (A v) := fun v ↦
    map_generator_eq_of_pairing_ne_zero hB hC heB f.toLinearEquiv.toLinearMap A.toLinearMap c
      (map_generator_off_hyperplane hB hC f A e d hED hA
        (map_smul_transvectionGenerator_mul_self hB hC hmd f)) v
  have hX := intertwines_of_map_transvectionGenerator hB hC hmd f A hc hN
  refine ⟨Units.mk0 c hc, A, ?_, fun X v ↦ (hX X v).symm⟩
  intro x y
  by_cases hy : y = 0
  · simp [hy]
  have h := hX (transvectionGenerator hB y) x
  rw [hN] at h
  simp only [SetLike.val_smul, coe_transvectionGenerator, LinearMap.smul_apply, smulRight_apply,
    flip_apply, map_smul, smul_smul] at h
  exact (smul_left_injective K (A.map_ne_zero_iff.mpr hy)) h

private theorem exists_similitude_of_nondegenerate_target (hB : B.IsAlt)
    (hC : C.IsAlt) (hmd : C.Nondegenerate)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C) :
    ∃ (c : Kˣ) (A : V ≃ₗ[K] W), (∀ x y, B x y = c * C (A x) (A y)) ∧
      ∀ X : skewAdjointLieSubalgebra B, (f X).val = A.lieConj X.val := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have : Subsingleton W := by
      cases subsingleton_or_nontrivial W with
      | inl hu => exact hu
      | inr hu =>
        obtain ⟨d, hd⟩ := exists_ne (0 : W)
        have hdf := (flip_apply_eq_zero_iff_of_separatingRight hmd.2 _).not.mpr hd
        have hs : Function.Surjective (fun X : skewAdjointLieSubalgebra B ↦ (f X).val d) :=
          (skewAdjointLieSubalgebra_apply_surjective hC hdf).comp f.surjective
        exact hs.subsingleton
    refine ⟨1, LinearEquiv.ofSubsingleton (R := K) V W, ?_, fun _ ↦ Subsingleton.elim _ _⟩
    intro x y
    simp [Subsingleton.elim y 0]
  | inr h =>
    obtain ⟨c, A, hc, hA⟩ := exists_similitude_intertwining_of_nontrivial hB hC hmd f
    refine ⟨c, A, hc, fun X ↦ ?_⟩
    ext u
    obtain ⟨v, rfl⟩ := A.surjective u
    simpa [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply] using hA X v

/-- A Lie equivalence between the skew-adjoint Lie algebras of two alternating forms over a
field of characteristic different from two is conjugation by a linear similitude whenever at
least one form is nondegenerate. The other form is then nondegenerate as well. -/
theorem exists_linearEquiv_lieConj_of_skewAdjoint (hB : B.IsAlt) (hC : C.IsAlt)
    (hnd : B.Nondegenerate ∨ C.Nondegenerate)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C) :
    ∃ (c : Kˣ) (A : V ≃ₗ[K] W), (∀ x y, B x y = c * C (A x) (A y)) ∧
      ∀ X : skewAdjointLieSubalgebra B, (f X).val = A.lieConj X.val := by
  rcases hnd with hBnd | hCnd
  · obtain ⟨c, A, hc, hA⟩ := exists_similitude_of_nondegenerate_target hC hB hBnd f.symm
    refine ⟨c⁻¹, A.symm, ?_, fun X ↦ ?_⟩
    · intro x y
      rw [hc, A.apply_symm_apply, A.apply_symm_apply, ← mul_assoc, Units.inv_mul, one_mul]
    · ext u
      apply A.injective
      have h := LinearMap.congr_fun (hA (f X)) (A u)
      simpa only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, f.symm_apply_apply,
        A.symm_apply_apply, LinearEquiv.symm_symm, A.apply_symm_apply] using h.symm
  · exact exists_similitude_of_nondegenerate_target hB hC hCnd f

/-- If every scalar is a square, a symplectic Lie equivalence is conjugation by an isometry. -/
theorem exists_isometryEquiv_lieConj_of_skewAdjoint (hsq : ∀ a : K, IsSquare a)
    (hB : B.IsAlt) (hC : C.IsAlt) (hnd : B.Nondegenerate ∨ C.Nondegenerate)
    (f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra C) :
    ∃ h : B.IsometryEquiv C, ∀ X : skewAdjointLieSubalgebra B,
      (f X).val = h.toLinearEquiv.lieConj X.val := by
  obtain ⟨c, A, hc, hA⟩ := exists_linearEquiv_lieConj_of_skewAdjoint hB hC hnd f
  obtain ⟨b, hb⟩ := hsq (c : K)
  have hne : b ≠ 0 := by
    rintro rfl
    simp at hb
  let S := A.trans (LinearEquiv.smulOfNeZero K W b hne)
  have hS (v : V) : S v = b • A v := by
    simp only [S, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply]
  have hisom (x y) : C (S x) (S y) = B x y := by
    rw [hS, hS, hc, hb]
    simp [mul_assoc]
  refine ⟨⟨S, hisom⟩, fun X ↦ ?_⟩
  ext u
  obtain ⟨v, rfl⟩ := S.surjective u
  simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  rw [hS, hS, map_smul, hA]
  simp [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply]

end LinearMap.BilinForm
