/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.RootSpace
public import TauCeti.Algebra.Lie.KacMoody.CartanInjective
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealRoot
public import TauCeti.Algebra.Lie.InnerAutomorphism

/-!
# Weyl symmetry of Kac–Moody root spaces

The locally nilpotent adjoint actions of the Chevalley generators exponentiate to
`exp (ad eᵢ) exp (ad (-fᵢ)) exp (ad eᵢ)`. This automorphism acts on the **whole** Cartan
realization by the simple coreflection, including the degree directions in affine type.
Consequently it carries the root space of `α` onto that of `sᵢ α`.

This extends the construction of `TauCeti.IsSerreSystem.weylAut` in
`TauCeti.Algebra.Lie.Presentation.Serre.Reflection` from the derived presentation to the full
realization. In particular, the weights used here are functionals on the full realization,
not just their values on simple coroots, which need not distinguish affine roots.

We prove Weyl invariance of root multiplicities, multiplicity one for real roots, and
vanishing of the root spaces of higher multiples of real roots, and Weyl stability of the
imaginary roots. No choice of a lift of an arbitrary Weyl element is asserted to be canonical
or multiplicative.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§3.5–3.8 and Propositions 5.1–5.2.
-/

public section

open LieAlgebra

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)

/-- Rational scalar restriction for exponentiating the locally nilpotent adjoint actions. -/
noncomputable local instance : LieAlgebra ℚ (PresentedLieAlgebra R) := ratLieAlgebra K _

omit [CharZero K] in
private theorem locallyNilpotent_positive (i : I) (y : PresentedLieAlgebra R) :
    ∃ n, (ad K _ (positiveGenerator R i) ^ n) y = 0 :=
  (LieSubalgebra.mem_engel_iff K _ _).1
    (engel_positiveGenerator_eq_top R i ▸ LieSubalgebra.mem_top y)

omit [CharZero K] in
private theorem locallyNilpotent_neg_negative (i : I) (y : PresentedLieAlgebra R) :
    ∃ n, (ad K _ (-negativeGenerator R i) ^ n) y = 0 := by
  have h : LieSubalgebra.engel K (-negativeGenerator R i) = ⊤ := by
    rw [LieSubalgebra.engel_neg, engel_negativeGenerator_eq_top]
  exact (LieSubalgebra.mem_engel_iff K _ _).1 (h ▸ LieSubalgebra.mem_top y)

/-- Kac's simple Weyl automorphism of the algebra on the full realization. -/
noncomputable def weylAut (i : I) : PresentedLieAlgebra R ≃ₗ⁅K⁆ PresentedLieAlgebra R :=
  (expAd _ (locallyNilpotent_positive R i)).trans
    ((expAd _ (locallyNilpotent_neg_negative R i)).trans
      (expAd _ (locallyNilpotent_positive R i)))

/-- The simple Weyl automorphism is the threefold exponential in the standard normalization. -/
private theorem weylAut_apply (i : I) (y : PresentedLieAlgebra R) :
    weylAut R i y = expAd _ (locallyNilpotent_positive R i)
      (expAd _ (locallyNilpotent_neg_negative R i)
        (expAd _ (locallyNilpotent_positive R i) y)) := (rfl)

private theorem exp_positive_cartan (i : I) (x : H) :
    expAd _ (locallyNilpotent_positive R i) (cartanElement R x) =
      cartanElement R x - R.root i x • positiveGenerator R i := by
  have h : ⁅positiveGenerator R i, cartanElement R x⁆ =
      -(R.root i x • positiveGenerator R i) := by
    rw [← lie_skew, lie_cartanElement_positiveGenerator]
  rw [expAd_apply_of_lie_lie_eq_zero _ (by simp [h]), h, sub_eq_add_neg]

private theorem exp_neg_negative_cartan (i : I) (x : H) :
    expAd _ (locallyNilpotent_neg_negative R i) (cartanElement R x) =
      cartanElement R x - R.root i x • negativeGenerator R i := by
  have h : ⁅-negativeGenerator R i, cartanElement R x⁆ =
      -(R.root i x • negativeGenerator R i) := by
    rw [neg_lie, lie_skew, lie_cartanElement_negativeGenerator]
  rw [expAd_apply_of_lie_lie_eq_zero _ (by simp [h]), h, sub_eq_add_neg]

variable (hdiag : ∀ i, A i i = 2)

include hdiag in
private theorem exp_neg_negative_positive (i : I) :
    expAd _ (locallyNilpotent_neg_negative R i) (positiveGenerator R i) =
      positiveGenerator R i + cartanElement R (R.coroot i) - negativeGenerator R i := by
  have h₁ : ⁅-negativeGenerator R i, positiveGenerator R i⁆ =
      cartanElement R (R.coroot i) := by
    rw [neg_lie, lie_skew, lie_positiveGenerator_negativeGenerator_self]
  have h₂ : ⁅-negativeGenerator R i, cartanElement R (R.coroot i)⁆ =
      -((2 : K) • negativeGenerator R i) := by
    rw [neg_lie, lie_skew, lie_cartanElement_negativeGenerator, R.root_coroot,
      Matrix.map_apply, hdiag]
    norm_num
  rw [expAd_apply_of_lie_lie_lie_eq_zero _ (by simp [h₁, h₂]), h₁, h₂]
  -- The rational scalar in the exponential agrees with the scalar from the coefficient field.
  rw [show (2 : K) • negativeGenerator R i = (2 : ℚ) • negativeGenerator R i by
    simp [two_smul]]
  simp only [smul_neg, smul_smul]
  norm_num
  module

/-- The simple Weyl automorphism acts on every Cartan element by coreflection. -/
@[simp] theorem weylAut_cartanElement (i : I) (x : H) :
    weylAut R i (cartanElement R x) =
      cartanElement R (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x) := by
  rw [weylAut_apply, exp_positive_cartan, map_sub, map_smul,
    exp_neg_negative_cartan, exp_neg_negative_positive R hdiag]
  simp only [map_sub, map_add, map_smul, exp_positive_cartan, expAd_apply_self,
    R.root_coroot, Matrix.map_apply, hdiag, Int.cast_ofNat,
    R.simpleCoreflection_apply]
  module

/-- The inverse Weyl automorphism has the same action on the Cartan realization. -/
@[simp] theorem weylAut_symm_cartanElement (i : I) (x : H) :
    (weylAut R i).symm (cartanElement R x) =
      cartanElement R (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x) := by
  rw [LieEquiv.symm_apply_eq, weylAut_cartanElement R hdiag]
  simp [← mul_apply_eq_comp]

/-- The Weyl automorphism carries a root vector to the reflected root space. -/
theorem weylAut_mem_rootSpace (i : I) {α : Module.Dual K H} {y : PresentedLieAlgebra R}
    (hy : y ∈ rootSpace R α) :
    weylAut R i y ∈ rootSpace R
      (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α) := by
  apply (mem_rootSpace_iff R).2
  intro x
  have h := congrArg (weylAut R i)
    ((mem_rootSpace_iff R).1 hy
      (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x))
  simpa [LieEquiv.map_lie, map_smul, weylAut_cartanElement R hdiag,
    ← mul_apply_eq_comp, R.simpleCoreflection_mul_self,
    R.simpleReflection_apply_apply] using h

/-- The simple Weyl automorphism maps each root space onto its reflection. -/
@[simp] theorem map_weylAut_rootSpace (i : I) (α : Module.Dual K H) :
    (rootSpace R α).map (weylAut R i).toLinearMap =
      rootSpace R (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact weylAut_mem_rootSpace R hdiag i hy
  · intro y hy
    refine ⟨(weylAut R i).symm y, ?_, by simp⟩
    apply (mem_rootSpace_iff R).2
    intro x
    apply (weylAut R i).injective
    simp only [LieHom.map_lie, map_smul, LieEquiv.coe_coe]
    simp only [weylAut_cartanElement R hdiag, LieEquiv.apply_symm_apply]
    rw [(mem_rootSpace_iff R).1 hy,
      R.simpleReflection_apply_simpleCoreflection]

/-- Simple reflections preserve root multiplicities, without any finite-dimensionality assumption
on the Cartan realization. -/
theorem finrank_rootSpace_simpleReflection (i : I) (α : Module.Dual K H) :
    Module.finrank K
      (rootSpace R (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α)) =
        Module.finrank K (rootSpace R α) := by
  rw [← map_weylAut_rootSpace R hdiag]
  exact LinearEquiv.finrank_map_eq (weylAut R i).toLinearEquiv _

/-- Weyl group elements preserve all root multiplicities. -/
theorem finrank_rootSpace_weyl_smul
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (α : Module.Dual K H) :
    Module.finrank K (rootSpace R (w • α)) = Module.finrank K (rootSpace R α) := by
  induction w using R.weylGroup_induction (CartanRealization.diag_map_intCast hdiag)
      generalizing α with
  | one => rw [one_smul]
  | simple i =>
    rw [R.weylSimple_smul, ← R.simpleReflection_apply
      (CartanRealization.diag_map_intCast hdiag)]
    exact finrank_rootSpace_simpleReflection R hdiag i α
  | mul u v hu hv => rw [mul_smul, hu, hv]

/-- The vanishing of a root space is Weyl invariant, also at the zero weight. -/
@[simp] theorem rootSpace_weyl_smul_eq_bot_iff
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (α : Module.Dual K H) :
    rootSpace R (w • α) = ⊥ ↔ rootSpace R α = ⊥ := by
  induction w using R.weylGroup_induction (CartanRealization.diag_map_intCast hdiag)
      generalizing α with
  | one => rw [one_smul]
  | simple i =>
    rw [R.weylSimple_smul, ← R.simpleReflection_apply
      (CartanRealization.diag_map_intCast hdiag), ← map_weylAut_rootSpace R hdiag]
    exact Submodule.map_eq_bot_iff (e := (weylAut R i).toLinearEquiv)
  | mul u v hu hv => rw [mul_smul, hu, hv]

variable (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 → A j i = 0)

include hneg hzero in
/-- Every real root has a one-dimensional root space in the full Kac–Moody algebra. -/
theorem finrank_rootSpace_of_mem_realRoots {α : Module.Dual K H}
    (hα : α ∈ R.realRoots (CartanRealization.diag_map_intCast hdiag)) :
    Module.finrank K (rootSpace R α) = 1 := by
  obtain ⟨w, i, rfl⟩ := (R.mem_realRoots_iff).1 hα
  rw [finrank_rootSpace_weyl_smul R hdiag]
  exact finrank_rootSpace_root (cartanElement_injective hdiag hneg hzero) i

/-- No positive integer multiple of a real root of order at least two is a root. -/
theorem rootSpace_nsmul_eq_bot_of_mem_realRoots {α : Module.Dual K H}
    (hα : α ∈ R.realRoots (CartanRealization.diag_map_intCast hdiag))
    {n : ℕ} (hn : 2 ≤ n) : rootSpace R (n • α) = ⊥ := by
  obtain ⟨w, i, rfl⟩ := (R.mem_realRoots_iff).1 hα
  rw [← smul_comm w n, rootSpace_weyl_smul_eq_bot_iff R hdiag]
  exact rootSpace_nsmul_root_eq_bot R i hn

/-- The root space of a nonzero integer multiple of a real root vanishes unless the
integer is `1` or `-1`. The nonzero condition excludes the Cartan weight space. -/
theorem rootSpace_zsmul_eq_bot_of_mem_realRoots {α : Module.Dual K H}
    (hα : α ∈ R.realRoots (CartanRealization.diag_map_intCast hdiag))
    {n : ℤ} (hn₀ : n ≠ 0) (hn₁ : n ≠ 1) (hn₂ : n ≠ -1) :
    rootSpace R (n • α) = ⊥ := by
  cases n with
  | ofNat n =>
    have h0 : n ≠ 0 := by rintro rfl; exact hn₀ rfl
    have h1 : n ≠ 1 := by rintro rfl; exact hn₁ rfl
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using
      rootSpace_nsmul_eq_bot_of_mem_realRoots R hdiag hα (show 2 ≤ n by omega)
  | negSucc n =>
    have hneg := (R.neg_mem_realRoots_iff
      (CartanRealization.diag_map_intCast hdiag)).2 hα
    simp only [Int.negSucc_eq] at hn₂
    simpa only [Int.negSucc_eq, ← Nat.cast_add_one, neg_smul, natCast_zsmul, smul_neg] using
      rootSpace_nsmul_eq_bot_of_mem_realRoots R hdiag hneg (show 2 ≤ n + 1 by omega)

/-- The imaginary roots are the nonzero weights with nonzero root space which are not real
roots. Their multiplicities are the dimensions of these root spaces, with no restriction to one. -/
def imaginaryRoots : Set (Module.Dual K H) :=
  {α | α ≠ 0 ∧ rootSpace R α ≠ ⊥ ∧
    α ∉ R.realRoots (CartanRealization.diag_map_intCast hdiag)}

omit [CharZero K] in
/-- Membership in the set of imaginary roots, in terms of the actual root space. -/
theorem mem_imaginaryRoots_iff {α : Module.Dual K H} :
    α ∈ imaginaryRoots R hdiag ↔ α ≠ 0 ∧ rootSpace R α ≠ ⊥ ∧
      α ∉ R.realRoots (CartanRealization.diag_map_intCast hdiag) := Iff.rfl

/-- The imaginary roots are Weyl stable (Kac, Proposition 5.2). -/
@[simp] theorem weyl_smul_mem_imaginaryRoots_iff
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (α : Module.Dual K H) :
    w • α ∈ imaginaryRoots R hdiag ↔ α ∈ imaginaryRoots R hdiag := by
  simp only [mem_imaginaryRoots_iff, ne_eq, rootSpace_weyl_smul_eq_bot_iff R hdiag,
    R.smul_mem_realRoots_iff, smul_eq_zero_iff_eq]

end TauCeti.KacMoody
