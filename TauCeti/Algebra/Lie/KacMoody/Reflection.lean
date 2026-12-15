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
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.Algebra.Lie.Weights.Eigenvector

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
private theorem locallyNilpotent_negative (i : I) (y : PresentedLieAlgebra R) :
    ∃ n, (ad K _ (negativeGenerator R i) ^ n) y = 0 :=
  (LieSubalgebra.mem_engel_iff K _ _).1
    (engel_negativeGenerator_eq_top R i ▸ LieSubalgebra.mem_top y)

/-- Kac's simple Weyl automorphism `exp (ad eᵢ) exp (ad (-fᵢ)) exp (ad eᵢ)` of the algebra on the
full realization. It is the composite of `TauCeti.weylAut`, but is defined without the `sl₂`
triple, whose coroot need not be nonzero for a general realization. -/
noncomputable def weylAut (i : I) : PresentedLieAlgebra R ≃ₗ⁅K⁆ PresentedLieAlgebra R :=
  (expAd _ (locallyNilpotent_positive R i)).trans
    ((expAd (-negativeGenerator R i) fun y ↦
        (locallyNilpotent_negative R i y).imp fun _ ↦ ad_neg_pow_apply_eq_zero_iff.mpr).trans
      (expAd _ (locallyNilpotent_positive R i)))

/-- Whenever the generators form an `sl₂` triple, Kac's simple Weyl automorphism is the Weyl
automorphism `TauCeti.weylAut` of that triple, so the `sl₂` API applies to it. -/
theorem weylAut_eq_weylAut (i : I) {h : PresentedLieAlgebra R}
    (t : IsSl2Triple h (positiveGenerator R i) (negativeGenerator R i))
    (he : ∀ y, ∃ n, (ad K _ (positiveGenerator R i) ^ n) y = 0)
    (hf : ∀ y, ∃ n, (ad K _ (negativeGenerator R i) ^ n) y = 0) :
    weylAut R i = TauCeti.weylAut t he hf :=
  LieEquiv.ext fun y => by
    rw [TauCeti.weylAut_apply, weylAut, LieEquiv.trans_apply, LieEquiv.trans_apply]

variable (hdiag : ∀ i, A i i = 2)

/-- The simple Weyl automorphism acts on every Cartan element by coreflection. -/
@[simp] theorem weylAut_cartanElement (i : I) (x : H) :
    weylAut R i (cartanElement R x) =
      cartanElement R (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x) := by
  have h2 : R.root i (R.coroot i) = 2 := by
    rw [R.root_coroot, Matrix.map_apply, hdiag, Int.cast_ofNat]
  rw [R.simpleCoreflection_apply, map_sub, map_smul]
  by_cases h0 : cartanElement R (R.coroot i) = 0
  · -- A vanishing coroot kills both generators, so the automorphism is the identity.
    have he : positiveGenerator R i = 0 := by
      have h := lie_cartanElement_positiveGenerator R (R.coroot i) i
      rw [h0, zero_lie, h2] at h
      exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero
    have hf : negativeGenerator R i = 0 := by
      have h := lie_cartanElement_negativeGenerator R (R.coroot i) i
      rw [h0, zero_lie, h2, zero_eq_neg] at h
      exact (smul_eq_zero.1 h).resolve_left two_ne_zero
    rw [h0, smul_zero, sub_zero, weylAut, LieEquiv.trans_apply, LieEquiv.trans_apply,
      expAd_apply_of_lie_eq_zero _ (by simp only [he, zero_lie]),
      expAd_apply_of_lie_eq_zero _ (by simp only [hf, neg_zero, zero_lie]),
      expAd_apply_of_lie_eq_zero _ (by simp only [he, zero_lie])]
  · let t : IsSl2Triple (cartanElement R (R.coroot i)) (positiveGenerator R i)
        (negativeGenerator R i) :=
      { h_ne_zero := h0
        lie_e_f := lie_positiveGenerator_negativeGenerator_self R i
        lie_h_e_nsmul := by rw [lie_cartanElement_positiveGenerator, h2, two_smul, two_nsmul]
        lie_h_f_nsmul := by
          rw [lie_cartanElement_negativeGenerator, h2, two_smul, two_nsmul, neg_add] }
    rw [weylAut_eq_weylAut R i t (locallyNilpotent_positive R i) (locallyNilpotent_negative R i)]
    exact TauCeti.weylAut_apply_of_lie_eq_smul _ _ t (lie_cartanElement_positiveGenerator R x i)
      (lie_cartanElement_negativeGenerator R x i)

/-- The inverse Weyl automorphism has the same action on the Cartan realization. -/
@[simp] theorem weylAut_symm_cartanElement (i : I) (x : H) :
    (weylAut R i).symm (cartanElement R x) =
      cartanElement R (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x) := by
  rw [LieEquiv.symm_apply_eq, weylAut_cartanElement R hdiag,
    R.simpleCoreflection_simpleCoreflection]

omit [CharZero K] in
/-- An automorphism whose inverse acts on the Cartan realization by the simple coreflection
carries the root space of `α` into that of its simple reflection. -/
private theorem apply_mem_rootSpace_of_symm_cartanElement (i : I)
    (τ : PresentedLieAlgebra R ≃ₗ⁅K⁆ PresentedLieAlgebra R)
    (hτ : ∀ x, τ.symm (cartanElement R x) =
      cartanElement R (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x))
    {α : Module.Dual K H} {y : PresentedLieAlgebra R} (hy : y ∈ rootSpace R α) :
    τ y ∈ rootSpace R (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α) := by
  have h := τ.apply_mem_iInf_eigenspace_of_symm_apply (H := cartanElement R) (i := R.coroot i)
    (CM := Matrix.of fun x _ => R.root i x) (χ := ⇑α)
    (fun x => by rw [hτ, R.simpleCoreflection_apply, map_sub, map_smul, Matrix.of_apply])
    (by rwa [← rootSpace_def])
  -- The reflected eigenvalue family is `α ∘ sᵢ^∨`, which is `sᵢ α` evaluated pointwise.
  have hχ : (⇑α - α (R.coroot i) • (Matrix.of fun x _ => R.root i x).col (R.coroot i)) =
      ⇑(R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α) := by
    ext x
    rw [R.simpleReflection_apply_apply, R.simpleCoreflection_apply, map_sub, map_smul,
      Pi.sub_apply, Pi.smul_apply, Matrix.col_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul,
      mul_comm]
  rwa [rootSpace_def, ← hχ]

/-- The Weyl automorphism carries a root vector to the reflected root space. -/
theorem weylAut_mem_rootSpace (i : I) {α : Module.Dual K H} {y : PresentedLieAlgebra R}
    (hy : y ∈ rootSpace R α) :
    weylAut R i y ∈ rootSpace R
      (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α) :=
  apply_mem_rootSpace_of_symm_cartanElement R hdiag i _ (weylAut_symm_cartanElement R hdiag i) hy

/-- The inverse Weyl automorphism carries a root vector to the reflected root space. -/
theorem weylAut_symm_mem_rootSpace (i : I) {α : Module.Dual K H} {y : PresentedLieAlgebra R}
    (hy : y ∈ rootSpace R α) :
    (weylAut R i).symm y ∈ rootSpace R
      (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α) :=
  apply_mem_rootSpace_of_symm_cartanElement R hdiag i _
    (fun x => by rw [LieEquiv.symm_symm, weylAut_cartanElement R hdiag]) hy

/-- The simple Weyl automorphism maps each root space onto its reflection. -/
@[simp] theorem map_weylAut_rootSpace (i : I) (α : Module.Dual K H) :
    (rootSpace R α).map (weylAut R i).toLinearMap =
      rootSpace R (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α) := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact weylAut_mem_rootSpace R hdiag i hy
  · have hy' := weylAut_symm_mem_rootSpace R hdiag i hy
    rw [R.simpleReflection_simpleReflection] at hy'
    exact ⟨_, hy', by simp⟩

/-- Simple reflections preserve root multiplicities, without any finite-dimensionality assumption
on the Cartan realization. -/
@[simp] theorem finrank_rootSpace_simpleReflection (i : I) (α : Module.Dual K H) :
    Module.finrank K
      (rootSpace R (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i α)) =
        Module.finrank K (rootSpace R α) := by
  rw [← map_weylAut_rootSpace R hdiag]
  exact LinearEquiv.finrank_map_eq (weylAut R i).toLinearEquiv _

/-- Every Weyl group element is realized by an automorphism of the algebra carrying each root
space onto the root space of the transformed weight. -/
theorem exists_lieEquiv_map_rootSpace_smul
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) :
    ∃ e : PresentedLieAlgebra R ≃ₗ⁅K⁆ PresentedLieAlgebra R,
      ∀ α, (rootSpace R α).map e.toLinearMap = rootSpace R (w • α) := by
  induction w using R.weylGroup_induction (CartanRealization.diag_map_intCast hdiag) with
  | one =>
    refine ⟨LieEquiv.refl, fun α => ?_⟩
    have hid : (LieEquiv.refl : PresentedLieAlgebra R ≃ₗ⁅K⁆ _).toLinearMap = LinearMap.id :=
      LinearMap.ext fun _ => LieEquiv.refl_apply _
    rw [one_smul, hid, Submodule.map_id]
  | simple i =>
    refine ⟨weylAut R i, fun α => ?_⟩
    rw [R.weylSimple_smul, ← R.simpleReflection_apply
      (CartanRealization.diag_map_intCast hdiag), map_weylAut_rootSpace R hdiag]
  | mul u v hu hv =>
    obtain ⟨eu, hu⟩ := hu
    obtain ⟨ev, hv⟩ := hv
    refine ⟨ev.trans eu, fun α => ?_⟩
    have hcomp : (ev.trans eu).toLinearMap = eu.toLinearMap ∘ₗ ev.toLinearMap :=
      LinearMap.ext fun y => LieEquiv.trans_apply ev eu y
    rw [mul_smul, ← hu, ← hv, hcomp, Submodule.map_comp]

/-- Weyl group elements preserve all root multiplicities. -/
@[simp] theorem finrank_rootSpace_smul
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (α : Module.Dual K H) :
    Module.finrank K (rootSpace R (w • α)) = Module.finrank K (rootSpace R α) := by
  obtain ⟨e, he⟩ := exists_lieEquiv_map_rootSpace_smul R hdiag w
  rw [← he]
  exact LinearEquiv.finrank_map_eq e.toLinearEquiv _

/-- The vanishing of a root space is Weyl invariant, also at the zero weight. -/
@[simp] theorem rootSpace_smul_eq_bot_iff
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (α : Module.Dual K H) :
    rootSpace R (w • α) = ⊥ ↔ rootSpace R α = ⊥ := by
  obtain ⟨e, he⟩ := exists_lieEquiv_map_rootSpace_smul R hdiag w
  rw [← he]
  exact Submodule.map_eq_bot_iff (e := e.toLinearEquiv)

/-- Every real root has a one-dimensional root space in the full Kac–Moody algebra, whenever
the Cartan realization embeds (for instance for a generalized Cartan matrix, by
`TauCeti.KacMoody.cartanElement_injective`). -/
theorem finrank_rootSpace_of_mem_realRoots (hinj : Function.Injective (cartanElement R))
    {α : Module.Dual K H}
    (hα : α ∈ R.realRoots (CartanRealization.diag_map_intCast hdiag)) :
    Module.finrank K (rootSpace R α) = 1 := by
  obtain ⟨w, i, rfl⟩ := (R.mem_realRoots_iff).1 hα
  rw [finrank_rootSpace_smul R hdiag]
  exact finrank_rootSpace_root hinj i

/-- No positive integer multiple of a real root of order at least two is a root. -/
theorem rootSpace_nsmul_eq_bot_of_mem_realRoots {α : Module.Dual K H}
    (hα : α ∈ R.realRoots (CartanRealization.diag_map_intCast hdiag))
    {n : ℕ} (hn : 2 ≤ n) : rootSpace R (n • α) = ⊥ := by
  obtain ⟨w, i, rfl⟩ := (R.mem_realRoots_iff).1 hα
  rw [← smul_comm w n, rootSpace_smul_eq_bot_iff R hdiag]
  exact rootSpace_nsmul_root_eq_bot R i hn

/-- The root space of a nonzero integer multiple of a real root vanishes unless the
integer is `1` or `-1`. The nonzero condition excludes the Cartan weight space. -/
theorem rootSpace_zsmul_eq_bot_of_mem_realRoots {α : Module.Dual K H}
    (hα : α ∈ R.realRoots (CartanRealization.diag_map_intCast hdiag))
    {n : ℤ} (hn₀ : n ≠ 0) (hn₁ : n ≠ 1) (hn₂ : n ≠ -1) :
    rootSpace R (n • α) = ⊥ := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa only [natCast_zsmul] using
      rootSpace_nsmul_eq_bot_of_mem_realRoots R hdiag hα (show 2 ≤ m by omega)
  · have hα' := (R.neg_mem_realRoots_iff (CartanRealization.diag_map_intCast hdiag)).2 hα
    simpa only [neg_smul, natCast_zsmul, smul_neg] using
      rootSpace_nsmul_eq_bot_of_mem_realRoots R hdiag hα' (show 2 ≤ m by omega)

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
@[simp] theorem smul_mem_imaginaryRoots_iff
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (α : Module.Dual K H) :
    w • α ∈ imaginaryRoots R hdiag ↔ α ∈ imaginaryRoots R hdiag := by
  simp only [mem_imaginaryRoots_iff, ne_eq, rootSpace_smul_eq_bot_iff R hdiag,
    R.smul_mem_realRoots_iff, smul_eq_zero_iff_eq]

end TauCeti.KacMoody
