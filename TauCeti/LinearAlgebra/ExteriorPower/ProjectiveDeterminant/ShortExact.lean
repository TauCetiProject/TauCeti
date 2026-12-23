/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.BaseChange
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

/-!
# Determinants of short exact sequences of finite projective modules

Let `0 → M → N → P → 0` be a short exact sequence of modules over a commutative ring `R`, with
maps `f : M → N` and `q : N → P`, where `M` and `P` are finite projective of possibly varying
rank. Then `N` is finite projective, and this file constructs the canonical isomorphism of
determinant lines

`det M ⊗ det P ≃ det N`, `a ⊗ b ↦ f(a) ∧ y`,

where `det` is `TauCeti.projectiveDeterminant`, `f(a)` is the image of `a` in the exterior algebra
of `N`, and `y` is any lift of `b` to the exterior algebra of `N`
(`TauCeti.projectiveDeterminantShortExactEquiv`). The factor of the submodule comes first.

The product `f(a) ∧ y` depends only on the image of `y` in the exterior algebra of `P`: over the
locus where `M` has rank `n`, the element `a` lies in `⋀ⁿ M`, and `f(a) ∧ y ∧ f(m)` is, up to sign,
`f(a ∧ m) ∧ y`, which vanishes as `⋀ⁿ⁺¹ M = 0` there. The isomorphism is therefore independent of
the splitting `N ≃ M × P` used to construct it from the direct sum
`TauCeti.projectiveDeterminantProdEquiv`. For the same reason it is natural in the sequence and
compatible with base change.

Over modules of constant ranks `n` and `r` the formula is that of
`TauCeti.exteriorPower.shortExactEquivOfProjective`, whose ranks are part of the data. Here no rank
appears, so the isomorphism can be iterated along a filtration.

## Main definitions

* `TauCeti.projectiveDeterminantShortExactEquiv`: the isomorphism `det M ⊗ det P ≃ det N`.
* `TauCeti.projectiveDeterminantEquivOfSubsingleton`: the determinant of the zero module is `R`.

## Main results

* `TauCeti.map_mul_eq_of_map_eq`: for `a ∈ det M`, the product `f(a) ∧ y` depends only on the image
  of `y` in the exterior algebra of `P`.
* `TauCeti.coe_projectiveDeterminantShortExactEquiv_tmul`: the formula `a ⊗ q(y) ↦ f(a) ∧ y`.
* `TauCeti.projectiveDeterminantCongr_shortExactEquiv`: naturality for isomorphisms of short exact
  sequences.
* `TauCeti.projectiveDeterminantShortExactEquiv_baseChange`: compatibility with base change.

## References

* F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves I:
  Preliminaries on "det" and "Div"*, Math. Scand. 39 (1976), Chapter I.
* The Stacks Project, Tag 0FJB (the determinant of an extension).
-/

public section

open scoped TensorProduct

open Module

namespace TauCeti

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-! ### Products with an element of the determinant -/

/-- An element of the determinant of `M` is killed by the product with every vector of `M`: over
the locus where `M` has rank `n`, the product lies in `⋀ⁿ⁺¹ M = 0`. -/
theorem mul_ι_eq_zero_of_mem_projectiveDeterminant {a : ExteriorAlgebra R M}
    (ha : a ∈ projectiveDeterminant R M) (m : M) : a * ExteriorAlgebra.ι R m = 0 := by
  rw [← sum_rankIdempotent_smul (P := M)
    (finite_range_rankAtStalk (R := R) (P := M)).coe_toFinset.superset (a * _)]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have h := SetLike.mul_mem_graded (mem_projectiveDeterminant_iff.1 ha n)
    (ExteriorAlgebra.ι_mem_exteriorPower_one m)
  -- `eₙ • (a ∧ m)` lies in `⋀ⁿ⁺¹ M`, whose piece at the rank `n` vanishes.
  rw [← (isIdempotentElem_rankIdempotent (R := R) (P := M) n).eq, mul_smul, ← smul_mul_assoc]
  exact rankIdempotent_smul_eq_zero_of_lt n.lt_succ_self h

/-- For `a ∈ det M`, the product `f(a) ∧ y ∧ f(m)` vanishes for all `y` and `m`. -/
private theorem map_mul_mul_ι_eq_zero (f : M →ₗ[R] N) {a : ExteriorAlgebra R M}
    (ha : a ∈ projectiveDeterminant R M) (y : ExteriorAlgebra R N) (m : M) :
    ExteriorAlgebra.map f a * y * ExteriorAlgebra.ι R (f m) = 0 := by
  induction y using CliffordAlgebra.right_induction with
  | algebraMap r =>
    rw [← Algebra.commutes, mul_assoc, ← ExteriorAlgebra.map_apply_ι, ← map_mul,
      mul_ι_eq_zero_of_mem_projectiveDeterminant ha, map_zero, mul_zero]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
  | mul_ι n x hx =>
    -- Move the vector `f m` to the left of the last factor `n` of `y`.
    have h : ExteriorAlgebra.ι R n * ExteriorAlgebra.ι R (f m) =
        -(ExteriorAlgebra.ι R (f m) * ExteriorAlgebra.ι R n) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap n (f m))
    rw [← mul_assoc, mul_assoc, h, mul_neg, ← mul_assoc, hx, zero_mul, neg_zero]

variable {f : M →ₗ[R] N} {q : N →ₗ[R] P}

/-- **Independence of the lift.** If `M → N → P → 0` is exact and `a ∈ det M`, the product
`f(a) ∧ y` depends only on the image of `y` in the exterior algebra of `P`. -/
theorem map_mul_eq_of_map_eq (he : Function.Exact f q) (hq : Function.Surjective q)
    {a : ExteriorAlgebra R M} (ha : a ∈ projectiveDeterminant R M) {y y' : ExteriorAlgebra R N}
    (h : ExteriorAlgebra.map q y = ExteriorAlgebra.map q y') :
    ExteriorAlgebra.map f a * y = ExteriorAlgebra.map f a * y' := by
  -- The elements `y` with `f(a) ∧ x ∧ y ∧ z = 0` for all `x` and `z` form a two-sided ideal `J`.
  let J : Ideal (ExteriorAlgebra R N) :=
    { carrier := {y | ∀ x z, ExteriorAlgebra.map f a * x * y * z = 0}
      add_mem' := fun hy hy' x z ↦ by rw [mul_add, add_mul, hy, hy', add_zero]
      zero_mem' := fun x z ↦ by rw [mul_zero, zero_mul]
      smul_mem' := fun c y hy x z ↦ by
        rw [smul_eq_mul, ← mul_assoc, mul_assoc _ x c]
        exact hy _ _ }
  have : J.IsTwoSided := ⟨fun b hy x z ↦ by
    rw [← mul_assoc, mul_assoc _ b z]
    exact hy _ _⟩
  -- It contains the vectors of `f(M) = ker q`, so `Λ N → Λ N ⧸ J` factors through `Λ P`.
  let g : N →ₗ[R] ExteriorAlgebra R N ⧸ J :=
    (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ ExteriorAlgebra.ι R
  have hg : LinearMap.ker q ≤ LinearMap.ker g := by
    intro n hn
    obtain ⟨m, rfl⟩ := (he n).1 hn
    exact Ideal.Quotient.eq_zero_iff_mem.2 fun x z ↦ by
      rw [map_mul_mul_ι_eq_zero f ha, zero_mul]
  let g' : P →ₗ[R] ExteriorAlgebra R N ⧸ J :=
    (LinearMap.ker q).liftQ g hg ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hg' (n : N) : g' (q n) = Ideal.Quotient.mkₐ R J (ExteriorAlgebra.ι R n) := by
    have hn : (q.quotKerEquivOfSurjective hq).symm (q n) = Submodule.Quotient.mk n := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    simp [g', g, hn]
  let l : ExteriorAlgebra R P →ₐ[R] ExteriorAlgebra R N ⧸ J :=
    ExteriorAlgebra.lift R ⟨g', fun p ↦ by
      obtain ⟨n, rfl⟩ := hq p
      rw [hg', ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]⟩
  have hl : l.comp (ExteriorAlgebra.map q) = Ideal.Quotient.mkₐ R J :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun n ↦ by simp [l, hg'])
  have hJ : y - y' ∈ J := by
    rw [← Ideal.Quotient.eq]
    simpa [h] using (DFunLike.congr_fun hl y).symm.trans
      ((congrArg l h).trans (DFunLike.congr_fun hl y'))
  simpa [mul_sub, sub_eq_zero] using hJ 1 1

/-! ### The determinant of a short exact sequence -/

section ShortExact

variable [Module.Finite R P] [Module.Projective R P] [Module.Finite R N] [Module.Projective R N]
  (hf : Function.Injective f) (he : Function.Exact f q) (hq : Function.Surjective q)

/-- A splitting `N ≃ M × P` of a short exact sequence with projective quotient `P`. -/
private noncomputable def splitting :
    {e : N ≃ₗ[R] M × P // f = e.symm ∘ₗ LinearMap.inl R M P ∧ q = LinearMap.snd R M P ∘ₗ e} :=
  he.splitSurjectiveEquiv hf
    ⟨_, (q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)).choose_spec⟩

/-- **The determinant of a short exact sequence** `0 → M → N → P → 0` of finite projective modules:
the isomorphism `det M ⊗ det P ≃ det N` sending `a ⊗ b` to `f(a) ∧ y`, for any lift `y` of `b` to
the exterior algebra of `N` (`TauCeti.coe_projectiveDeterminantShortExactEquiv_tmul`). -/
noncomputable def projectiveDeterminantShortExactEquiv :
    projectiveDeterminant R M ⊗[R] projectiveDeterminant R P ≃ₗ[R] projectiveDeterminant R N :=
  projectiveDeterminantProdEquiv R M P ≪≫ₗ
    (splitting hf he hq).val.symm.projectiveDeterminantCongr

/-- The determinant isomorphism of a short exact sequence sends `a ⊗ b` to `f(a) ∧ y`, for every
lift `y` of `b` to the exterior algebra of `N`. -/
theorem coe_projectiveDeterminantShortExactEquiv_tmul (a : projectiveDeterminant R M)
    (b : projectiveDeterminant R P) {y : ExteriorAlgebra R N} (hy : ExteriorAlgebra.map q y = b) :
    (projectiveDeterminantShortExactEquiv hf he hq (a ⊗ₜ b) : ExteriorAlgebra R N) =
      ExteriorAlgebra.map f a * y := by
  rw [projectiveDeterminantShortExactEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_projectiveDeterminantCongr_apply, coe_projectiveDeterminantProdEquiv_tmul,
    map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map]
  generalize splitting hf he hq = s
  obtain ⟨e, hfe, hqe⟩ := s
  dsimp only
  rw [← hfe]
  refine map_mul_eq_of_map_eq he hq a.property ?_
  -- The inclusion of `P` given by the splitting is a section of `q`.
  have hs : q ∘ₗ (e.symm.toLinearMap ∘ₗ LinearMap.inr R M P) = LinearMap.id := by
    ext x
    simp [hqe]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hs, ExteriorAlgebra.map_id,
    AlgHom.id_apply, hy]

/-- **Naturality of the determinant of a short exact sequence** for isomorphisms of short exact
sequences. -/
theorem projectiveDeterminantCongr_shortExactEquiv {M' N' P' : Type*} [AddCommGroup M']
    [Module R M'] [Module.Finite R M'] [Module.Projective R M'] [AddCommGroup N'] [Module R N']
    [Module.Finite R N'] [Module.Projective R N'] [AddCommGroup P'] [Module R P']
    [Module.Finite R P'] [Module.Projective R P'] {f' : M' →ₗ[R] N'} {q' : N' →ₗ[R] P'}
    (hf' : Function.Injective f') (he' : Function.Exact f' q') (hq' : Function.Surjective q')
    (α : M ≃ₗ[R] M') (β : N ≃ₗ[R] N') (γ : P ≃ₗ[R] P') (hα : β.toLinearMap ∘ₗ f = f' ∘ₗ α)
    (hγ : q' ∘ₗ β = γ.toLinearMap ∘ₗ q)
    (t : projectiveDeterminant R M ⊗[R] projectiveDeterminant R P) :
    β.projectiveDeterminantCongr (projectiveDeterminantShortExactEquiv hf he hq t) =
      projectiveDeterminantShortExactEquiv hf' he' hq'
        (TensorProduct.congr α.projectiveDeterminantCongr γ.projectiveDeterminantCongr t) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul a b =>
    obtain ⟨y, hy⟩ := ExteriorAlgebra.map_surjective_iff.2 hq (b : ExteriorAlgebra R P)
    have hy' : ExteriorAlgebra.map q' (ExteriorAlgebra.map β.toLinearMap y) =
        (γ.projectiveDeterminantCongr b : ExteriorAlgebra R P') := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hγ, ← ExteriorAlgebra.map_comp_map,
        AlgHom.comp_apply, hy, LinearEquiv.coe_projectiveDeterminantCongr_apply]
    refine Subtype.ext ?_
    rw [TensorProduct.congr_tmul, coe_projectiveDeterminantShortExactEquiv_tmul hf' he' hq' _ _ hy',
      LinearEquiv.coe_projectiveDeterminantCongr_apply,
      coe_projectiveDeterminantShortExactEquiv_tmul hf he hq _ _ hy, map_mul,
      LinearEquiv.coe_projectiveDeterminantCongr_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, hα]

/-- **Base change of the determinant of a short exact sequence** along an `R`-algebra `A`: under
the identifications `A ⊗ det X ≃ det (A ⊗ X)`, the determinant isomorphism of the base-changed
sequence is the base change of the determinant isomorphism. -/
theorem projectiveDeterminantShortExactEquiv_baseChange (A : Type*) [CommRing A] [Algebra R A]
    (hf' : Function.Injective (f.baseChange A))
    (he' : Function.Exact (f.baseChange A) (q.baseChange A))
    (hq' : Function.Surjective (q.baseChange A)) (a : projectiveDeterminant R M)
    (b : projectiveDeterminant R P) :
    projectiveDeterminantShortExactEquiv hf' he' hq'
        (projectiveDeterminantBaseChangeEquiv R M A (1 ⊗ₜ a) ⊗ₜ
          projectiveDeterminantBaseChangeEquiv R P A (1 ⊗ₜ b)) =
      projectiveDeterminantBaseChangeEquiv R N A
        (1 ⊗ₜ projectiveDeterminantShortExactEquiv hf he hq (a ⊗ₜ b)) := by
  obtain ⟨y, hy⟩ := ExteriorAlgebra.map_surjective_iff.2 hq (b : ExteriorAlgebra R P)
  have hy' : ExteriorAlgebra.map (q.baseChange A) (ExteriorAlgebra.baseChangeEquiv R N A (1 ⊗ₜ y)) =
      (projectiveDeterminantBaseChangeEquiv R P A (1 ⊗ₜ b) : ExteriorAlgebra A (A ⊗[R] P)) := by
    simp [ExteriorAlgebra.map_baseChange_baseChangeEquiv, hy]
  refine Subtype.ext ?_
  rw [coe_projectiveDeterminantShortExactEquiv_tmul hf' he' hq' _ _ hy',
    coe_projectiveDeterminantBaseChangeEquiv_tmul, coe_projectiveDeterminantBaseChangeEquiv_tmul,
    coe_projectiveDeterminantShortExactEquiv_tmul hf he hq _ _ hy,
    ExteriorAlgebra.map_baseChange_baseChangeEquiv, ← map_mul]
  simp

end ShortExact

/-! ### The determinant of the zero module -/

section Subsingleton

variable (R M) in
/-- The determinant of the zero module is the unit line `R`. -/
noncomputable def projectiveDeterminantEquivOfSubsingleton [Subsingleton M] :
    projectiveDeterminant R M ≃ₗ[R] R :=
  LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank (r := 0) fun p ↦
    congrFun rankAtStalk_eq_zero_of_subsingleton p) ≪≫ₗ exteriorPower.zeroEquiv R M

/-- Under `TauCeti.projectiveDeterminantEquivOfSubsingleton`, the scalar `r` corresponds to the
constant `r` of the exterior algebra. -/
@[simp]
theorem coe_projectiveDeterminantEquivOfSubsingleton_symm_apply [Subsingleton M] (r : R) :
    ((projectiveDeterminantEquivOfSubsingleton R M).symm r : ExteriorAlgebra R M) =
      algebraMap R _ r := by
  have h : (exteriorPower.zeroEquiv R M).symm r = r • exteriorPower.ιMulti R 0 Fin.elim0 := by
    rw [LinearEquiv.symm_apply_eq, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  simp [projectiveDeterminantEquivOfSubsingleton, h, Algebra.algebraMap_eq_smul_one]

end Subsingleton

end TauCeti
