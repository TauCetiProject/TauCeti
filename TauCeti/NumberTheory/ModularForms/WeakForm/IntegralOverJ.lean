/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.Analysis.Meromorphic.BivariatePolynomial
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Weak forms of weight zero are integral over `ℂ[j]`

A holomorphic function on the upper half-plane is a weak form of weight `0` on some finite-index
subgroup of `SL₂(ℤ)` exactly when it is a root of a monic polynomial over `ℂ[j]`.

If `f` is a weak form on a finite-index subgroup, it has finitely many translates under `SL₂(ℤ)`,
and `∏ (Y - g)`, over the translates `g` of `f`, has `SL₂(ℤ)`-invariant coefficients, which are
polynomials in `j` (`TauCeti.IsWeakForm.exists_monic_map_aeval_j_eq_prod`). Conversely, a monic
polynomial `P (j, Y)` has finitely many holomorphic roots, which `SL₂(ℤ)` permutes, so each is
invariant under a subgroup of finite index, and it grows no faster at the cusps than the
coefficients (`TauCeti.exists_isWeakForm_of_evalEval_j_eq_zero`). No congruence subgroup enters:
this is a way to produce weak forms on noncongruence subgroups.

## Main results

* `TauCeti.isWeakForm_j`: the modular invariant is a weak form of weight `0` on `SL₂(ℤ)`.
* `TauCeti.IsWeakForm.exists_monic_map_aeval_j_eq_prod`: a weak form of weight `0` is one of the
  roots of a monic polynomial over `ℂ[j]` that is a product of linear factors `Y - g` with `g`
  holomorphic.
* `TauCeti.finite_setOf_mdifferentiable_evalEval_j_eq_zero`: a nonzero polynomial over `ℂ[j]` has
  finitely many holomorphic roots.
* `TauCeti.exists_isWeakForm_of_evalEval_j_eq_zero`: a holomorphic root of a monic polynomial over
  `ℂ[j]` is a weak form of weight `0` on a finite-index subgroup.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §2.1 and §6.1.
-/

public section

open Asymptotics Filter Function Polynomial Topology UpperHalfPlane
open TauCeti.ModularForm (j j_mdifferentiable)
open scoped Manifold MatrixGroups ModularForm Polynomial.Bivariate

namespace TauCeti

variable {Γ : Subgroup SL(2, ℤ)} {f g : ℍ → ℂ}

/-- The modular invariant `j` is a weak form of weight `0` on `SL₂(ℤ)`. -/
theorem isWeakForm_j : IsWeakForm ⊤ 0 j :=
  isWeakForm_iff_meromorphicAt_cuspFunction.mpr ⟨j_mdifferentiable,
    fun γ _ ↦ by rw [ModularForm.SL_slash_zero]; exact funext (ModularForm.j_smul_SL2Z γ),
    fun γ ↦ ⟨1, one_pos, by
    rw [ModularForm.SL_slash_zero, funext (ModularForm.j_smul_SL2Z γ)]
    simpa using ⟨ModularForm.periodic_j_comp_ofComplex, ModularForm.meromorphicAt_cuspFunction_j⟩⟩⟩

/-- **Weight-zero weak forms are integral over `ℂ[j]`.** A weak form `f` of weight `0` on a
finite-index subgroup is a root of a monic polynomial over `ℂ[j]`, which is the product of `Y - g`
over a finite set of holomorphic functions `g`. -/
theorem IsWeakForm.exists_monic_map_aeval_j_eq_prod [Γ.FiniteIndex] (hf : IsWeakForm Γ 0 f) :
    ∃ (S : Finset (ℍ → ℂ)) (P : ℂ[X][Y]), f ∈ S ∧ (∀ g ∈ S, MDiff g) ∧ P.Monic ∧
      P.map (Polynomial.aeval j).toRingHom = ∏ g ∈ S, (X - C g) := by
  classical
  let S := (SlashAction.finite_range_slash_iff.mpr ⟨Γ, inferInstance, hf.slash_eq⟩).toFinset
  have hS {g : ℍ → ℂ} : g ∈ S ↔ ∃ γ : SL(2, ℤ), f ∣[(0 : ℤ)] γ = g := by simp [S]
  -- the translates are weak forms on the normal core of `Γ`
  let W : Subring (ℍ → ℂ) :=
    { carrier := {g | IsWeakForm Γ.normalCore 0 g}
      mul_mem' := fun ha hb ↦ by simpa using ha.mul hb
      one_mem' := isWeakForm_const 1
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := isWeakForm_zero
      neg_mem' := fun ha ↦ ha.neg }
  have hSW : ∀ g ∈ S, g ∈ W := fun g hg ↦ by
    obtain ⟨γ, rfl⟩ := hS.mp hg
    exact (hf.mono Γ.normalCore_le).slash_of_normal γ
  set Q : (ℍ → ℂ)[X] := ∏ g ∈ S, (X - C g) with hQ
  have hQW (i : ℕ) : IsWeakForm Γ.normalCore 0 (Q.coeff i) := by
    have hlift : Q ∈ liftsRing W.subtype := prod_mem fun g hg ↦
      sub_mem ((lifts_iff_liftsRing _ _).mp (X_mem_lifts _))
        ((lifts_iff_liftsRing _ _).mp (C_mem_lifts W.subtype ⟨g, hSW g hg⟩))
    obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hlift) i
    exact ha ▸ a.property
  -- translation by `SL₂(ℤ)` permutes them, so the coefficients of `Q` have level one
  have hinv (γ : SL(2, ℤ)) (i : ℕ) : Q.coeff i ∣[(0 : ℤ)] γ = Q.coeff i := by
    let κ : (ℍ → ℂ) →+* (ℍ → ℂ) := RingHom.pi fun τ ↦ Pi.evalRingHom (fun _ ↦ ℂ) (γ • τ)
    have hκ (g : ℍ → ℂ) : κ g = g ∣[(0 : ℤ)] γ := (ModularForm.SL_slash_zero g γ).symm
    have hκinj : Injective κ := fun g g' h ↦ by
      simpa [hκ, ← SlashAction.slash_mul] using congrArg (· ∣[(0 : ℤ)] γ⁻¹) h
    have hκS : S.image κ = S := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun g hg ↦ ?_)
        (Finset.card_image_of_injective _ hκinj).ge
      obtain ⟨δ, rfl⟩ := hS.mp hg
      exact hS.mpr ⟨δ * γ, by rw [hκ, SlashAction.slash_mul]⟩
    have : Q.map κ = Q := by
      conv_rhs => rw [hQ, ← hκS, Finset.prod_image hκinj.injOn]
      simp [hQ, Polynomial.map_prod]
    rw [← hκ, ← coeff_map, this]
  -- hence they are polynomials in `j`
  have hj (i : ℕ) : Q.coeff i ∈ Set.range (Polynomial.aeval j : ℂ[X] →ₐ[ℂ] ℍ → ℂ).toRingHom := by
    have hT : IsWeakForm ⊤ 0 (Q.coeff i) := (hQW i).of_slash_eq fun γ _ ↦ hinv γ i
    obtain ⟨P, hP⟩ := ModularForm.exists_aeval_j_eq (R := ℂ) hT.mdifferentiable
      (fun γ τ ↦ by simpa using hT.apply_smul (Subgroup.mem_top γ) τ)
      (hT.meromorphicAt_cuspFunction (by
        exact_mod_cast hT.periodic_of_strictLevel_dvd (n := 1) (by simp))) (by simp)
    exact ⟨P, funext fun τ ↦ (congrFun (aeval_pi_apply j P) τ).trans (hP τ)⟩
  obtain ⟨P, hPQ, -, hP⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr hj) (monic_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C g)
  exact ⟨S, P, hS.mpr ⟨1, SlashAction.slash_one _ _⟩, fun g hg ↦ (hSW g hg).mdifferentiable, hP,
    hPQ⟩

/-- A nonzero polynomial over `ℂ[j]` has finitely many roots among the holomorphic functions on the
upper half-plane. -/
theorem finite_setOf_mdifferentiable_evalEval_j_eq_zero {P : ℂ[X][Y]} (hP : P ≠ 0) :
    {g : ℍ → ℂ | MDiff g ∧ ∀ τ, P.evalEval (j τ) (g τ) = 0}.Finite := by
  classical
  have hm {f : ℍ → ℂ} (hf : MDiff f) : MeromorphicAt (f ∘ ofComplex) UpperHalfPlane.I :=
    (UpperHalfPlane.analyticAt_comp_ofComplex hf UpperHalfPlane.I.im_pos).meromorphicAt
  let F (f : ℍ → ℂ) : meromorphicGerms ℂ UpperHalfPlane.I :=
    if hf : MDiff f then meromorphicGerms.mk _ (hm hf) else 0
  have hF {f : ℍ → ℂ} (hf : MDiff f) : F f = meromorphicGerms.mk _ (hm hf) := dite_eq_left hf
  -- a holomorphic function is determined by its germ at `i`
  have hinj {f f' : ℍ → ℂ} (hf : MDiff f) (hf' : MDiff f')
      (h : (f ∘ ofComplex : ℂ → ℂ) =ᶠ[𝓝[≠] ↑UpperHalfPlane.I] f' ∘ ofComplex) : f = f' := by
    refine UpperHalfPlane.eq_of_frequently_eq (τ := UpperHalfPlane.I)
      (fun _ hz ↦ UpperHalfPlane.analyticAt_comp_ofComplex hf hz)
      (fun _ hz ↦ UpperHalfPlane.analyticAt_comp_ofComplex hf' hz) (Eventually.frequently ?_)
    filter_upwards [(continuous_coe.continuousAt.tendsto_nhdsNE coe_injective).eventually h] with τ
      hτ using by simpa using hτ
  -- so the germ of `j` is transcendental, as `j` is
  have hj : Injective (aeval (F j) : ℂ[X] →ₐ[ℂ] _) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp ↦
      ModularForm.aeval_j_injective (R := ℂ) (algebraMap ℂ ℂ).injective (funext fun τ ↦ ?_)
    have h : aevalAeval (F j) (F j) (C p) = 0 := by rw [aevalAeval_C, hp]
    rw [hF j_mdifferentiable, meromorphicGerms.aevalAeval_mk_eq_zero_iff] at h
    have h0 := hinj (isWeakForm_j.aeval p).mdifferentiable (isWeakForm_zero (Γ := ⊤) (k := 0)
      ).mdifferentiable (h.mono fun w hw ↦ by simpa [evalEval_C, coe_aeval_eq_eval] using hw)
    simpa [coe_aeval_eq_eval] using congrFun h0 τ
  -- and the germ of a holomorphic root is one of the finitely many roots of `P (j, Y)`
  refine Set.Finite.of_finite_image (f := F) ((Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff hj).mpr hP)).subset ?_) ?_
  · rintro _ ⟨f, ⟨hf, hPf⟩, rfl⟩
    rw [Set.mem_ofPred_eq, IsRoot, eval_map, ← aevalAeval_eq_eval₂, hF hf, hF j_mdifferentiable,
      meromorphicGerms.aevalAeval_mk_eq_zero_iff]
    exact .of_forall fun w ↦ hPf _
  · intro f hf f' hf' h
    rw [hF hf.1, hF hf'.1, meromorphicGerms.mk_eq_mk_iff] at h
    exact hinj hf.1 hf'.1 h

/-- **Holomorphic functions integral over `ℂ[j]` are weak forms of weight zero.** A holomorphic
function `g` on the upper half-plane that is a root of a monic polynomial over `ℂ[j]` is a weak form
of weight `0` on a finite-index subgroup of `SL₂(ℤ)`. -/
theorem exists_isWeakForm_of_evalEval_j_eq_zero {P : ℂ[X][Y]} (hP : P.Monic) (hg : MDiff g)
    (h : ∀ τ, P.evalEval (j τ) (g τ) = 0) :
    ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ IsWeakForm Γ 0 g := by
  have hslash (γ : SL(2, ℤ)) : MDiff (g ∣[(0 : ℤ)] γ) ∧
      ∀ τ, P.evalEval (j τ) ((g ∣[(0 : ℤ)] γ) τ) = 0 := by
    refine ⟨by rw [ModularForm.SL_slash]; exact hg.slash 0 _, fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_zero, ← ModularForm.j_smul_SL2Z γ τ]
    exact h _
  obtain ⟨Γ, hΓ, hgΓ⟩ := SlashAction.finite_range_slash_iff.mp
    ((finite_setOf_mdifferentiable_evalEval_j_eq_zero hP.ne_zero).subset
      (Set.range_subset_iff.mpr hslash))
  refine ⟨Γ, hΓ, hg, hgΓ, fun γ ↦ ?_⟩
  -- the coefficients of `P (j, Y)` grow at most exponentially, hence so do its roots
  choose C hC using fun i ↦ (isWeakForm_j.aeval (P.coeff i)).exists_isBigO_exp 1
  obtain ⟨M, hM⟩ := (insert 0 ((Finset.range P.natDegree).image C)).exists_le
  have hsum : (fun τ : ℍ ↦ ∑ i ∈ Finset.range P.natDegree, ‖(P.coeff i).eval (j τ)‖ + 1)
      =O[atImInfty] fun τ ↦ Real.exp (M * τ.im) := by
    refine .add (.fun_sum fun i hi ↦ ?_) ?_
    · have := UpperHalfPlane.isBigO_exp_mul_im_of_le
        (hM _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C hi))) (hC i)
      rw [SlashAction.slash_one] at this
      refine (this.congr_left fun τ ↦ ?_).norm_left
      exact (congrFun (aeval_pi_apply j _) τ).trans (by rw [coe_aeval_eq_eval])
    · refine .of_bound 1 (.of_forall fun τ ↦ ?_)
      rw [one_mul, norm_one, Real.norm_eq_abs, Real.abs_exp, Real.one_le_exp_iff]
      exact mul_nonneg (hM _ (Finset.mem_insert_self _ _)) τ.im_pos.le
  refine ⟨M, .trans (.of_bound 1 (.of_forall fun τ ↦ ?_)) hsum⟩
  have hroot : (P.map (evalRingHom (j τ))).IsRoot ((g ∣[(0 : ℤ)] γ) τ) := by
    rw [IsRoot, map_evalRingHom_eval]
    exact (hslash γ).2 τ
  rw [one_mul]
  refine (hroot.norm_lt_add_one (hP.map _) (B := ∑ i ∈ Finset.range P.natDegree,
    ‖(P.coeff i).eval (j τ)‖) fun i hi ↦ ?_).le.trans (le_abs_self _)
  rw [coeff_map]
  exact Finset.single_le_sum (f := fun i ↦ ‖(P.coeff i).eval (j τ)‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (by rwa [hP.natDegree_map] at hi))

end TauCeti
