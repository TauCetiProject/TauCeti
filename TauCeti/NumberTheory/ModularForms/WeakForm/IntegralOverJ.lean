/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.Analysis.Meromorphic.BivariatePolynomial
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.LaurentSeries.CoeffSubfield
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Integrality of weak forms of weight zero over `ℂ[j]` and `ℤ[j]`

A holomorphic function on the upper half-plane is a weak form of weight `0` on some finite-index
subgroup of `SL₂(ℤ)` exactly when it is a root of a monic polynomial over `ℂ[j]`.

If `f` is a weak form on a finite-index subgroup, it has finitely many translates under `SL₂(ℤ)`,
and `∏ (Y - g)`, over the translates `g` of `f`, has `SL₂(ℤ)`-invariant coefficients, which are
polynomials in `j` (`TauCeti.IsWeakForm.exists_monic_map_aeval_j_eq_prod`). Conversely, a monic
polynomial `P (j, Y)` has finitely many holomorphic roots, which `SL₂(ℤ)` permutes, so each is
invariant under a subgroup of finite index, and it grows no faster at the cusps than the
coefficients (`TauCeti.exists_isWeakForm_of_evalEval_j_eq_zero`). No congruence subgroup enters:
this is a way to produce weak forms on noncongruence subgroups.

The same product gives the integral `q`-expansion principle in every level. If at every cusp the
Laurent expansion of `f` in `exp (2 π i τ / N)`, for `N` the strict level of `Γ`, has
coefficients integral over a ring `R`, then so do the expansions of the coefficients of
`∏ (Y - g)`, first at period `N` and hence at period `1`. By the principle in level one
(`TauCeti.ModularForm.exists_aeval_j_eq`) these coefficients are polynomials in `j` with such
coefficients, so `f` is integral over `R` whenever `j` is, for instance over `ℤ[j]` when the
coefficients are algebraic integers
(`TauCeti.IsWeakForm.isIntegral_of_isIntegral_laurentQExpansion_coeff`). The same holds for the
values: `f(τ)` is integral over `R` whenever `j(τ)` is
(`TauCeti.IsWeakForm.isIntegral_apply_of_isIntegral_laurentQExpansion_coeff`), so at an imaginary
quadratic point, where `j(τ)` is an algebraic integer, `f(τ)` is one too when the coefficients
are. This is the integrality
of values at CM points that congruences modulo primes above `p` there start from; the Siegel
functions are one instance (`TauCeti.ModularForm.isIntegral_siegelFunction_div`).

## Main results

* `TauCeti.IsWeakForm.exists_monic_map_aeval_j_eq_prod`: for a weak form `f` of weight `0`, the
  product of `Y - g` over the translates `g` of `f` under `SL₂(ℤ)` is a monic polynomial over
  `ℂ[j]`.
* `TauCeti.finite_setOf_mdifferentiable_evalEval_j_eq_zero`: a nonzero polynomial over `ℂ[j]` has
  finitely many holomorphic roots.
* `TauCeti.exists_isWeakForm_of_evalEval_j_eq_zero`: a holomorphic root of a monic polynomial over
  `ℂ[j]` is a weak form of weight `0` on a finite-index subgroup.
* `TauCeti.IsWeakForm.isIntegral_of_isIntegral_laurentQExpansion_coeff`: a weak form of weight
  `0` whose Laurent expansions at all cusps have coefficients integral over `R` is integral over
  `R` when `j` is, such as over `ℤ[j]` for algebraic integer coefficients.
* `TauCeti.IsWeakForm.isIntegral_apply_of_isIntegral_laurentQExpansion_coeff`: its value at `τ`
  is integral over `R` when `j(τ)` is.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §2.1 and §6.1.
-/

public section

open Asymptotics Filter Function Polynomial Topology UpperHalfPlane
open TauCeti.ModularForm (isWeakForm_j j j_mdifferentiable)
open scoped Manifold MatrixGroups ModularForm Polynomial.Bivariate

namespace TauCeti

variable {Γ : Subgroup SL(2, ℤ)} {f g : ℍ → ℂ}

/-- If every root `r i` lies in a subring `W`, so does every coefficient of `∏ (X - C (r i))`. -/
private theorem coeff_prod_X_sub_C_mem {ι A : Type*} [CommRing A] (W : Subring A) {s : Finset ι}
    {r : ι → A} (h : ∀ i ∈ s, r i ∈ W) (k : ℕ) : (∏ i ∈ s, (X - C (r i))).coeff k ∈ W := by
  have hlift : (∏ i ∈ s, (X - C (r i))) ∈ liftsRing W.subtype := prod_mem fun i hi ↦
    sub_mem ((lifts_iff_liftsRing _ _).mp (X_mem_lifts _))
      ((lifts_iff_liftsRing _ _).mp (C_mem_lifts W.subtype ⟨_, h i hi⟩))
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hlift) k
  rw [← ha]
  exact a.property

/-- **Weight-zero weak forms are integral over `ℂ[j]`.** A weak form `f` of weight `0` on a
finite-index subgroup `Γ` is a root of a monic polynomial over `ℂ[j]`, the product of `Y - g` over
the finitely many translates `g` of `f` under `SL₂(ℤ)`. They are weak forms on the normal core of
`Γ`. -/
theorem IsWeakForm.exists_monic_map_aeval_j_eq_prod [Γ.FiniteIndex] (hf : IsWeakForm Γ 0 f) :
    ∃ (S : Finset (ℍ → ℂ)) (P : ℂ[X][Y]), (∀ g, g ∈ S ↔ ∃ γ : SL(2, ℤ), f ∣[(0 : ℤ)] γ = g) ∧
      (∀ g ∈ S, IsWeakForm Γ.normalCore 0 g) ∧ P.Monic ∧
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
  have hW {g : ℍ → ℂ} : g ∈ W ↔ IsWeakForm Γ.normalCore 0 g := Iff.rfl
  have hSW : ∀ g ∈ S, g ∈ W := fun g hg ↦ by
    obtain ⟨γ, rfl⟩ := hS.mp hg
    exact hW.mpr <| (hf.mono Γ.normalCore_le).slash_of_normal γ
  set Q : (ℍ → ℂ)[X] := ∏ g ∈ S, (X - C g) with hQ
  have hQW (i : ℕ) : IsWeakForm Γ.normalCore 0 (Q.coeff i) :=
    hW.mp (coeff_prod_X_sub_C_mem W (r := fun g ↦ g) hSW i)
  -- translation by `SL₂(ℤ)` permutes them, so the coefficients of `Q` have level one
  have hinv (γ : SL(2, ℤ)) (i : ℕ) : Q.coeff i ∣[(0 : ℤ)] γ = Q.coeff i := by
    let κ : (ℍ → ℂ) →+* (ℍ → ℂ) := RingHom.pi fun τ ↦ Pi.evalRingHom (fun _ ↦ ℂ) (γ • τ)
    have hκ (g : ℍ → ℂ) : κ g = g ∣[(0 : ℤ)] γ := by ext; simp [κ, ModularForm.SL_slash_zero]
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
    exact ⟨P, funext fun τ ↦ by simp [hP]⟩
  obtain ⟨P, hPQ, -, hP⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr hj) (monic_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C g)
  exact ⟨S, P, fun _ ↦ hS, fun g hg ↦ hW.mp (hSW g hg), hP, hPQ⟩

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

/-! ### Integral `q`-expansions -/

/-- The polynomial `∏ (Y - g)` over the translates `g` of a weak form `f` of weight `0` whose
Laurent expansions at all cusps have coefficients in a subring `W` of `ℂ` is a polynomial over the
ring of polynomials in `j` with coefficients in `W`. Its coefficients are weak forms of level one,
whose Laurent expansions at the strict level of `Γ`, and hence at period `1`, are polynomial
expressions in those of the translates. -/
private theorem IsWeakForm.exists_mem_forall_coeff_prod_eq_aeval_j [Γ.FiniteIndex]
    (hf : IsWeakForm Γ 0 f) (W : Subring ℂ)
    (hcoeff : ∀ (g : SL(2, ℤ)) (n : ℤ),
      (UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[(0 : ℤ)] g)).coeff n ∈ W) :
    ∃ S : Finset (ℍ → ℂ), f ∈ S ∧ ∀ i, ∃ P : W[X],
      (∏ g ∈ S, (X - C g)).coeff i = Polynomial.aeval j (P.map (algebraMap W ℂ)) := by
  classical
  obtain ⟨S, P, hS, -, -, hP⟩ := hf.exists_monic_map_aeval_j_eq_prod
  set T := TauCeti.LaurentSeries.coeffSubring W
  have hmer (g : ℍ → ℂ) (hg : g ∈ S) : MeromorphicAt (cuspFunction Γ.strictLevel g) 0 := by
    obtain ⟨γ, rfl⟩ := (hS g).mp hg
    exact hf.meromorphicAt_cuspFunction_slash γ
  have hT (g : ℍ → ℂ) (hg : g ∈ S) : UpperHalfPlane.laurentQExpansion Γ.strictLevel g ∈ T := by
    obtain ⟨γ, rfl⟩ := (hS g).mp hg
    exact TauCeti.LaurentSeries.mem_coeffSubring.mpr (hcoeff γ)
  refine ⟨S, (hS f).mpr ⟨1, SlashAction.slash_one _ _⟩, fun i ↦ ?_⟩
  set F := (∏ g ∈ S, (X - C g)).coeff i with hFdef
  have hlev : IsWeakForm ⊤ 0 F := by
    rw [hFdef, ← hP, coeff_map]
    exact isWeakForm_j.aeval _
  have hper : Periodic (F ∘ ofComplex) 1 := by
    exact_mod_cast hlev.periodic_of_strictLevel_dvd (n := 1) (by simp)
  have hmer1 : MeromorphicAt (cuspFunction 1 F) 0 := hlev.meromorphicAt_cuspFunction hper
  -- at the strict level of `Γ`, the expansion of `F` has algebraic integer coefficients
  have hN : UpperHalfPlane.laurentQExpansion Γ.strictLevel F ∈ T := by
    have hF : F = fun τ ↦ (∏ g ∈ S, (X - C (g τ))).coeff i := by
      funext τ
      rw [← Pi.evalRingHom_apply (fun _ : ℍ ↦ ℂ) τ F, ← coeff_map, Polynomial.map_prod]
      simp
    rw [hF, UpperHalfPlane.laurentQExpansion_coeff_prod_X_sub_C hmer]
    exact coeff_prod_X_sub_C_mem T hT i
  -- and so does its expansion at period `1`, of which it is a refinement
  set d : ℕ+ := ⟨Γ.strictLevel, Γ.strictLevel_pos⟩
  have hexp := UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer1 d
  rw [show ((d : ℕ) : ℝ) * 1 = Γ.strictLevel by simp [d]] at hexp
  rw [hexp, TauCeti.LaurentSeries.expand_mem_coeffSubring_iff] at hN
  obtain ⟨P', hP'⟩ := ModularForm.exists_aeval_j_eq (R := W)
    hlev.mdifferentiable (fun γ τ ↦ by simpa using hlev.apply_smul (Subgroup.mem_top γ) τ)
    hmer1 fun n _ ↦ ⟨⟨_, TauCeti.LaurentSeries.mem_coeffSubring.mp hN n⟩, rfl⟩
  refine ⟨P', funext fun τ ↦ ?_⟩
  rw [← hP', aeval_pi_apply₂, aeval_map_algebraMap]

/-- The common form of the two integrality statements below: for a `ℂ`-algebra `A` and a
`ℂ`-algebra map `ψ` out of the functions on the upper half-plane, such as the identity or
evaluation at a point, if the expansion coefficients of `f` at all cusps become integral over `R`
in `A` and `ψ j` is integral over `R`, so is `ψ f`. Indeed `ψ f` is a root of `∏ (Y - ψ g)` over
the translates `g` of `f`, whose coefficients are the values under `ψ` of polynomials in `j` with
such coefficients. -/
private theorem IsWeakForm.isIntegral_map_of_isIntegral_laurentQExpansion_coeff [Γ.FiniteIndex]
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℂ A] (hf : IsWeakForm Γ 0 f)
    (hcoeff : ∀ (g : SL(2, ℤ)) (n : ℤ), IsIntegral R (algebraMap ℂ A
      ((UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[(0 : ℤ)] g)).coeff n)))
    (ψ : (ℍ → ℂ) →ₐ[ℂ] A) (hj : IsIntegral R (ψ j)) : IsIntegral R (ψ f) := by
  classical
  obtain ⟨S, hfS, hQj⟩ := hf.exists_mem_forall_coeff_prod_eq_aeval_j
    ((integralClosure R A).toSubring.comap (algebraMap ℂ A)) fun g n ↦
      Subring.mem_comap.mpr (Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff R A).mpr
        (hcoeff g n)))
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (ψ f) 0]
    exact isIntegral_zero
  have hQm : (∏ g ∈ S, (X - C g)).Monic := monic_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C g
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff
    (p := (∏ g ∈ S, (X - C g)).map (ψ : (ℍ → ℂ) →+* A)) (hQm.map _) ?_ ?_ fun i ↦ ?_
  · rw [hQm.natDegree_map, natDegree_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C g]
    simpa using Finset.card_ne_zero.mpr ⟨f, hfS⟩
  · have h := eval₂_at_apply (p := ∏ g ∈ S, (X - C g)) (ψ : (ℍ → ℂ) →+* A) f
    rw [RingHom.coe_coe] at h
    rw [eval_map, h, eval_prod, Finset.prod_eq_zero hfS (by simp), map_zero]
    exact isIntegral_zero
  · obtain ⟨P, hP⟩ := hQj i
    rw [coeff_map, hP, RingHom.coe_coe, ← aeval_algHom_apply]
    exact hj.aeval fun k ↦ by
      rw [coeff_map]
      exact (mem_integralClosure_iff R A).mp (Subalgebra.mem_toSubring.mp
        (Subring.mem_comap.mp (P.coeff k).property))

/-- **The integral `q`-expansion principle for weak forms of weight zero.** Let `f` be a weak
form of weight `0` on a finite-index subgroup `Γ`, such that at every cusp its Laurent expansion
in `exp (2 π i τ / N)`, `N` the strict level of `Γ`, has coefficients integral over a coefficient
ring `R`, as constant functions: for every `g ∈ SL₂(ℤ)` the expansion of `f ∣[0] g` does. If `j`
is integral over `R`, so is `f`. Take `R = Algebra.adjoin ℤ {j}`, and algebraic integer
coefficients, for integrality over `ℤ[j]`. -/
theorem IsWeakForm.isIntegral_of_isIntegral_laurentQExpansion_coeff [Γ.FiniteIndex]
    {R : Type*} [CommRing R] [Algebra R (ℍ → ℂ)] (hf : IsWeakForm Γ 0 f)
    (hcoeff : ∀ (g : SL(2, ℤ)) (n : ℤ), IsIntegral R fun _ : ℍ ↦
      (UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[(0 : ℤ)] g)).coeff n)
    (hj : IsIntegral R j) : IsIntegral R f :=
  hf.isIntegral_map_of_isIntegral_laurentQExpansion_coeff hcoeff (AlgHom.id ℂ (ℍ → ℂ)) hj

/-- **Values of weak forms with integral `q`-expansions are integral over `ℤ[j(τ)]`.** Let `f` be
a weak form of weight `0` on a finite-index subgroup `Γ` whose Laurent expansion at every cusp
has coefficients integral over `R`. If `j(τ)` is integral over `R`, so is `f(τ)`. For algebraic
integer coefficients and an imaginary quadratic point `τ`, where `j(τ)` is an algebraic integer
(`TauCeti.ModularForm.isIntegral_j_of_quadratic`), `f(τ)` is an algebraic integer. -/
theorem IsWeakForm.isIntegral_apply_of_isIntegral_laurentQExpansion_coeff [Γ.FiniteIndex]
    {R : Type*} [CommRing R] [Algebra R ℂ] (hf : IsWeakForm Γ 0 f)
    (hcoeff : ∀ (g : SL(2, ℤ)) (n : ℤ), IsIntegral R
      ((UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[(0 : ℤ)] g)).coeff n))
    {τ : ℍ} (hj : IsIntegral R (j τ)) : IsIntegral R (f τ) :=
  hf.isIntegral_map_of_isIntegral_laurentQExpansion_coeff hcoeff
    (Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) τ) hj

end TauCeti
