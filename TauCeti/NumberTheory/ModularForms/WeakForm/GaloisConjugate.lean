/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.Conformal.GlobalBranch
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.BivariatePolynomial
import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.NumberTheory.ModularForms.QExpansion.PolynomialRelation
import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.WeightReduction
import TauCeti.NumberTheory.ModularForms.WeakForm.IntegralOverJ

/-!
# Galois conjugates of weak forms on finite-index subgroups

Let `f` be a weak form of weight `k` and period `h` on a finite-index subgroup of `SL₂(ℤ)`, with
Laurent expansion `∑ aₙ qⁿ` at `∞` in `q = exp (2 π i τ / h)`, and let `σ` be a field automorphism
of `ℂ`, which need not be continuous. This file proves that `∑ σ(aₙ) qⁿ` converges to a weak form of
weight `k` and period `h` on a finite-index subgroup
(`TauCeti.IsWeakForm.exists_finiteIndex_laurentQExpansion_eq_mapRingHom`). On `Γ(N)` the action of
`σ` on the function field of `X(N)` gives the conjugate on the same group
(`TauCeti.IsWeakForm.exists_laurentQExpansion_eq_mapRingHom`); a noncongruence subgroup has no such
model at hand, and the subgroup of the conjugate is not determined explicitly.

## The proof

In weight `0`, `f` is a root of a monic polynomial `P (j, Y)` over `ℂ[j]` that is a product of
linear factors over the holomorphic functions on `ℍ`
(`TauCeti.IsWeakForm.exists_monic_map_aeval_j_eq_prod`). The expansion of `j` has integer
coefficients, so the conjugate series is a root of `P^σ (j, Y)`, where `σ` acts on the coefficients
of `P`. An algebraic series converges, so the conjugate series defines a holomorphic root near `i∞`.

The polynomial `P (j, Y)` splits over the meromorphic germs at every point of `ℍ`, and so does
`P^σ (j, Y)`: at a point `w`, choose `z` with `σ (j z) = j w`. As `σ` fixes `0` and `1728`, the only
values over which `j : ℍ → ℂ` is ramified, `j` has the same ramification at `z` as at `w`, up to a
factor, and the splitting at `z` can be conjugated in terms of a local coordinate. Since `ℍ` is
simply connected, the root near `i∞` extends to `ℍ`. The extension is holomorphic and integral over
`ℂ[j]`, so it is a weak form on a finite-index subgroup
(`TauCeti.exists_isWeakForm_of_evalEval_j_eq_zero`).

In weight `k`, multiply by the `k`-th power of `TauCeti.ModularForm.weightReductionForm`, a form of
weight `-1` on `Γ(24)` without zeros whose expansion has integer coefficients.

## Main results

* `TauCeti.IsWeakForm.exists_finiteIndex_laurentQExpansion_eq_mapRingHom`: the conjugate of a weak
  form on a finite-index subgroup.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, Remark 6.3.2, p. 686, where this fact is used.
-/

public section

open Filter Function Polynomial Set Topology UpperHalfPlane
open TauCeti.ModularForm (analyticAt_j_comp_ofComplex isWeakForm_j j periodic_j_comp_ofComplex
  weightReductionForm)
open TauCeti.RiemannSurface (localMultiplicity)
open scoped LaurentSeries Manifold MatrixGroups ModularForm Polynomial.Bivariate

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-- The polynomial `P (j, Y)` splits over the meromorphic germs at every point of `ℍ`. -/
private def SplitsOverJ (P : ℂ[X][Y]) : Prop :=
  ∀ z : ℍ, (P.map (aeval (meromorphicGerms.mk _
    (analyticAt_j_comp_ofComplex z).meromorphicAt)).toRingHom).Splits

variable {P : ℂ[X][Y]}

private theorem SplitsOverJ.exists_analyticOnNhd (hP : P.Monic) (hs : SplitsOverJ P) {z₀ : ℂ}
    (hz₀ : 0 < z₀.im) {g₀ : ℂ → ℂ} (hg₀ : AnalyticAt ℂ g₀ z₀)
    (h : ∀ᶠ z in 𝓝 z₀, P.evalEval ((j ∘ ofComplex) z) (g₀ z) = 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G upperHalfPlaneSet ∧ G =ᶠ[𝓝 z₀] g₀ ∧
      ∀ z ∈ upperHalfPlaneSet, P.evalEval ((j ∘ ofComplex) z) (G z) = 0 := by
  have hU : IsSimplyConnected upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isSimplyConnected ⟨z₀, hz₀⟩
  exact exists_analyticOnNhd_forall_mem (S := fun z ↦ {y | P.evalEval ((j ∘ ofComplex) z) y = 0})
    isOpen_upperHalfPlaneSet hU (fun z hz ↦
      meromorphicGerms.exists_finite_eventually_setOf_evalEval_eq hP
        (analyticAt_j_comp_ofComplex ⟨z, hz⟩) (hs ⟨z, hz⟩)) hz₀ hg₀ h

private theorem SplitsOverJ.exists_mdifferentiable (hP : P.Monic) (hs : SplitsOverJ P)
    {h : ℝ} (hh : 0 < h) (hj : Periodic (j ∘ ofComplex) h) {ψ : ℂ → ℂ}
    (hψ : MeromorphicAt ψ 0) (hrel : ∀ᶠ q in 𝓝[≠] 0, P.evalEval (cuspFunction h j q) (ψ q) = 0) :
    ∃ g : ℍ → ℂ, MDiff g ∧ (∀ τ, P.evalEval (j τ) (g τ) = 0) ∧ Periodic (g ∘ ofComplex) h ∧
      g =ᶠ[atImInfty] fun τ ↦ ψ (𝕢 h τ) := by
  -- `ψ (𝕢 h z)` is an analytic root on a half-plane `M < im z`
  have hev : ∀ᶠ τ : ℍ in atImInfty, AnalyticAt ℂ ψ (𝕢 h τ) ∧
      P.evalEval (cuspFunction h j (𝕢 h τ)) (ψ (𝕢 h τ)) = 0 :=
    (tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty hh,
      .of_forall fun τ ↦ Periodic.qParam_ne_zero _⟩).eventually
        (hψ.eventually_analyticAt.and hrel)
  obtain ⟨M, hM⟩ := (atImInfty_mem _).mp hev
  let V : Set ℂ := {z | max M 0 < z.im}
  have hVU : V ⊆ upperHalfPlaneSet := fun z hz ↦ (le_max_right M 0).trans_lt hz
  have hVM {z : ℂ} (hz : z ∈ V) := hM ⟨z, hVU hz⟩ ((le_max_left M 0).trans hz.le)
  have hψV : AnalyticOnNhd ℂ (fun z ↦ ψ (𝕢 h z)) V := fun z hz ↦
    (hVM hz).1.comp (Periodic.differentiable_qParam.analyticAt z)
  have hVo : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have hVc : IsPreconnected V := (convex_halfSpace_im_gt _).isPreconnected
  let z₀ : ℂ := ⟨0, max M 0 + 1⟩
  have hz₀ : z₀ ∈ V := lt_add_one (max M 0)
  obtain ⟨G, hG, hGψ, hGrel⟩ := hs.exists_analyticOnNhd hP (hVU hz₀) (hψV z₀ hz₀)
    (by filter_upwards [hVo.mem_nhds hz₀] with z hz
        have := (hVM hz).2
        rw [UpperHalfPlane.eq_cuspFunction ⟨z, hVU hz⟩ hh.ne' hj] at this
        simpa [ofComplex_apply_of_im_pos (hVU hz)] using this)
  have hGV : EqOn G (fun z ↦ ψ (𝕢 h z)) V :=
    (hG.mono hVU).eqOn_of_preconnected_of_eventuallyEq hψV hVc hz₀ hGψ
  -- translation by `h` fixes `ψ (𝕢 h z)`, hence `G`
  have hGper : EqOn (fun z ↦ G (z + h)) G upperHalfPlaneSet := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := z₀) (fun z hz ↦
      (hG (z + h) (by simpa [upperHalfPlaneSet] using hz)).comp_of_eq (by fun_prop) rfl) hG
      (convex_halfSpace_im_gt 0).isPreconnected (hVU hz₀) ?_
    filter_upwards [hVo.mem_nhds hz₀] with z hz
    rw [hGV hz, hGV (show z + h ∈ V by simpa [V] using hz)]
    exact congrArg ψ (Periodic.periodic_qParam h z)
  refine ⟨fun τ ↦ G τ, ?_, fun τ ↦ by simpa using hGrel τ τ.im_pos, ?_, ?_⟩
  · refine UpperHalfPlane.mdifferentiable_iff_differentiableOn_comp_ofComplex.mpr
      (hG.differentiableOn.congr fun z hz ↦ ?_)
    simp [ofComplex_apply_of_im_pos hz]
  · refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    simpa [add_comm] using hGper τ.im_pos
  · exact (atImInfty_mem _).mpr ⟨max M 0 + 1, fun τ hτ ↦ hGV ((lt_add_one _).trans_le hτ)⟩

/-- An endomorphism of `ℂ` fixes the branch points `0` and `1728` of `j`, so conjugate values of `j`
are taken with divisible ramification indices. -/
private theorem localMultiplicity_j_dvd_of_map_eq (σ : ℂ →+* ℂ) {z w : ℍ} (h : σ (j z) = j w) :
    localMultiplicity j z ∣ localMultiplicity j w := by
  by_cases h₀ : j z = 0
  · rw [ModularGroup.localMultiplicity_j_eq_of_j_eq (w := w) (by rw [← h, h₀, map_zero])]
  by_cases h₁ : j z = 1728
  · rw [ModularGroup.localMultiplicity_j_eq_of_j_eq (w := w) (by rw [← h, h₁, map_ofNat])]
  rw [ModularGroup.localMultiplicity_j_eq_one h₀ h₁]
  exact one_dvd _

private theorem SplitsOverJ.map_mapRingHom (hs : SplitsOverJ P) (σ : ℂ ≃+* ℂ) :
    SplitsOverJ (P.map (mapRingHom (σ : ℂ →+* ℂ))) := fun w ↦ by
  obtain ⟨z, hz⟩ := ModularForm.j_surjective (σ.symm (j w))
  have hσ : (σ : ℂ →+* ℂ) (j z) = j w := by simp [hz]
  have horder (z : ℍ) : analyticOrderAt (fun w ↦ (j ∘ ofComplex) w - (j ∘ ofComplex) z) z =
      localMultiplicity j z := by
    simpa using UpperHalfPlane.analyticOrderAt_comp_ofComplex_sub
      (ModularGroup.localMultiplicity_j_ne_zero z)
  exact meromorphicGerms.splits_map_mapRingHom_of_dvd (σ : ℂ →+* ℂ) (analyticAt_j_comp_ofComplex z)
    (analyticAt_j_comp_ofComplex w) (by simpa using hσ)
    (localMultiplicity_j_dvd_of_map_eq _ hσ) (horder z) (horder w) (hs z)

private theorem splitsOverJ_of_map_aeval_j_eq_prod {S : Finset (ℍ → ℂ)} (hS : ∀ g ∈ S, MDiff g)
    (hP : P.map (aeval j).toRingHom = ∏ g ∈ S, (X - C g)) : SplitsOverJ P := fun z ↦ by
  refine meromorphicGerms.splits_map_aeval_mk_of_eventually _ (v := fun g ↦ g ∘ ofComplex)
    (fun g hg ↦ (UpperHalfPlane.analyticAt_comp_ofComplex (hS g hg) z.im_pos).meromorphicAt)
    (.of_forall fun w ↦ ?_)
  have h := congrArg (Polynomial.map (Pi.evalRingHom (fun _ ↦ ℂ) (ofComplex w))) hP
  rw [Polynomial.map_evalRingHom_map_aeval] at h
  simpa [Polynomial.map_prod] using h

/-- The conjugate of a weak form of weight `0`. -/
private theorem IsWeakForm.exists_of_weight_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {f : ℍ → ℂ} (hf : IsWeakForm Γ 0 f) {h : ℕ+} (hper : Periodic (f ∘ ofComplex) (h : ℕ))
    (σ : ℂ ≃+* ℂ) :
    ∃ (Γ' : Subgroup SL(2, ℤ)) (g : ℍ → ℂ), Γ'.FiniteIndex ∧ IsWeakForm Γ' 0 g ∧
      Periodic (g ∘ ofComplex) (h : ℕ) ∧ UpperHalfPlane.laurentQExpansion (h : ℕ) g =
        HahnSeries.mapRingHom (σ : ℂ →+* ℂ) (UpperHalfPlane.laurentQExpansion (h : ℕ) f) := by
  obtain ⟨S, P, hfS, hS, hP, hPS⟩ := hf.exists_monic_map_aeval_j_eq_prod
  have hh : (0 : ℝ) < (h : ℕ) := Nat.cast_pos.mpr h.pos
  have hPσ : (P.map (mapRingHom (σ : ℂ →+* ℂ))).Monic := hP.map _
  have hjper : Periodic (j ∘ ofComplex) (h : ℕ) := by
    simpa using periodic_j_comp_ofComplex.nat_mul (h : ℕ)
  have hjm := isWeakForm_j.meromorphicAt_cuspFunction (h := (h : ℕ)) (mod_cast hjper)
  have hfm := hf.meromorphicAt_cuspFunction (h := (h : ℕ)) (mod_cast hper)
  -- the relation `P (j, f) = 0`, on expansions, and its conjugate
  have hrel : aevalAeval (UpperHalfPlane.laurentQExpansion (h : ℕ) j)
      (UpperHalfPlane.laurentQExpansion (h : ℕ) f) P = 0 := by
    refine UpperHalfPlane.aevalAeval_laurentQExpansion_eq_zero_of_forall hjm hfm P fun τ ↦ ?_
    have := congrArg (Polynomial.eval f) hPS
    rw [eval_map, ← aevalAeval_eq_eval₂, eval_prod, Finset.prod_eq_zero hfS (by simp)] at this
    simpa only [this, map_zero, Pi.evalAlgHom_apply] using
      aevalAeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) τ) j f P
  have hrelσ := Polynomial.map_aevalAeval_eq_aevalAeval_map (φ := (σ : ℂ →+* ℂ))
    (HahnSeries.mapRingHom (σ : ℂ →+* ℂ)) (by ext; simp [LaurentSeries.algebraMap_apply])
    (UpperHalfPlane.laurentQExpansion (h : ℕ) j) (UpperHalfPlane.laurentQExpansion (h : ℕ) f) P
  rw [hrel, map_zero, ModularForm.mapRingHom_laurentQExpansion_j,
    UpperHalfPlane.laurentQExpansion_eq_laurentSeries_mk hh hjm] at hrelσ
  -- so the conjugate series converges, and defines a root of `P^σ (j, Y)` near `i∞`
  obtain ⟨ψ, hψ, hψf, hψrel⟩ :=
    meromorphicGerms.exists_laurentSeries_mk_eq_of_aevalAeval_eq_zero hjm
      (hPσ.map _).ne_zero hrelσ.symm
  -- it extends to `ℍ`, because `P^σ (j, Y)` splits at every point
  obtain ⟨g, hg, hgrel, hgper, hgψ⟩ := ((splitsOverJ_of_map_aeval_j_eq_prod hS hPS).map_mapRingHom
    σ).exists_mdifferentiable hPσ hh (mod_cast hjper) hψ hψrel
  obtain ⟨Γ', hΓ', hgΓ'⟩ := exists_isWeakForm_of_evalEval_j_eq_zero hPσ hg hgrel
  refine ⟨Γ', g, hΓ', hgΓ', mod_cast hgper, ?_⟩
  rw [UpperHalfPlane.laurentQExpansion_eq_laurentSeries_mk hh
    (hgΓ'.meromorphicAt_cuspFunction hgper), ← hψf]
  congr 1
  exact meromorphicGerms.mk_eq_mk_iff.mpr
    ((UpperHalfPlane.cuspFunction_eventuallyEq_of_eventuallyEq_atImInfty hh hgψ).trans
      (UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE hh))

/-- The conjugate of a weak form of any weight, at a period divisible by `24`. -/
private theorem IsWeakForm.exists_of_periodic_mul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {f : ℍ → ℂ} (hf : IsWeakForm Γ k f) {N : ℕ+}
    (hper : Periodic (f ∘ ofComplex) ((N * 24 : ℕ+) : ℕ)) (σ : ℂ ≃+* ℂ) :
    ∃ (Γ' : Subgroup SL(2, ℤ)) (g : ℍ → ℂ), Γ'.FiniteIndex ∧ IsWeakForm Γ' k g ∧
      Periodic (g ∘ ofComplex) ((N * 24 : ℕ+) : ℕ) ∧
        UpperHalfPlane.laurentQExpansion ((N * 24 : ℕ+) : ℕ) g = HahnSeries.mapRingHom
          (σ : ℂ →+* ℂ) (UpperHalfPlane.laurentQExpansion ((N * 24 : ℕ+) : ℕ) f) := by
  have hN : (((N * 24 : ℕ+) : ℕ) : ℝ) = (N : ℕ) * (24 : ℕ) := by simp
  have hW (l : ℤ) : Periodic ((weightReductionForm ^ l) ∘ ofComplex) ((N * 24 : ℕ+) : ℕ) := by
    simpa using (ModularForm.isWeakForm_weightReductionForm_zpow l).periodic_level.nat_mul (N : ℕ)
  have hWm (l : ℤ) : MeromorphicAt
      (cuspFunction ((N * 24 : ℕ+) : ℕ) (weightReductionForm ^ l)) 0 :=
    hN ▸ (ModularForm.isWeakForm_weightReductionForm_zpow l
      ).meromorphicAt_cuspFunction_nat_mul_level N
  -- the expansion of `h₀ ^ k` is fixed by `σ`, and its inverse is that of `h₀ ^ (-k)`
  have hWσ : HahnSeries.mapRingHom (σ : ℂ →+* ℂ)
      (UpperHalfPlane.laurentQExpansion ((N * 24 : ℕ+) : ℕ) (weightReductionForm ^ k)) =
        UpperHalfPlane.laurentQExpansion ((N * 24 : ℕ+) : ℕ) (weightReductionForm ^ k) := by
    simp
  have hWW : UpperHalfPlane.laurentQExpansion ((N * 24 : ℕ+) : ℕ) (weightReductionForm ^ k) *
      UpperHalfPlane.laurentQExpansion ((N * 24 : ℕ+) : ℕ) (weightReductionForm ^ (-k)) = 1 := by
    have h1 : weightReductionForm ^ k * weightReductionForm ^ (-k) = 1 := by
      ext τ
      simp [ModularForm.weightReductionForm_ne_zero]
    rw [← UpperHalfPlane.laurentQExpansion_mul (hWm k) (hWm (-k)), h1,
      UpperHalfPlane.laurentQExpansion_one]
  obtain ⟨Γ', G, hΓ', hG, hGper, hGσ⟩ := IsWeakForm.exists_of_weight_zero (h := N * 24)
    (by simpa using hf.mul_weightReductionForm_zpow k)
    (by rw [Pi.mul_comp]; exact hper.mul (hW k)) σ
  refine ⟨Γ' ⊓ CongruenceSubgroup.Gamma 24, G * weightReductionForm ^ (-k), inferInstance,
    by simpa using hG.mul_weightReductionForm_zpow (-k),
    by rw [Pi.mul_comp]; exact hGper.mul (hW (-k)), ?_⟩
  have hGW := UpperHalfPlane.laurentQExpansion_mul
    (hG.meromorphicAt_cuspFunction (mod_cast hGper)) (hWm (-k))
  have hfW := UpperHalfPlane.laurentQExpansion_mul
    (hf.meromorphicAt_cuspFunction (mod_cast hper)) (hWm k)
  rw [hGW, hGσ, hfW, map_mul, hWσ, mul_assoc, hWW, mul_one]

/-- **Galois conjugates of weak forms.** Let `f` be a weak form of weight `k` on a finite-index
subgroup of `SL₂(ℤ)`, of period `h`, with Laurent expansion `∑ aₙ qⁿ` at `∞` in
`q = exp (2 π i τ / h)`. For every automorphism `σ` of `ℂ`, continuous or not, `∑ σ(aₙ) qⁿ` is the
expansion of a weak form of weight `k` and period `h` on a finite-index subgroup of `SL₂(ℤ)`. The
groups need not be congruence subgroups; on `Γ(N)` the conjugate is again a weak form on `Γ(N)`, by
`TauCeti.IsWeakForm.exists_laurentQExpansion_eq_mapRingHom`. -/
theorem IsWeakForm.exists_finiteIndex_laurentQExpansion_eq_mapRingHom {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {k : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm Γ k f) {h : ℕ+}
    (hper : Periodic (f ∘ ofComplex) (h : ℕ)) (σ : ℂ ≃+* ℂ) :
    ∃ (Γ' : Subgroup SL(2, ℤ)) (g : ℍ → ℂ), Γ'.FiniteIndex ∧ IsWeakForm Γ' k g ∧
      Periodic (g ∘ ofComplex) (h : ℕ) ∧ UpperHalfPlane.laurentQExpansion (h : ℕ) g =
        HahnSeries.mapRingHom (σ : ℂ →+* ℂ) (UpperHalfPlane.laurentQExpansion (h : ℕ) f) := by
  have hh : (0 : ℝ) < (h : ℕ) := Nat.cast_pos.mpr h.pos
  have h24 : (((h * 24 : ℕ+) : ℕ) : ℝ) = ((24 : ℕ+) : ℕ) * (h : ℕ) := by simp [mul_comm]
  obtain ⟨Γ', g, hΓ', hg, hgper, hgσ⟩ := hf.exists_of_periodic_mul (N := h)
    (by simpa [mul_comm] using hper.nat_mul 24) σ
  -- the expansion at period `24 h` is a series in `q ^ 24`, so `h` is a period too
  rw [h24, UpperHalfPlane.laurentQExpansion_pnat_mul (mod_cast hper)
    (hf.meromorphicAt_cuspFunction (mod_cast hper)), LaurentSeries.mapRingHom_expand] at hgσ
  have hgh : Periodic (g ∘ ofComplex) (h : ℕ) :=
    mod_cast UpperHalfPlane.periodic_of_laurentQExpansion_pnat_mul_eq_expand hh hg.mdifferentiable
      (h24 ▸ mod_cast hgper) (h24 ▸ hg.meromorphicAt_cuspFunction (mod_cast hgper)) hgσ
  refine ⟨Γ', g, hΓ', hg, hgh, LaurentSeries.expand_injective 24 ?_⟩
  rw [← hgσ, UpperHalfPlane.laurentQExpansion_pnat_mul (mod_cast hgh)
    (hg.meromorphicAt_cuspFunction (mod_cast hgh))]

end TauCeti
