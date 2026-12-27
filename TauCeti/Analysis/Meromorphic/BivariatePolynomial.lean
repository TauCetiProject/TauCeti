/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Algebraic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Order.Filter.Germ.Polynomial

/-!
# Bivariate polynomials at meromorphic germs

Let `P (X, Y)` be a polynomial in two variables and `f` a function analytic at `a`. Specializing
`X` to the germ of `f` gives a polynomial `P (f, Y)` over the field of meromorphic germs at `a`,
whose roots are the branches at `a` of the algebraic function defined by `P (f, Y) = 0`. This file
compares these roots with functions, and shows that whether `P (f, Y)` splits only depends on `P`,
the value of `f` and its ramification index, in a way compatible with automorphisms of the constants
that need not be continuous.

## Main results

* `TauCeti.meromorphicGerms.coe_aevalAeval_mk`,
  `TauCeti.meromorphicGerms.aevalAeval_mk_eq_zero_iff`: polynomial relations between germs are
  polynomial relations between the functions near the centre.
* `TauCeti.meromorphicGerms.exists_finite_eventually_setOf_evalEval_eq`: if `P` is monic in `Y` and
  `P (f, Y)` splits, then near `a` its roots are the values of finitely many analytic functions.
* `TauCeti.meromorphicGerms.splits_map_aeval_mk_of_eventually`: conversely, `P (f, Y)` splits if
  near `a` it is a product of linear factors `Y - v` with `v` meromorphic.
* `TauCeti.meromorphicGerms.splits_map_mapRingHom_of_dvd`: if `P (f₀, Y)` splits at `z₀`, then
  the conjugate `P^σ (f₁, Y)` splits at `z₁`, when `f₁ z₁ = σ (f₀ z₀)` and the ramification index of
  `f₀` at `z₀` divides that of `f₁` at `z₁`.
* `TauCeti.meromorphicGerms.exists_laurentSeries_mk_eq_of_aevalAeval_eq_zero`: if `P (f, Y)` is not
  zero, a formal Laurent series `φ` with `P (f, φ) = 0` converges.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, GTM 81, §§2 and 8.
-/

public section

open Filter Polynomial Topology
open scoped LaurentSeries Polynomial.Bivariate

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- Over the ring of all germs of functions, the polynomial `P (f, Y)` of the germ of `f` is the
image of the polynomial `P (f, Y)` whose coefficients are functions. -/
theorem map_subtype_map_aeval_mk (P : 𝕜[X][Y]) {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) :
    (P.map (aeval (mk f hf)).toRingHom).map (Subring.subtype _) =
      (P.map (aeval f).toRingHom).map (Germ.coeRingHom (𝓝[≠] a)) := by
  have hconst (c : 𝕜) : ((algebraMap 𝕜 (𝕜 → 𝕜) c : 𝕜 → 𝕜) : Germ (𝓝[≠] a) 𝕜) =
      algebraMap 𝕜 (meromorphicGerms 𝕜 a) c := by
    rw [← mk_const, coe_mk, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext <;> simp [hconst]

-- Not `@[simp]`: `Polynomial.aevalAevalEquiv_apply_apply` simplifies its left side, so it fails
-- `simpNF`.
/-- The germ of `w ↦ P (f w, g w)` is the value of the bivariate polynomial `P` at the germs of
`f` and `g`. -/
theorem coe_aevalAeval_mk (P : 𝕜[X][Y]) {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f a)
    (hg : MeromorphicAt g a) :
    ((aevalAeval (mk f hf) (mk g hg) P : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (fun w ↦ P.evalEval (f w) (g w) : 𝕜 → 𝕜) := by
  rw [← Subring.subtype_apply, aevalAeval_eq_eval₂, hom_eval₂, Subring.subtype_apply, coe_mk,
    ← eval_map, ← Polynomial.map_map, map_subtype_map_aeval_mk, Polynomial.map_map, eval_map,
    Germ.eval₂_coeRingHom_comp_coe]
  refine congrArg _ (funext fun w ↦ ?_)
  rw [← map_evalRingHom_eval]
  congr 2
  ext <;> simp

/-- The germs of `f` and `g` satisfy `P (f, g) = 0` exactly when the functions do on a punctured
neighbourhood. -/
theorem aevalAeval_mk_eq_zero_iff {P : 𝕜[X][Y]} {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f a)
    (hg : MeromorphicAt g a) :
    aevalAeval (mk f hf) (mk g hg) P = 0 ↔ ∀ᶠ w in 𝓝[≠] a, P.evalEval (f w) (g w) = 0 := by
  rw [← Subring.coe_eq_zero_iff, coe_aevalAeval_mk, ← Germ.coe_zero, Germ.coe_eq]
  rfl

/-- **Splitting along an analytic function gives analytic branches.** Let `f` be analytic at `a` and
let `P` be a polynomial in two variables, monic in the second one. If `P (f, Y)` splits over the
meromorphic germs at `a`, then for `w` near `a` the roots of `P (f w, Y)` are the values at `w` of
finitely many functions analytic at `a`. -/
theorem exists_finite_eventually_setOf_evalEval_eq {P : 𝕜[X][Y]} (hP : P.Monic) {f : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f a)
    (h : (P.map (aeval (mk f hf.meromorphicAt)).toRingHom).Splits) :
    ∃ T : Set (𝕜 → 𝕜), T.Finite ∧ (∀ v ∈ T, AnalyticAt 𝕜 v a) ∧
      ∀ᶠ w in 𝓝 a, {y | P.evalEval (f w) y = 0} = (fun v ↦ v w) '' T := by
  classical
  set p := P.map (aeval (mk f hf.meromorphicAt)).toRingHom with hp
  have hpm : p.Monic := hP.map _
  -- the coefficients, and hence the roots, are germs of analytic functions
  have hroots : ∀ r ∈ p.roots, 0 ≤ order r := fun r hr ↦
    order_nonneg_of_isRoot hpm (fun i ↦ order_nonneg_iff_exists_analyticAt.mpr
      ⟨_, hf.aeval_polynomial (P.coeff i), Subtype.ext <| by
        have := coe_aevalAeval_mk (C (P.coeff i)) hf.meromorphicAt hf.meromorphicAt
        simpa [hp, coeff_map, aevalAeval_C, evalEval_C] using this.symm⟩) (isRoot_of_mem_roots hr)
  choose! s hs hsr using fun r hr ↦ order_nonneg_iff_exists_analyticAt.mp (hroots r hr)
  -- `P (f w) y = ∏ (y - s r w)` near `a`, first off `a` by comparing coefficients
  have hfac : ∀ᶠ w in 𝓝[≠] a, ∀ y, P.evalEval (f w) y = (p.roots.map fun r ↦ y - s r w).prod := by
    have h2 : ((p.roots.map fun r ↦ X - C (s r)).prod).map (Germ.coeRingHom (𝓝[≠] a)) =
        p.map (Subring.subtype _) := by
      conv_rhs => rw [h.eq_prod_roots_of_monic hpm]
      rw [Polynomial.map_multiset_prod, Polynomial.map_multiset_prod, Multiset.map_map,
        Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun r hr ↦ ?_)
      simpa using congrArg Subtype.val (hsr r hr)
    filter_upwards [Germ.map_coeRingHom_eq_map_coeRingHom_iff.mp
      ((map_subtype_map_aeval_mk P _).symm.trans h2.symm)] with w hw y
    have := congrArg (eval y) hw
    rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map,
      Polynomial.map_map] at this
    rw [← map_evalRingHom_eval]
    convert this using 2
    · congr 1
      ext <;> simp
    · simp
  -- and at `a` by continuity
  have hfac' : ∀ᶠ w in 𝓝 a, ∀ y, P.evalEval (f w) y = (p.roots.map fun r ↦ y - s r w).prod := by
    rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure]
    refine ⟨hfac, fun y ↦ tendsto_nhds_unique (f := fun w ↦ P.evalEval (f w) y) (l := 𝓝[≠] a) ?_
      (((tendsto_multiset_prod _ fun r hr ↦ tendsto_const_nhds.sub (hs r hr).continuousAt).mono_left
        nhdsWithin_le_nhds).congr' (hfac.mono fun w hw ↦ (hw y).symm))⟩
    have : ContinuousAt (fun w ↦ (P.eval (C y)).eval (f w)) a :=
      (Polynomial.continuous (P.eval (C y))).continuousAt.comp hf.continuousAt
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨s '' {r | r ∈ p.roots}, (p.roots.toFinset.finite_toSet.subset fun r hr ↦ by
    simpa using hr).image s, by rintro _ ⟨r, hr, rfl⟩; exact hs r hr, hfac'.mono fun w hw ↦ ?_⟩
  ext y
  rw [Set.mem_ofPred_eq, hw, Multiset.prod_eq_zero_iff, Multiset.mem_map, Set.image_image]
  exact exists_congr fun r ↦ and_congr_right fun _ ↦ by rw [sub_eq_zero, eq_comm]

/-- If near `a` the polynomial `P (f w, Y)` is the product of the linear factors `Y - v i w`, for
finitely many functions `v i` meromorphic at `a`, then `P (f, Y)` splits over the meromorphic
germs. -/
theorem splits_map_aeval_mk_of_eventually {P : 𝕜[X][Y]} {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a)
    {ι : Type*} {s : Finset ι} {v : ι → 𝕜 → 𝕜} (hv : ∀ i ∈ s, MeromorphicAt (v i) a)
    (h : ∀ᶠ w in 𝓝[≠] a, P.map (evalRingHom (f w)) = ∏ i ∈ s, (X - C (v i w))) :
    (P.map (aeval (mk f hf)).toRingHom).Splits := by
  suffices P.map (aeval (mk f hf)).toRingHom =
      ∏ i : s, (X - C (mk (v i) (hv i i.property))) by
    rw [this]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C _
  refine map_injective _ (Subring.subtype_injective _) ?_
  have hr : (∏ i : s, (X - C (mk (v i) (hv i i.property)))).map (Subring.subtype _) =
      (∏ i ∈ s, (X - C (v i))).map (Germ.coeRingHom (𝓝[≠] a)) := by
    simp [Polynomial.map_prod, Finset.prod_attach s fun i ↦ X - C (v i : Germ (𝓝[≠] a) 𝕜)]
  rw [map_subtype_map_aeval_mk, hr, Germ.map_coeRingHom_eq_map_coeRingHom_iff]
  filter_upwards [h] with w hw
  have he : (Pi.evalRingHom (fun _ ↦ 𝕜) w).comp (aeval f).toRingHom = evalRingHom (f w) := by
    ext <;> simp
  rw [Polynomial.map_map, he, hw]
  simp [Polynomial.map_prod]

/-- **Splitting along an analytic function is preserved by automorphisms of the constants.** Let
`f₀` and `f₁` be analytic at `z₀` and `z₁`, with `f₁ z₁ = σ (f₀ z₀)` for a ring endomorphism `σ` of
`ℂ`, not assumed continuous, and suppose that the ramification index `m₀` of `f₀` at `z₀` divides
the ramification index `m₁` of `f₁` at `z₁`. If the polynomial `P (f₀, Y)` splits over the
meromorphic germs at `z₀`, then `P^σ (f₁, Y)` splits over the meromorphic germs at `z₁`. -/
theorem splits_map_mapRingHom_of_dvd {P : ℂ[X][Y]} (σ : ℂ →+* ℂ) {f₀ f₁ : ℂ → ℂ} {z₀ z₁ : ℂ}
    (hf₀ : AnalyticAt ℂ f₀ z₀) (hf₁ : AnalyticAt ℂ f₁ z₁) (hσ : σ (f₀ z₀) = f₁ z₁) {m₀ m₁ : ℕ}
    (hm : m₀ ∣ m₁) (h₀ : analyticOrderAt (fun z ↦ f₀ z - f₀ z₀) z₀ = m₀)
    (h₁ : analyticOrderAt (fun z ↦ f₁ z - f₁ z₁) z₁ = m₁)
    (hP : (P.map (aeval (mk f₀ hf₀.meromorphicAt)).toRingHom).Splits) :
    ((P.map (mapRingHom σ)).map (aeval (mk f₁ hf₁.meromorphicAt)).toRingHom).Splits := by
  obtain ⟨d, rfl⟩ := hm
  obtain ⟨φ₀, hφ₀⟩ := exists_algHom_mk_eq_add_pow hf₀ h₀
  obtain ⟨φ₁, hφ₁⟩ := exists_algHom_add_pow_eq_mk hf₁ h₁
  have hφ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
      (Q : ℂ[X][Y]) (x : A) : (Q.map (aeval x).toRingHom).map (φ : A →+* B) =
        Q.map (aeval (φ x)).toRingHom := by
    simpa using map_map_aeval_eq_map_map_aeval (φ := .id ℂ) (φ : A →+* B) (by simp) x Q
  -- in a coordinate `T`, `f₀` is `f₀ z₀ + T ^ m₀`; as `σ` acts on formal Laurent series in `T`, it
  -- gives a splitting for `f₁ z₁ + T ^ m₀`, over these series and hence over the convergent ones
  have hsplit : ((P.map (mapRingHom σ)).map
      (aeval (algebraMap ℂ (meromorphicGerms ℂ 0) (f₁ z₁) + coordinate 0 ^ m₀)).toRingHom).Splits
      := by
    refine splits_of_splits_map_laurentSeries ?_
    have h := (hP.map (φ₀ : _ →+* meromorphicGerms ℂ 0)).map
      ((HahnSeries.mapRingHom σ).comp (laurentSeries (𝕜 := ℂ) 0).toRingHom)
    rw [hφ, hφ₀, map_map_aeval_eq_map_map_aeval (φ := σ) _
      (by ext; simp [LaurentSeries.algebraMap_apply])] at h
    refine (hφ (laurentSeries (𝕜 := ℂ) 0) _ _).symm ▸ ?_
    convert h using 4
    simp [LaurentSeries.algebraMap_apply, hσ]
  have h := hsplit.map (φ₁ : _ →+* meromorphicGerms ℂ z₁)
  rwa [hφ, hφ₁] at h

/-- **Formal solutions converge.** Let `f` be meromorphic at `0` and let `P` be a polynomial in two
variables such that `P (f, Y)` is not zero. A formal Laurent series `φ` with `P (f, φ) = 0` is the
expansion of a function `ψ` meromorphic at `0`, and `P (f, ψ) = 0` near `0`. -/
theorem exists_laurentSeries_mk_eq_of_aevalAeval_eq_zero {P : ℂ[X][Y]} {f : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (hP : P.map (aeval (mk f hf)).toRingHom ≠ 0) {φ : ℂ⸨X⸩}
    (h : aevalAeval (laurentSeries 0 (mk f hf)) φ P = 0) :
    ∃ (ψ : ℂ → ℂ) (hψ : MeromorphicAt ψ 0), laurentSeries 0 (mk ψ hψ) = φ ∧
      ∀ᶠ w in 𝓝[≠] 0, P.evalEval (f w) (ψ w) = 0 := by
  obtain ⟨χ, rfl⟩ := mem_range_laurentSeries_of_isRoot (ψ := φ) hP (by
      rw [IsRoot, eval_map, eval₂_map]
      refine Eq.trans ?_ h
      rw [aevalAeval_eq_eval₂]
      congr 1
      ext <;> simp)
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk χ
  refine ⟨ψ, hψ, rfl, (aevalAeval_mk_eq_zero_iff hf hψ).mp (laurentSeries_injective (a := 0) ?_)⟩
  rw [map_zero, ← aevalAeval_algHom_apply]
  exact h

end TauCeti.meromorphicGerms
