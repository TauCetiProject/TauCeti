/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.RationalFunction
import TauCeti.Order.Filter.Germ
import TauCeti.Order.Filter.Germ.AlgebraicIndependent
import TauCeti.Topology.Codiscrete

/-!
# The algebraic addition theorem for elliptic functions

For every elliptic function `f` a single nonzero polynomial relates `f z`, `f w` and `f (z + w)`
off discrete exceptional sets. The exceptional set for `z` may depend on `w`.

If there were no such polynomial, `Filter.exists_ultrafilter_le_algebraicIndependent` would
give a field of germs in which the three values were algebraically independent. The cubic
equation `PeriodPair.derivWeierstrassP_sq` makes `℘'` algebraic over `℘`, so
`PeriodPair.weierstrassP_add` makes `℘ (z + w)` algebraic over the two generators `℘ z` and `℘ w`.
By `PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_add_mul_div` the same holds for all
three values of `f`, contradicting the rank bound for the algebraic independence matroid.

## References

* E. Freitag and R. Busam, *Complex Analysis*, 2nd ed., Exercise V.4.5, p. 284.
-/

open Filter Polynomial

namespace PeriodPair

variable {L : PeriodPair} {f : ℂ → ℂ}

section

variable {α : Type*} {u : Ultrafilter α} {t : α → ℂ}
  {B : Subalgebra ℂ (Germ (u : Filter α) ℂ)}

private theorem isAlgebraic_derivWeierstrassP_germ (ht : Tendsto t (u : Filter α) (codiscrete ℂ))
    (hp : IsAlgebraic B (↑(℘[L] ∘ t) : Germ (u : Filter α) ℂ)) :
    IsAlgebraic B (↑(℘'[L] ∘ t) : Germ (u : Filter α) ℂ) := by
  have hc (c : ℂ) : IsAlgebraic B (algebraMap ℂ (Germ (u : Filter α) ℂ) c) :=
    isAlgebraic_algebraMap (⟨_, B.algebraMap_mem c⟩ : B)
  have h4 : IsAlgebraic B (4 : Germ (u : Filter α) ℂ) := by
    simpa only [map_ofNat] using hc 4
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  refine Eq.mpr (congrArg (IsAlgebraic B) ?_)
    (((h4.mul (hp.pow 3)).sub ((hc L.g₂).mul hp)).sub (hc L.g₃))
  simp only [Germ.algebraMap_eq, Algebra.algebraMap_self_apply, ← Germ.coe_ofNat, ← Germ.coe_pow,
    ← Germ.coe_mul, ← Germ.coe_sub, Germ.coe_eq]
  have hn : ∀ᶠ z in codiscrete ℂ, z ∉ L.lattice :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr L.eventually_notMem_lattice
  filter_upwards [ht.eventually hn] with a ha
  simpa only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, Function.comp_apply]
    using L.derivWeierstrassP_sq _ ha

private theorem IsEllipticFunction.isAlgebraic_germ (hf : L.IsEllipticFunction f)
    (ht : Tendsto t (u : Filter α) (codiscrete ℂ))
    (hp : IsAlgebraic B (↑(℘[L] ∘ t) : Germ (u : Filter α) ℂ)) :
    IsAlgebraic B (↑(f ∘ t) : Germ (u : Filter α) ℂ) := by
  have he (P : ℂ[X]) :
      IsAlgebraic B (↑(fun a ↦ P.eval (℘[L] (t a))) : Germ (u : Filter α) ℂ) := by
    have h := Algebra.isAlgebraic_adjoin_singleton_iff.mpr hp _
      (aeval_mem_adjoin_singleton B (p := P.map (algebraMap ℂ B)) _)
    rw [aeval_map_algebraMap, ← Germ.coe_coeAlgHom (R := ℂ), aeval_algHom_apply,
      aeval_pi_apply] at h
    simpa only [Germ.coe_coeAlgHom, coe_aeval_eq_eval, Function.comp_apply] using h
  obtain ⟨P, Q, R, S, _, _, h⟩ := hf.exists_eventuallyEq_div_add_mul_div
  rw [(h.comp_tendsto ht).germ_eq]
  have hd := isAlgebraic_derivWeierstrassP_germ ht hp
  have ha := ((he P).mul (he Q).inv).add (hd.mul ((he R).mul (he S).inv))
  simpa only [← div_eq_mul_inv, ← Germ.coe_div, ← Germ.coe_mul, ← Germ.coe_add,
    Function.comp_def, Pi.div_def, Pi.mul_def, Pi.add_def] using ha

end

private theorem isAlgebraic_weierstrassP_add_germ {u : Ultrafilter (ℂ × ℂ)}
    (hu : (u : Filter (ℂ × ℂ)) ≤ (codiscrete ℂ).curry (codiscrete ℂ))
    {B : Subalgebra ℂ (Germ (u : Filter (ℂ × ℂ)) ℂ)}
    (hz : IsAlgebraic B (Germ.ofFun (℘[L] ∘ Prod.snd) : Germ (u : Filter (ℂ × ℂ)) ℂ))
    (hw : IsAlgebraic B (Germ.ofFun (℘[L] ∘ Prod.fst) : Germ (u : Filter (ℂ × ℂ)) ℂ)) :
    IsAlgebraic B (↑(fun p : ℂ × ℂ ↦ ℘[L] (p.2 + p.1)) : Germ (u : Filter (ℂ × ℂ)) ℂ) := by
  have hd := isAlgebraic_derivWeierstrassP_germ
    (tendsto_snd.mono_left (hu.trans curry_le_prod)) hz
  have hd' := isAlgebraic_derivWeierstrassP_germ
    (tendsto_fst.mono_left (hu.trans curry_le_prod)) hw
  have h4 : IsAlgebraic B (4 : Germ (u : Filter (ℂ × ℂ)) ℂ) := by
    simpa using (isAlgebraic_natCast (R := B) (A := Germ (u : Filter (ℂ × ℂ)) ℂ) 4)
  have hm := (hd.sub hd').mul (hz.sub hw).inv
  have ha := (((hm.pow 2).mul h4.inv).sub hz).sub hw
  refine Eq.mpr (congrArg (IsAlgebraic B) ?_) ha
  simp only [← div_eq_mul_inv, ← Germ.coe_sub, ← Germ.coe_div, ← Germ.coe_pow,
    ← Germ.coe_ofNat, Germ.coe_eq]
  apply Eventually.filter_mono hu
  rw [eventually_curry_iff]
  have hn : ∀ᶠ z in codiscrete ℂ, z ∉ L.lattice :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr L.eventually_notMem_lattice
  filter_upwards [hn] with w hw'
  have hne := L.eventually_codiscrete_eval_weierstrassP_ne_zero (X_sub_C_ne_zero (℘[L] w))
  filter_upwards [hn, hne] with z hz' h
  exact L.weierstrassP_add hz' hw' (by simpa [sub_ne_zero] using h)

/-- **Algebraic addition theorem** (Freitag–Busam, Exercise V.4.5). A nonzero polynomial
relates the values of an elliptic function at two arguments and their sum, for all `w` off a
closed discrete set and then for all `z` off a closed discrete set depending on `w`. -/
public theorem IsEllipticFunction.exists_mvPolynomial_eval_add_eq_zero
    (hf : L.IsEllipticFunction f) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P ≠ 0 ∧ ∀ᶠ w in codiscrete ℂ, ∀ᶠ z in codiscrete ℂ,
      MvPolynomial.eval ![f z, f w, f (z + w)] P = 0 := by
  by_contra h
  let x := fun p : ℂ × ℂ ↦ ![f p.2, f p.1, f (p.2 + p.1)]
  have hn (P : MvPolynomial (Fin 3) ℂ) (hp : P ≠ 0) :
      ∃ᶠ p in (codiscrete ℂ).curry (codiscrete ℂ), MvPolynomial.aeval (x p) P ≠ 0 := by
    apply not_eventually.mp
    rw [eventually_curry_iff]
    simp only [x, MvPolynomial.aeval_eq_eval]
    exact fun he ↦ h ⟨P, hp, he⟩
  obtain ⟨u, hu, hi⟩ := exists_ultrafilter_le_algebraicIndependent hn
  let K := Germ (u : Filter (ℂ × ℂ)) ℂ
  let g : Fin 2 → K := ![Germ.ofFun (℘[L] ∘ Prod.snd), Germ.ofFun (℘[L] ∘ Prod.fst)]
  let B := Algebra.adjoin ℂ (Set.range g)
  have hg (i : Fin 2) : IsAlgebraic B (g i) :=
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : B)
  -- Translation by each fixed w preserves the inner codiscrete filter.
  have ht : Tendsto (fun p : ℂ × ℂ ↦ p.2 + p.1) (u : Filter _) (codiscrete ℂ) := by
    refine (Tendsto.curry (f := fun w z : ℂ ↦ z + w) (.of_forall fun w s hs ↦ ?_)).mono_left hu
    have hpre := ((Homeomorph.addRight w).preimage_mem_codiscreteWithin (t := Set.univ)).mpr hs
    rwa [Set.preimage_univ] at hpre
  -- The independent triple lies in the closure of the two Weierstrass coordinates.
  have hind := AlgebraicIndependent.matroid_indep_iff.mpr hi.to_subtype_range
  have hs : Set.range (fun i ↦ (Germ.ofFun (fun p ↦ x p i) : K)) ⊆
      (AlgebraicIndependent.matroid ℂ K).closure (Set.range g) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    fin_cases i
    · exact hf.isAlgebraic_germ (tendsto_snd.mono_left (hu.trans curry_le_prod)) (hg 0)
    · exact hf.isAlgebraic_germ (tendsto_fst.mono_left (hu.trans curry_le_prod)) (hg 1)
    · exact hf.isAlgebraic_germ ht (isAlgebraic_weierstrassP_add_germ hu (hg 0) (hg 1))
  have hr := hind.cardinalMk_le_cRk_of_subset hs
  rw [Matroid.cRk_closure, Cardinal.mk_range_eq _ hi.injective] at hr
  have hle := hr.trans (((AlgebraicIndependent.matroid ℂ K).cRk_le_cardinalMk _).trans
    (Cardinal.mk_range_le (f := g)))
  norm_num at hle

end PeriodPair
