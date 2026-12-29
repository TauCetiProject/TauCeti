/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Ramification.Polynomial
public import TauCeti.Analysis.Meromorphic.Ramification.Primitive
public import TauCeti.Analysis.Polynomial.SimpleRoots.Parametrization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Formal factors from the components of a root covering

Each parametrization from `TauCeti.Polynomial.exists_analyticOnNhd_isRoot_components`
determines a minimal polynomial over the formal Laurent series field in the base variable.
Its degree is the number of sheets of that component. Two equal minimal polynomials would
give, after a rotation, equal branches on a punctured neighbourhood, hence a common point
of the components. The distinct factors account for the whole polynomial by degree.

See Forster, *Lectures on Riemann Surfaces*, §8, for the geometric interpretation of
Puiseux expansions.
-/

public section

open Filter Metric Polynomial Set Topology
open scoped LaurentSeries

namespace TauCeti.Polynomial

open meromorphicGerms meromorphicGerms.Ramified

variable {V : Set (↥(ball (0 : ℂ) 1 \ {0}) × ℂ)}

private theorem natDegree_minpoly_of_component {i : ConnectedComponents ↥V} {d : ℕ+}
    {g : ℂ → ℂ} (hg : MeromorphicAt g 0)
    (h : ↥(ball (0 : ℂ) 1 \ {0}) ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {i} : Set ↥V))
    (hh : ∀ z, (h z).val.val = (puncturedDiscPow d.ne_zero z, g z)) :
    (minpoly ℂ⸨X⸩ (toLaurentLevel ℂ d (.ofGerm (mk g hg)))).natDegree = d := by
  apply hg.natDegree_minpoly_toLaurentLevel_of_injOn
    (sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ one_pos) {0})
  intro z hz w hw heq
  have he : h ⟨z, hz⟩ = h ⟨w, hw⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hh, hh]
    rw [Prod.mk.injEq] at heq
    refine Prod.ext (Subtype.ext ?_) heq.2
    simpa only [coe_puncturedDiscPow_apply] using heq.1
  exact congrArg Subtype.val (h.injective he)

private theorem eq_component_of_minpoly_eq {i j : ConnectedComponents ↥V} {d e : ℕ+}
    {g f : ℂ → ℂ} (hg : MeromorphicAt g 0) (hf : MeromorphicAt f 0)
    (h : ↥(ball (0 : ℂ) 1 \ {0}) ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {i} : Set ↥V))
    (k : ↥(ball (0 : ℂ) 1 \ {0}) ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {j} : Set ↥V))
    (hh : ∀ z, (h z).val.val = (puncturedDiscPow d.ne_zero z, g z))
    (hk : ∀ z, (k z).val.val = (puncturedDiscPow e.ne_zero z, f z))
    (he : minpoly ℂ⸨X⸩ (toLaurentLevel ℂ d (.ofGerm (mk g hg))) =
      minpoly ℂ⸨X⸩ (toLaurentLevel ℂ e (.ofGerm (mk f hf)))) : i = j := by
  have hde : d = e := PNat.coe_injective <| by
    rw [← natDegree_minpoly_of_component hg h hh, ← natDegree_minpoly_of_component hf k hk, he]
  subst e
  obtain ⟨η, hη⟩ := (hg.minpoly_toLaurentLevel_eq_iff hf).mp he
  obtain ⟨z, hz, heq⟩ := ((eventually_mem_set.mpr
    (sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ one_pos) {0})).and hη).exists
  let w : ↥(ball (0 : ℂ) 1 \ {0}) := ⟨z, hz⟩
  have he' : (k (η • w)).val = (h w).val := by
    apply Subtype.ext
    rw [hh, hk]
    refine Prod.ext (Subtype.ext ?_) ?_
    · simpa only [coe_puncturedDiscPow_apply, coe_rootsOfUnity_smul_puncturedDisc] using
        rootsOfUnity.smul_pow η (w : ℂ)
    · rw [coe_rootsOfUnity_smul_puncturedDisc]
      exact heq
  have hi : ConnectedComponents.mk (h w).val = i := (h w).property
  have hj : ConnectedComponents.mk (k (η • w)).val = j := (k (η • w)).property
  rwa [he', hi] at hj

/-- **Formal factorization by connected components.** Given the charts of
`exists_analyticOnNhd_isRoot_components`, take the Laurent expansion of each second
coordinate in its own ramified level. Their minimal polynomials over the base Laurent
series field are distinct, have degrees the corresponding sheet counts, and multiply to
the Laurent expansion of the family. Only meromorphicity at the centre is needed once
the charts are available. The product is empty in degree zero. -/
theorem monicOfCoeff_eq_finprod_minpoly_of_components {F : ℂ → ℂ[X]} {n : ℕ}
    (hc : ∀ i : Fin n, MeromorphicAt (fun s ↦ (F s).coeff i) 0)
    (hm : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, (F s).Monic)
    (hn : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, (F s).natDegree = n) :
    let V : Set (↥(ball (0 : ℂ) 1 \ {0}) × ℂ) := {q | (F q.1).IsRoot q.2}
    ∀ [Finite (ConnectedComponents ↥V)] (d : ConnectedComponents ↥V → ℕ+)
      (g : ConnectedComponents ↥V → ℂ → ℂ) (hg : ∀ i, MeromorphicAt (g i) 0),
      (∑ᶠ i, (d i : ℕ)) = n →
      ∀ h : ∀ i, ↥(ball (0 : ℂ) 1 \ {0}) ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {i} : Set ↥V),
      (∀ i z, (h i z).val.val = (puncturedDiscPow (d i).ne_zero z, g i z)) →
      let m := fun i ↦ minpoly ℂ⸨X⸩ (toLaurentLevel ℂ (d i) (.ofGerm (mk (g i) (hg i))))
      Function.Injective m ∧ (∀ i, (m i).natDegree = d i) ∧
        (monicOfCoeff fun i : Fin n ↦ laurentSeries 0 (mk (fun s ↦ (F s).coeff i) (hc i))) =
          ∏ᶠ i, m i := by
  intro V _ d g hg hsum h hh m
  have hinj : Function.Injective m := fun i j he ↦
    eq_component_of_minpoly_eq (hg i) (hg j) (h i) (h j) (hh i) (hh j) he
  have hdeg (i) : (m i).natDegree = d i := natDegree_minpoly_of_component (hg i) (h i) (hh i)
  refine ⟨hinj, hdeg, ?_⟩
  let := Fintype.ofFinite (ConnectedComponents ↥V)
  have hmon (i) : (m i).Monic := minpoly.monic (IsIntegral.of_finite _ _)
  let M (i) : MonicIrreducible ℂ⸨X⸩ :=
    ⟨m i, hmon i, minpoly.irreducible (IsIntegral.of_finite _ _)⟩
  rw [finprod_eq_prod_of_fintype]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ ↦ hmon i)
    (monic_monicOfCoeff _) (Fintype.prod_dvd_of_coprime ?_ ?_) ?_
  · intro i j hij
    exact isCoprime_of_monicIrreducible_ne (p := M i) (q := M j) fun he ↦
      hij (hinj (congrArg Subtype.val he))
  · intro i
    refine minpoly_toLaurentLevel_dvd_monicOfCoeff (c := fun i s ↦ (F s).coeff i) hc (hg i) ?_
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ one_pos) {0}] with z hz
    have hp := (pow_mem_ball_zero_one_diff_singleton_iff (d i).ne_zero).2 hz
    rw [monicOfCoeff_coeff (hm _ hp) (hn _ hp)]
    have hr := (h i ⟨z, hz⟩).val.property
    rw [hh] at hr
    simpa only [V, mem_ofPred_eq, coe_puncturedDiscPow_apply] using hr
  · rw [natDegree_monicOfCoeff, natDegree_prod_of_monic _ _ (fun i _ ↦ hmon i)]
    simpa only [hdeg, finsum_eq_sum_of_fintype] using hsum.ge

end TauCeti.Polynomial
