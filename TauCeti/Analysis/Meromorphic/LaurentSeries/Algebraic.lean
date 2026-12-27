/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.PowerSubstitution
import TauCeti.Analysis.Meromorphic.Ramification
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.Order.Filter.Germ.Polynomial
import TauCeti.RingTheory.Polynomial.Radical
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Algebraic Laurent series converge

Laurent expansion embeds the field of meromorphic germs at `0 ∈ ℂ` into the field `ℂ⸨X⸩` of formal
Laurent series. This file proves that its image is algebraically closed in `ℂ⸨X⸩`: a formal series
that is a root of a nonzero polynomial with convergent coefficients converges
(`TauCeti.meromorphicGerms.mem_range_laurentSeries_of_isRoot`). So a polynomial over the
meromorphic germs that splits over `ℂ⸨X⸩` already splits
(`TauCeti.meromorphicGerms.splits_of_splits_map_laurentSeries`). These statements allow formal
operations on expansions that are not continuous, such as a field automorphism of `ℂ` applied to
the coefficients: algebraic relations survive the operation, and they bring convergence with them.

The proof is Puiseux's theorem over the meromorphic germs
(`TauCeti.meromorphicGerms.exists_splits_map_pullbackPow`): every polynomial splits after a
substitution `z ↦ z ^ n`. A formal root `ψ` of it is then such that `ψ (z ^ n)` is one of the
convergent roots, and a series converges if it does after this substitution. The theorem for germs
is deduced from its analytic form for monic polynomials with analytic coefficients,
`TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow`.

## Main results

* `TauCeti.meromorphicGerms.exists_splits_map_pullbackPow`: Puiseux's theorem for germs.
* `TauCeti.meromorphicGerms.mem_range_laurentSeries_of_isRoot`: algebraic Laurent series converge.
* `TauCeti.meromorphicGerms.splits_of_splits_map_laurentSeries`: splitting descends from formal
  Laurent series to meromorphic germs.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, GTM 81, §8 (Puiseux expansions).
-/

public section

open Filter Metric Polynomial Topology UniqueFactorizationMonoid
open TauCeti.Polynomial (monicOfCoeff)
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

/-- If functions near `0` represent the coefficients of a monic separable polynomial over the
meromorphic germs, then their discriminant has no zeros in a punctured neighbourhood of `0`. -/
private theorem eventually_discr_ne_zero {q : (meromorphicGerms ℂ 0)[X]} (hq : q.Monic)
    (hsep : q.Separable) {Q : (ℂ → ℂ)[X]} (hQ : Q.Monic)
    (h : q.map (Subring.subtype _) = Q.map (Germ.coeRingHom (𝓝[≠] (0 : ℂ)))) :
    ∀ᶠ y in 𝓝[≠] (0 : ℂ), Q.discr y ≠ 0 := by
  have hcoe : ((q.discr : meromorphicGerms ℂ 0) : Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      (Q.discr : ℂ → ℂ) := by
    have := congrArg Polynomial.discr h
    simpa only [hq.discr_map, hQ.discr_map, Subring.subtype_apply, Germ.coe_coeRingHom] using this
  refine (coe_mem_meromorphicGerms.mp (hcoe ▸ q.discr.property)).germ_ne_zero_iff.mp ?_
  rw [← hcoe]
  exact (Subring.coe_eq_zero_iff _).not.mpr (hq.discr_ne_zero_iff.mpr hsep)

/-- A monic separable polynomial of degree `d` whose coefficients are germs of analytic functions
splits after the substitution `z ↦ z ^ n` whenever `d !` divides `n`. -/
private theorem splits_map_pullbackPow_of_order_nonneg {q : (meromorphicGerms ℂ 0)[X]}
    (hq : q.Monic) (hsep : q.Separable) (h : ∀ i, 0 ≤ order (q.coeff i)) {n : ℕ+}
    (hn : q.natDegree.factorial ∣ n) :
    (q.map (pullbackPow n).toRingHom).Splits := by
  choose g hg hgq using fun i ↦ order_nonneg_iff_exists_analyticAt.mp (h i)
  set d := q.natDegree with hd
  -- a polynomial over functions representing `q`
  let Q : (ℂ → ℂ)[X] := monicOfCoeff fun i : Fin d ↦ g i
  have hQq : q.map (Subring.subtype _) = Q.map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) := by
    rw [← TauCeti.Polynomial.monicOfCoeff_coeff hq hd.symm]
    simp only [Q, TauCeti.Polynomial.map_monicOfCoeff, ← hgq, Subring.subtype_apply, coe_mk,
      Germ.coe_coeRingHom]
  have hQm : Q.Monic := TauCeti.Polynomial.monic_monicOfCoeff _
  have hF (y : ℂ) : Q.map (Pi.evalRingHom _ y) = monicOfCoeff fun i : Fin d ↦ g i y :=
    TauCeti.Polynomial.map_monicOfCoeff _ _
  have hdisc := eventually_discr_ne_zero hq hsep hQm hQq
  obtain ⟨R, hR, hball⟩ : ∃ R > 0, ∀ y ∈ ball (0 : ℂ) R,
      (∀ i : Fin d, AnalyticAt ℂ (g i) y) ∧ (y ≠ 0 → Q.discr y ≠ 0) :=
    Metric.eventually_nhds_iff_ball.mp <|
      (eventually_all.mpr fun i : Fin d ↦ (hg i).eventually_analyticAt).and
        (eventually_nhdsWithin_iff.mp hdisc)
  have hR1 : 0 < min 1 R := lt_min one_pos hR
  obtain ⟨u, hu, hfac, -⟩ := TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow
    (F := fun y ↦ Q.map (Pi.evalRingHom _ y)) (c := 0) (R := R) (R' := min 1 R) (d := d)
    (n := n) (fun i hi y hy ↦ by
      simpa [Q, TauCeti.Polynomial.coeff_monicOfCoeff _ (⟨i, hi⟩ : Fin d)] using
        (hball y hy).1 ⟨i, hi⟩)
    (fun y _ ↦ hQm.map _) (fun y _ ↦ by rw [hF, TauCeti.Polynomial.natDegree_monicOfCoeff])
    (fun y hy hy0 ↦ (hQm.map _).discr_ne_zero_iff.mp <| by
      rw [hQm.discr_map]
      exact (hball y hy).2 hy0) n.ne_zero
    ((pow_le_of_le_one hR1.le (min_le_left _ _) n.ne_zero).trans (min_le_right _ _)) hn
  have huan (i : Fin d) : AnalyticAt ℂ (u i) 0 := hu i 0 (mem_ball_self hR1)
  suffices q.map (pullbackPow n).toRingHom =
      ∏ i, (X - C (mk (u i) (huan i).meromorphicAt)) by
    rw [this]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C _
  refine map_injective _ (Subring.subtype_injective (meromorphicGerms ℂ 0)) ?_
  have hl : (q.map (pullbackPow n).toRingHom).map (Subring.subtype _) =
      (monicOfCoeff fun i : Fin d ↦ fun ζ ↦ g i (ζ ^ (n : ℕ))).map
        (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) := by
    conv_lhs => rw [← TauCeti.Polynomial.monicOfCoeff_coeff hq hd.symm]
    simp [TauCeti.Polynomial.map_monicOfCoeff, ← hgq]
  have hr : (∏ i, (X - C (mk (u i) (huan i).meromorphicAt))).map (Subring.subtype _) =
      (∏ i, (X - C (u i)) : (ℂ → ℂ)[X]).map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) := by
    simp [Polynomial.map_prod]
  rw [hl, hr, Germ.map_coeRingHom_eq_map_coeRingHom_iff]
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hR1)] with ζ hζ
  simpa [hF, TauCeti.Polynomial.map_monicOfCoeff, Polynomial.map_prod] using hfac ζ hζ

/-- **Puiseux's theorem for meromorphic germs.** Every polynomial over the field of meromorphic
germs at `0` splits after the substitution `z ↦ z ^ n`, for some `n ≥ 1`. -/
theorem exists_splits_map_pullbackPow (p : (meromorphicGerms ℂ 0)[X]) :
    ∃ n : ℕ+, (p.map (pullbackPow n).toRingHom).Splits := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨1, by simp⟩
  have : CharZero (meromorphicGerms ℂ 0) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (meromorphicGerms ℂ 0)).injective
  -- pass to the radical, which is separable, and scale the roots to remove the poles
  set q := radical p
  have hqm : q.Monic := monic_radical p
  have hqs : q.Separable := PerfectField.separable_iff_squarefree.mpr squarefree_radical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ Finset.range q.natDegree, ∀ m ≥ N,
      0 ≤ order (coordinate 0 ^ m * q.coeff i) :=
    ((Finset.eventually_all _).mpr fun i _ ↦
      eventually_forall_ge_atTop.mpr (eventually_order_coordinate_pow_mul_nonneg _)).exists
  have hs : coordinate (0 : ℂ) ^ N ≠ 0 := pow_ne_zero N (coordinate_ne_zero 0)
  have hord (i : ℕ) : 0 ≤ order ((q.scaleRoots (coordinate 0 ^ N)).coeff i) := by
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with hi | rfl | hi
    · rw [mul_comm, ← pow_mul]
      exact hN i (Finset.mem_range.mpr hi) _ (Nat.le_mul_of_pos_right N (Nat.sub_pos_of_lt hi))
    · simp [hqm.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt hi]
  let n : ℕ+ := ⟨q.natDegree.factorial, q.natDegree.factorial_pos⟩
  have hsplit := splits_map_pullbackPow_of_order_nonneg ((monic_scaleRoots_iff _).mpr hqm)
    (hqs.scaleRoots hs.isUnit) hord (n := n) (by rw [natDegree_scaleRoots]; exact dvd_rfl)
  refine ⟨n, ?_⟩
  have hs' : (pullbackPow n).toRingHom (coordinate (0 : ℂ) ^ N) ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have hqsplit : (q.map (pullbackPow n).toRingHom).Splits := by
    have := hsplit.scaleRoots ((pullbackPow n).toRingHom (coordinate 0 ^ N))⁻¹
    rwa [map_scaleRoots _ _ _ (by simp [hqm.leadingCoeff]), ← scaleRoots_mul,
      mul_inv_cancel₀ hs', scaleRoots_one] at this
  obtain ⟨m, hm⟩ := (exists_dvd_pow_iff_radical_dvd hp).mpr (dvd_refl q)
  refine (hqsplit.pow m).of_dvd ((hqm.map _).pow m).ne_zero ?_
  rw [← Polynomial.map_pow]
  exact map_dvd _ hm

/-- **Algebraic Laurent series converge.** A formal Laurent series over `ℂ` that is a root of a
nonzero polynomial whose coefficients are expansions of meromorphic germs at `0` is itself the
expansion of a meromorphic germ. -/
theorem mem_range_laurentSeries_of_isRoot {p : (meromorphicGerms ℂ 0)[X]} (hp : p ≠ 0) {ψ : ℂ⸨X⸩}
    (hψ : (p.map (laurentSeries 0).toRingHom).IsRoot ψ) :
    ψ ∈ (laurentSeries (𝕜 := ℂ) 0).toRingHom.range := by
  obtain ⟨n, hn⟩ := exists_splits_map_pullbackPow p
  -- `ψ (z ^ n)` is a root of a split polynomial, so it converges
  obtain ⟨φ, hφ⟩ : LaurentSeries.expand ℂ n ψ ∈ (laurentSeries (𝕜 := ℂ) 0).toRingHom.range := by
    refine hn.mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hp) ?_
    have hcomp : (laurentSeries (𝕜 := ℂ) 0).toRingHom.comp (pullbackPow n).toRingHom =
        (LaurentSeries.expand ℂ n).toRingHom.comp (laurentSeries 0).toRingHom :=
      RingHom.ext fun φ ↦ laurentSeries_pullbackPow n φ
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    exact hψ.map (f := (LaurentSeries.expand ℂ n).toRingHom)
  -- and so do its coefficients of index divisible by `n`
  refine ⟨contract n φ 0, ?_⟩
  ext k
  have hφ' : laurentSeries 0 φ = LaurentSeries.expand ℂ n ψ := by simpa using hφ
  simp [hφ']

/-- A polynomial over the field of meromorphic germs at `0` whose image over the formal Laurent
series splits already splits. -/
theorem splits_of_splits_map_laurentSeries {p : (meromorphicGerms ℂ 0)[X]}
    (hp : (p.map (laurentSeries 0).toRingHom).Splits) : p.Splits := by
  refine hp.of_splits_map _ fun ψ hψ ↦ ?_
  have hp0 := ne_zero_of_mem_roots hψ
  exact mem_range_laurentSeries_of_isRoot (fun h ↦ hp0 (by rw [h, Polynomial.map_zero]))
    (isRoot_of_mem_roots hψ)

end TauCeti.meromorphicGerms
