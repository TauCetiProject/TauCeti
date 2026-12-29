/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Ramification
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.Order.Filter.Germ.Polynomial

/-!
# Polynomial factors from ramified meromorphic roots

A meromorphic root after a power substitution gives a factor of the original monic
polynomial over the base Laurent series field. This lets one pass from a root on a
punctured neighbourhood to a formal factor without choosing roots for the other factors.
-/

public section

open Filter Polynomial Topology
open scoped LaurentSeries

namespace TauCeti.Polynomial

open meromorphicGerms meromorphicGerms.Ramified

/-- A root equation after power substitution on a punctured neighbourhood yields divisibility
over the Laurent series field in the original variable. The coefficients and the chosen root
may have poles at zero. -/
theorem minpoly_toLaurentLevel_dvd_monicOfCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} {c : Fin n → 𝕜 → 𝕜} (hc : ∀ i, MeromorphicAt (c i) 0)
    {d : ℕ+} {g : 𝕜 → 𝕜} (hg : MeromorphicAt g 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), (monicOfCoeff fun i ↦ c i (z ^ (d : ℕ))).IsRoot (g z)) :
    minpoly 𝕜⸨X⸩ (toLaurentLevel 𝕜 d (.ofGerm (mk g hg))) ∣
      monicOfCoeff fun i ↦ laurentSeries 0 (mk (c i) (hc i)) := by
  let P := monicOfCoeff fun i ↦ mk (c i) (hc i)
  have he : (P.map (pullbackPow d).toRingHom).eval (mk g hg) = 0 := by
    let Q := monicOfCoeff fun i z ↦ c i (z ^ (d : ℕ))
    have hQ : (P.map (pullbackPow d).toRingHom).map (meromorphicGerms 𝕜 0).subtype =
        Q.map (Germ.coeRingHom (𝓝[≠] (0 : 𝕜))) := by
      simp [P, Q, map_monicOfCoeff]
    apply (meromorphicGerms 𝕜 0).subtype_injective
    rw [← eval_map_apply, hQ, Subring.subtype_apply, coe_mk, eval_map, map_zero]
    have h := Germ.eval₂_coeRingHom_comp_coe (𝓝[≠] (0 : 𝕜)) (RingHom.id _) Q g
    rw [RingHom.comp_id] at h
    rw [h, ← Germ.coe_zero, Germ.coe_eq]
    simpa only [Q, RingHom.comp_id, map_monicOfCoeff, Pi.evalRingHom_apply, EventuallyEq,
      Pi.zero_apply, IsRoot.def] using hr
  let φ := (toLaurentLevel 𝕜 d).comp (ringEquivGerm 𝕜 d).symm.toRingHom
  have hφ (a : meromorphicGerms 𝕜 0) :
      φ (pullbackPow d a) = algebraMap 𝕜⸨X⸩ (LaurentSeries.Level 𝕜 d) (laurentSeries 0 a) := by
    rw [← toLaurentLevel_algebraMap, ← ringEquivGerm_algebraMap]
    simp only [φ, RingHom.comp_apply, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  apply minpoly.dvd
  rw [aeval_def, eval₂_eq_eval_map]
  have hm := congrArg φ he
  rw [← eval_map_apply, map_zero] at hm
  simp only [P, map_monicOfCoeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hφ] at hm
  simpa only [map_monicOfCoeff, φ, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    ringEquivGerm_symm_apply] using hm

end TauCeti.Polynomial
