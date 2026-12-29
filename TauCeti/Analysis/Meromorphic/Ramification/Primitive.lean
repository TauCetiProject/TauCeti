/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Ramification
import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.RingTheory.RootsOfUnity.PowFiber

/-!
# Primitive Laurent expansions of parametrized branches

Consider a meromorphic parametrization `z ↦ (z ^ d, g z)` near the origin. If it is
injective on a punctured neighbourhood, then the Laurent expansion of `g` generates
the full extension of formal Laurent series in `z` over those in `z ^ d`, provided the
coefficient field has a primitive `d`-th root of unity.

Indeed the Kummer automorphisms act on Laurent expansions by rescaling the variable.
Equality after rescaling can be tested on a punctured neighbourhood by injectivity of
Laurent expansion. Thus injectivity of the parametrization rules out every nonidentity
element of the stabilizer. The same comparison detects when two parametrizations
have conjugate Laurent expansions.
-/

public section

open Filter IntermediateField Set Topology
open scoped LaurentSeries

open TauCeti TauCeti.meromorphicGerms TauCeti.meromorphicGerms.Ramified

namespace MeromorphicAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : ℕ+} {f g : 𝕜 → 𝕜}

private theorem kummer_toLaurentLevel_eq_iff (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0)
    (η : rootsOfUnity (d : ℕ) 𝕜) :
    LaurentSeries.Level.kummer 𝕜 d η (toLaurentLevel 𝕜 d (.ofGerm (mk f hf))) =
      toLaurentLevel 𝕜 d (.ofGerm (mk g hg)) ↔
        (fun z ↦ f (η • z)) =ᶠ[𝓝[≠] 0] g := by
  simp only [rootsOfUnity.smul_eq_mul]
  rw [← toLaurentLevel_kummer, (toLaurentLevel 𝕜 d).injective.eq_iff,
    ← (ringEquivGerm 𝕜 d).injective.eq_iff, ringEquivGerm_kummer, ringEquivGerm_ofGerm,
    ringEquivGerm_ofGerm, rescale_mk, mk_eq_mk_iff]

variable [HasEnoughRootsOfUnity 𝕜 (d : ℕ)]

/-- Two Laurent expansions have the same minimal polynomial over the unramified base
exactly when the meromorphic functions agree near zero after a deck transformation. -/
theorem minpoly_toLaurentLevel_eq_iff (hg : MeromorphicAt g 0) (hf : MeromorphicAt f 0) :
    minpoly 𝕜⸨X⸩ (toLaurentLevel 𝕜 d (.ofGerm (mk g hg))) =
      minpoly 𝕜⸨X⸩ (toLaurentLevel 𝕜 d (.ofGerm (mk f hf))) ↔
        ∃ η : rootsOfUnity (d : ℕ) 𝕜, (fun z ↦ f (η • z)) =ᶠ[𝓝[≠] 0] g := by
  rw [Normal.minpoly_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨η, rfl⟩ := LaurentSeries.Level.kummer_surjective σ
    exact ⟨η, (kummer_toLaurentLevel_eq_iff hf hg η).1 hσ⟩
  · rintro ⟨η, hη⟩
    exact ⟨LaurentSeries.Level.kummer 𝕜 d η, (kummer_toLaurentLevel_eq_iff hf hg η).2 hη⟩

/-- If `g` separates points above the same value of `z ^ d` on a punctured neighbourhood,
its Laurent expansion generates the ramified Laurent series field. -/
theorem adjoin_toLaurentLevel_eq_top_of_injOn (hg : MeromorphicAt g 0)
    {s : Set 𝕜} (hs : s ∈ 𝓝[≠] (0 : 𝕜))
    (hinj : InjOn (fun z ↦ (z ^ (d : ℕ), g z)) s) :
    𝕜⸨X⸩⟮toLaurentLevel 𝕜 d (.ofGerm (mk g hg))⟯ = ⊤ := by
  rw [← fixingSubgroup_eq_bot_iff, fixingSubgroup_adjoin_simple, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  obtain ⟨η, rfl⟩ := LaurentSeries.Level.kummer_surjective σ
  have he := (kummer_toLaurentLevel_eq_iff hg hg η).1 (MulAction.mem_stabilizer_iff.mp hσ)
  have ht : Tendsto (fun z : 𝕜 ↦ η • z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa only [rootsOfUnity.smul_eq_mul, mul_zero] using
      (continuous_const_mul ((η : 𝕜ˣ) : 𝕜)).continuousAt.tendsto_nhdsNE (x := 0)
        (mul_right_injective₀ (η : 𝕜ˣ).ne_zero)
  obtain ⟨z, heq, hz, hηz, hz₀⟩ := (he.and ((eventually_mem_set.mpr hs).and
    ((ht.eventually (eventually_mem_set.mpr hs)).and self_mem_nhdsWithin))).exists
  have hfix : η • z = z := hinj hηz hz (Prod.ext (rootsOfUnity.smul_pow η z) heq)
  have this : η ∈ MulAction.stabilizer (rootsOfUnity (d : ℕ) 𝕜) z :=
    MulAction.mem_stabilizer_iff.mpr hfix
  rw [stabilizer_rootsOfUnity_of_ne_zero hz₀, Subgroup.mem_bot] at this
  rw [this, map_one]

/-- The minimal polynomial of an injectively parametrized branch has degree exactly the
exponent of the base coordinate. -/
theorem natDegree_minpoly_toLaurentLevel_of_injOn (hg : MeromorphicAt g 0)
    {s : Set 𝕜} (hs : s ∈ 𝓝[≠] (0 : 𝕜))
    (hinj : InjOn (fun z ↦ (z ^ (d : ℕ), g z)) s) :
    (minpoly 𝕜⸨X⸩ (toLaurentLevel 𝕜 d (.ofGerm (mk g hg)))).natDegree = d := by
  exact ((Field.primitive_element_iff_minpoly_natDegree_eq _ _).mp
    (adjoin_toLaurentLevel_eq_top_of_injOn hg hs hinj)).trans
      ((LaurentSeries.Level.powerBasis 𝕜 d).finrank.trans
        (LaurentSeries.Level.powerBasis_dim 𝕜 d))

end MeromorphicAt
