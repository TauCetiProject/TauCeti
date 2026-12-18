/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.PointTwist
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.LineBundle.Zeros

/-!
# Vanishing of first cohomology for high point twists of a line bundle

On a compact connected Riemann surface of analytic genus `g`, a holomorphic line bundle `L`
has trivial first Čech cohomology when `χ(L) = h⁰(L) - h¹(L) ≥ g`. Indeed, if `h¹(L) > 0`,
then `h⁰(L) > 0`. The zeros of a nonzero section present the sheaf of sections as a divisor
sheaf. Riemann–Roch gives the degree of this divisor as `χ(L) + g - 1 ≥ 2g - 1`, so divisor
vanishing gives a contradiction. This also covers the case `χ(L) = g = 0`.

Each point twist raises `χ` by one. Thus `H¹(L((n + 1) p)) = 0` as soon as
`χ(L) + n + 1 ≥ g`, with the same bound for every point `p`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16–17.
-/

public section

open Bundle CategoryTheory Filter Module Opposite
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  (L : X → Type) [TopologicalSpace (TotalSpace ℂ L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle ℂ L] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [VectorBundle ℂ ℂ L]
  [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)]

local instance : IsManifold 𝓘(ℂ) ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance

/-- If the Euler characteristic of a holomorphic line bundle is at least the analytic genus,
its first Čech cohomology vanishes. -/
theorem subsingleton_holomorphicSectionCechCohomology_one_of_analyticGenus_le
    (hχ : (analyticGenus X : ℤ) ≤
      (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1)) :
    Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1) := by
  apply (Module.finrank_zero_iff (R := ℂ)).mp
  by_contra h₁
  have h₀ : 0 < finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op ⊤)) := by omega
  rw [holomorphicSectionSheaf.obj_eq] at h₀
  obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h₀
  let e := holomorphicBundleSections.topEquivContMDiffSection 𝓘(ℂ) ℂ L
  have hne : ∃ x, e s x ≠ 0 := by
    by_contra! h
    exact (e.map_ne_zero_iff.mpr hs) (ContMDiffSection.ext h)
  have : ConnectedSpace X := ConnectedSpace.mk (toPreconnectedSpace := inferInstance)
    (hne.elim fun x _ ↦ ⟨x⟩)
  obtain ⟨D, _, ⟨i⟩⟩ := exists_divisorSheaf_iso_of_section (σ := ⇑(e s))
    ((e s).contMDiff.of_le (by simp)) hne
  let j := (sheafToPresheaf _ _).mapIso i
  have hglobal : finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op ⊤)) =
      finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) :=
    (j.app (op ⊤)).toLinearEquiv.finrank_eq
  have hcoh : finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1) =
      finrank ℂ (divisorCechCohomology D 1) :=
    ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).mapIso j).toLinearEquiv.finrank_eq
  rw [hglobal, hcoh, finrank_divisorSheaf_euler_characteristic] at hχ
  have hv : Subsingleton (divisorCechCohomology D 1) :=
    subsingleton_divisorCechCohomology_one_of_degree_gt (by omega)
  exact h₁ (hcoh.trans ((Module.finrank_zero_iff (R := ℂ)).mpr hv))

/-- Twisting a line bundle at a point `n + 1` times kills first Čech cohomology once
`χ(L) + n + 1 ≥ g`. For a bundle of degree `d` this is the bound `d + n + 1 > 2g - 2`. -/
theorem subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist (p : X) {n : ℕ}
    (hn : (analyticGenus X : ℤ) ≤
      (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1) + (n + 1)) :
    Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ
      (iteratedPointTwistCore ℂ L p n).Fiber 1) := by
  apply subsingleton_holomorphicSectionCechCohomology_one_of_analyticGenus_le
  rwa [holomorphicSectionCechCohomology.finrank_iteratedPointTwist_euler_characteristic,
    finrank_self, Nat.cast_one, mul_one]

/-- For all sufficiently large `n`, the first Čech cohomology of `L((n + 1) p)` vanishes
simultaneously for every point `p`. -/
theorem eventually_subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist :
    ∀ᶠ n : ℕ in atTop, ∀ p : X, Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ
      (iteratedPointTwistCore ℂ L p n).Fiber 1) := by
  refine eventually_atTop.mpr ⟨analyticGenus X +
    finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1), fun n hn p ↦ ?_⟩
  exact subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist L p (by omega)

end TauCeti.RiemannSurface
