/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Unipotent.Approximation
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Unipotent.BesselApproximation
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Strong approximation for a graded unitary unipotent group

A finite adelic unipotent element can be matched by a rational unipotent element modulo
any open unitary level, even after conjugating the level. This allows one to choose rational
unipotent representatives for finite adelic Bessel terms. The same holds for the unipotent Bessel
group `TauCeti.besselU` of the split form of `diag(1, -N)`
(`TauCeti.exists_besselU_mem_conj_level`). The congruence statement is
`New.Filling.exists_besselU_approx` in `New/Spanning/Unfolding/BesselLevelStructure.lean`
of [lsernau/grh-lean at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {X : Type*} [Fintype X] [DecidableEq X] {s : ℕ} {N : E}

/-- The diagonal image of the rational graded unipotent group is dense in its finite adelic
points for a nondegenerate graded Hermitian form over a CM field. -/
theorem denseRange_gradedUnipotent_finiteAdele (hN : N ≠ 0) (hNstar : star N = N) :
    DenseRange (gradedUnipotent.map (X := X) (s := s) (N := N)
      (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm) :=
  denseRange_gradedUnipotent_map _ (FiniteAdeleRing.denseRange_algebraMap (𝓞 E) E)
    algebraMap_star_comm
    (by simpa only [map_ofNat] using (isUnit_iff_ne_zero.2 two_ne_zero).map (algebraMap E 𝔸ᶠ[E]))
    (isUnit_iff_ne_zero.2 hN) hNstar

/-- Match a finite adelic unipotent point by a rational one modulo a conjugated open level. -/
theorem exists_gradedUnipotent_mem_conj_level (hN : N ≠ 0) (hNstar : star N = N)
    (x : gradedUnipotent X s (algebraMap E 𝔸ᶠ[E] N))
    (y : unitaryGroupOf (gradedGram X s (algebraMap E 𝔸ᶠ[E] N)))
    {K : Subgroup (unitaryGroupOf (gradedGram X s (algebraMap E 𝔸ᶠ[E] N)))}
    (hK : IsOpen (K : Set (unitaryGroupOf (gradedGram X s (algebraMap E 𝔸ᶠ[E] N))))) :
    ∃ u : gradedUnipotent X s N,
      y⁻¹ * x.val⁻¹ * (gradedUnipotent.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm u).val * y ∈
        K := by
  let move (v : gradedUnipotent X s (algebraMap E 𝔸ᶠ[E] N)) := y⁻¹ * x.val⁻¹ * v.val * y
  have hopen := hK.preimage (f := move)
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  exact (denseRange_gradedUnipotent_finiteAdele hN hNstar).exists_mem_open hopen
    ⟨x, by simp [move, mul_assoc]⟩

section BesselU

variable {ϱ : ℕ}

/-- The diagonal image of the rational unipotent Bessel group of the split form of `diag(1, -N)`
is dense in its finite adelic points, for `N ≠ 0` self-adjoint in a CM field. -/
theorem denseRange_besselU_finiteAdele (hN : N ≠ 0) (hNstar : star N = N) :
    DenseRange (besselU.map (ϱ := ϱ) (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
      (map_middleGram (κ := X) (algebraMap E 𝔸ᶠ[E]) N)) :=
  denseRange_besselU_map _ (FiniteAdeleRing.denseRange_algebraMap (𝓞 E) E)
    algebraMap_star_comm
    (by simpa only [map_ofNat] using (isUnit_iff_ne_zero.2 two_ne_zero).map (algebraMap E 𝔸ᶠ[E]))
    (isUnit_iff_ne_zero.2 hN) hNstar

/-- Match a finite adelic point `x` of the unipotent Bessel group by a rational one modulo an
open subgroup `K` of the finite adelic unitary group conjugated by `y`: `y⁻¹ x⁻¹ u y ∈ K`. -/
theorem exists_besselU_mem_conj_level (hN : N ≠ 0) (hNstar : star N = N)
    (x : besselU ϱ (middleGram (κ := X) (algebraMap E 𝔸ᶠ[E] N)))
    (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (algebraMap E 𝔸ᶠ[E] N))))
    {K : Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (algebraMap E 𝔸ᶠ[E] N))))}
    (hK : IsOpen (K : Set (unitaryGroupOf
      (splitGram ϱ (middleGram (κ := X) (algebraMap E 𝔸ᶠ[E] N)))))) :
    ∃ u : besselU ϱ (middleGram (κ := X) N),
      y⁻¹ * x.val⁻¹ * (besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
        (map_middleGram (algebraMap E 𝔸ᶠ[E]) N) u).val * y ∈ K := by
  let move (v : besselU ϱ (middleGram (κ := X) (algebraMap E 𝔸ᶠ[E] N))) := y⁻¹ * x.val⁻¹ * v.val * y
  have hopen := hK.preimage (f := move)
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  exact (denseRange_besselU_finiteAdele hN hNstar).exists_mem_open hopen
    ⟨x, by simp [move, mul_assoc]⟩

end BesselU

end TauCeti
