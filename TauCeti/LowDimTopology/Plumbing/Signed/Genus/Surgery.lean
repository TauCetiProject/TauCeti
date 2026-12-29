/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Borromean.Basic
public import TauCeti.LowDimTopology.Plumbing.Signed.Genus.Homology
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Borromean.Homology

/-!
# Lattice homology is not the surgery cone for a vertex of genus one

For a plumbing tree of spheres, Zemke's theorem identifies completed lattice homology with Heegaard
Floer homology over `𝔽₂⟦U⟧` through the surgery complex of the plumbing link; for a single sphere
the comparison of the two complexes is `TauCeti.oneVertexCompletedCovectorHomologyEquiv`. This file
shows that the comparison fails for a single vertex of genus one with framing `-1`, for the lattice
homology defined by Némethi's genus-corrected weights
(`TauCeti.PlumbingGraph.genusLatticeHomology`).

The surgery side is the completed `(-1)`-surgery cone of the Borromean knot `B₁ ⊆ #² (S¹ × S²)`
(`TauCeti.borromeanSurgeryConeMap`), whose surgery is the circle bundle of Euler number `-1` over
the torus. Its homology is free (`TauCeti.borromeanSurgeryConeMapHomologyEquivOfLe`) of rank four
(`TauCeti.finrank_homology_mappingCone_borromeanSurgeryConeMap`). The lattice homology `ℍ` is
`R[U] ⊕ R[U] ⧸ (U)` (`TauCeti.genusLatticeHomologyOneVertexPlumbingNegOneGenusOneEquiv`), so its
base change `R⟦U⟧ ⊗ ℍ` has rank one and a nonzero class killed by `U`. The two `R⟦U⟧`-modules are
not isomorphic
(`TauCeti.isEmpty_genusLatticeHomology_linearEquiv_homology_mappingCone_borromeanSurgeryConeMap`).

The algebraic statement holds over every nontrivial commutative ring `R`, but the cone models the
surgery cone of the Borromean knot only for `R = 𝔽₂`: over `ℤ` the flip is not monomial up to
sign, so the model is valid only over `𝔽₂` (see `TauCeti.borromeanSurgeryConeMap`). So it is for
`R = 𝔽₂` that this compares lattice homology with Heegaard Floer homology; over other rings `R`
the right hand side is the same formula over `R`.

The boundary has a single torsion spinᶜ structure, so this is not repaired by restricting to a
summand. For graphs with vertices of positive genus, a comparison with Heegaard Floer homology has
to use the surgery complex instead of this lattice complex.

## Main results

* `TauCeti.isEmpty_genusLatticeHomology_linearEquiv_homology_mappingCone_borromeanSurgeryConeMap`:
  the lattice homology of the genus-one `(-1)`-vertex, base changed to `R⟦U⟧`, is not isomorphic to
  the homology of the completed surgery cone.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. RIMS **44** (2008),
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Example 4.2.4 (the genus-one `(-1)`-vertex).
* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 5.2 (circle
  bundles over surfaces).
* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962) (the comparison for trees of spheres).
-/

public section

open LinearMap TensorProduct

namespace TauCeti

/-- The map `R[U] ⊕ R[U] ⧸ (U) → R⟦U⟧ ⧸ (U)` reading the second summand over power series. -/
private noncomputable def torsionReading (R : Type*) [CommRing R] :
    (Polynomial R × (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R)})) →ₗ[Polynomial R]
      PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)} :=
  Submodule.liftQSpanSingleton (Polynomial.X : Polynomial R)
    (((Ideal.span {(PowerSeries.X : PowerSeries R)}).mkQ.restrictScalars (Polynomial R)) ∘ₗ
      Algebra.linearMap (Polynomial R) (PowerSeries R))
    (by simp [PowerSeries.algebraMap_apply']) ∘ₗ LinearMap.snd _ _ _

/-- The base change `R⟦U⟧ ⊗ ℍ` of the lattice homology of the genus-one `(-1)`-vertex has a nonzero
class killed by `U`: the generator of the summand `R[U] ⧸ (U)` of `ℍ`. -/
private theorem exists_ne_zero_smul_eq_zero_genusLatticeHomology_oneVertexPlumbing
    (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ z : PowerSeries R ⊗[Polynomial R] (oneVertexPlumbing (-1)).genusLatticeHomology
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R,
      z ≠ 0 ∧ (PowerSeries.X : PowerSeries R) • z = 0 := by
  let L := genusLatticeHomologyOneVertexPlumbingNegOneGenusOneEquiv R
  -- The generator of the summand `R[U] ⧸ (U)`, read in the base change of the lattice homology.
  let y := L.symm (0, Submodule.Quotient.mk 1)
  refine ⟨(1 : PowerSeries R) ⊗ₜ[Polynomial R] y, fun h => ?_, ?_⟩
  · have h1 := congrArg (LinearMap.liftBaseChange (PowerSeries R) (torsionReading R ∘ₗ
      L.toLinearMap)) h
    rw [map_zero, LinearMap.liftBaseChange_tmul, one_smul] at h1
    simp only [y, torsionReading, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.snd_apply, Submodule.liftQSpanSingleton_apply,
      Algebra.linearMap_apply, map_one, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at h1
    exact one_ne_zero h1
  · have hX : (Polynomial.X : Polynomial R) • y = 0 := by
      rw [← map_smul]
      simp [-Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
    -- The action of `X` on the base change is that of `X` on the lattice homology.
    have hXz : (PowerSeries.X : PowerSeries R) • ((1 : PowerSeries R) ⊗ₜ[Polynomial R] y) =
        1 ⊗ₜ ((Polynomial.X : Polynomial R) • y) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, PowerSeries.algebraMap_apply']
      simp [TensorProduct.smul_tmul']
    rw [hXz, hX, tmul_zero]

/-- **The lattice homology of the genus-one `(-1)`-vertex, base changed to `R⟦U⟧`, is not the
homology of its completed surgery cone.** On the left is `R⟦U⟧ ⊗ ℍ` for the lattice homology `ℍ`
with the genus-corrected weights of Némethi, and on the right the homology of the mapping cone of
`TauCeti.borromeanSurgeryConeMap` for the Borromean knot of genus one and framing `-1`. The first
has a nonzero class killed by `U`, and the second is a free module. For `R = 𝔽₂` the right hand
side is the homology of the completed surgery cone of the knot; for other `R` it is the same
formula over `R`, which does not model the knot, since the model is valid only over `𝔽₂`. -/
theorem isEmpty_genusLatticeHomology_linearEquiv_homology_mappingCone_borromeanSurgeryConeMap
    (R : Type*) [CommRing R] [Nontrivial R] :
    IsEmpty (PowerSeries R ⊗[Polynomial R]
        (oneVertexPlumbing (-1)).genusLatticeHomology
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R
      ≃ₗ[PowerSeries R]
        (mappingCone 0 0 (borromeanSurgeryConeMap R (Fin 1) (-1))).homology
          (mappingCone_zero_zero_comp_self _)) := by
  refine ⟨fun F => ?_⟩
  let E := borromeanSurgeryConeMapHomologyEquivOfLe R (ι := Fin 1) (n := -1) 1
    (by norm_num) (by simp)
  obtain ⟨z, hz0, hz⟩ := exists_ne_zero_smul_eq_zero_genusLatticeHomology_oneVertexPlumbing R
  -- The homology of the surgery cone is free, so it has no nonzero class killed by `U`.
  refine hz0 (F.injective (E.injective (funext fun i => ?_)))
  have h := congrFun (congrArg (fun x => E (F x)) hz) i
  simp only [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h ⊢
  exact PowerSeries.X_mul_cancel (h.trans (mul_zero _).symm)

end TauCeti
