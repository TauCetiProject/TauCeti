/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration.TopColumn
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic

/-!
# The trivial fibration over a sphere in DG Morse homology

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`S^{m+2}`, with its maximum at the north pole `p = v`, of index `m + 2`, and its minimum at the
south pole, of index `0`. Let `S` be a twisting chain system on its trajectory spaces, evaluated
into the Moore loops of `Y` at `y₀` through a map `θ` sending both critical points to `y₀`.

The critical points have indices `0` and `m + 2`, never consecutive, so the augmented
Barraud–Cornea cocycle vanishes and every critical point is a cycle of the free complex
`R ⊗ ⟨Crit f⟩` of the augmented cocycle
(`d_twistedCochainComplexGenerator_eq_zero_sphereHeight`).
The north pole with coefficient `1` generates the top-degree homology of this complex, the Morse
counterpart of the fundamental class `[S^{m+2}]`; its identification with the singular fundamental
class is not made here.

Take as coefficients the DG local system `C_*(F')` of the trivial fibration `Y × F → Y`
(`TauCeti.fibrationLocalSystem`), the chains on the fibre of its Moore-path replacement, which
transport by a quasi-isomorphism to the chains `C_*(F)` on the fibre `{y₀} × F`, on which the loops
act through their augmentation. For every cycle `α` of `C_*(F)` that is not a boundary there is a
class `u` of the DG Morse homology of `S^{m+2}` with coefficients in `C_*(F')` that transports to
the class of the cross product `α × [S^{m+2}]` and which is nonzero on the top column
`E^∞_{m+2,*}` of the index spectral sequence, as stated in
`exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero_sphereHeight`.
This holds for every twisting chain system, with no hypothesis on its chains.

This file proves the top-column and component-at-the-maximum form, on spheres of dimension at
least two, of the statement that for the trivial fibration `B × F → B` the class `[B] × α` lives
over the fundamental class for every `α ≠ 0`, with `i_!([B] × α) = α`, the component at the
maximum playing the part of the shriek map `i_!` of the inclusion of a point. The identification of
the two is not made here, and the predicate `TauCeti.LivesOverFundamentalClass` is not proved here.
That predicate is read off the DG Morse complex of the sphere, for a Hurewicz fibration, by
`livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison_sphereHeight` in
`TauCeti.Geometry.Manifold.Morse.DG.Sphere.LivesOver`. The Hopf fibration is treated in the same
top-column form in `TauCeti.Geometry.Manifold.Morse.DG.Sphere.Hopf`. On the circle the two
critical points have consecutive indices, and the north pole is a cycle of the augmented complex
exactly when the augmentation of the entry of the cocycle between the poles vanishes, which depends
on the chain system; there the general statement
(`exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero`) applies
under that hypothesis.

Declarations cited without the `TauCeti.` prefix are in the namespace
`TauCeti.IsAdaptedPseudoGradient`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `d_twistedCochainComplexGenerator_eq_zero_sphereHeight`: every critical point
  of the height function is a cycle of the augmented complex.
* `exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero_sphereHeight`
  states that the class `α × [S^{m+2}]` of the trivial fibration lifts to a class detected on the
  top column.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3.
-/

public section

open CategoryTheory MulOpposite Metric Set Module HomologicalComplex
open scoped Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

section Sphere

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (finrank ℝ E = m + 2 + 1)] [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {ι : Type*} {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))]
  {Y : Type u} [TopologicalSpace Y] {θ : C(sphere (0 : E) 1, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = y₀) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
    (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) R)

omit [FiniteDimensional ℝ E] [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] in
/-- Every critical point of the height function has index `0` or `m + 2`, so no two critical
points have consecutive indices. -/
private theorem natCast_manifoldMorseIndex_sub_add_one_ne_zero
    (x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
    (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) y : ℤ) -
      manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x + 1 ≠ 0 := by
  have key (z : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) z : ℤ) = m + 2 ∨
        (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) z : ℤ) = 0 :=
    (mem_criticalPoints_sphereHeight_iff.1 z.property).imp
      (fun h ↦ by rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self h]; push_cast; rfl)
      fun h ↦ by rw [manifoldMorseIndex_sphereHeight_of_coe_eq_neg h]; rfl
  rcases key x with hx | hx <;> rcases key y with hy | hy <;> omega

/-- **Every critical point of the height function on a sphere of dimension at least two is a
cycle of the augmented complex.** The indices `0` and `m + 2` of the two critical points are not
consecutive, so the augmented Barraud–Cornea cocycle vanishes. -/
theorem d_twistedCochainComplexGenerator_eq_zero_sphereHeight
    (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) {n : ℤ}
    (hn : -(manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ) + 1 = n) :
    (((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
        (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S)).twistedCochainComplex
        (0 : R →ₗ[R] R) (isDGAlgebra_trivialGrading R).isDGRightModule).d _ n).hom
      ((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
        (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S)
        ).twistedCochainComplexGenerator x) = 0 := by
  classical
  apply (twistedCochainComplexXEquiv _ _ _ n).injective
  ext y
  rw [twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ hn, twistedDifferential_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexGenerator, map_zero]
  simp only [LinearMap.zero_apply, zero_add, Submodule.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [TwistingCocycle.map_m, DGAlgAugmentation.map_eq_zero_of_mem_ne_zero _
    ((hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).mem_graded z y)
    (natCast_manifoldMorseIndex_sub_add_one_ne_zero z y)]
  simp

variable (F : Type u) [TopologicalSpace F]

/-- The chains `C_*(F)` on the fibre of the trivial fibration `Y × F → Y`, on which the loops act
through their augmentation. -/
local notation "𝓛" =>
  liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀

/-- **The trivial fibration over a sphere: cross products with the north pole are detected on the
top column.** Let `p` be the north pole and `α` a cycle of the chains `C_*(F)` on the fibre of the
trivial fibration `Y × F → Y` that is not a boundary. Then there is a class `u` of the DG Morse
homology of `S^{m+2}` with coefficients in the DG local system `C_*(F')` of the trivial fibration
such that

* transport `C_*(F') → C_*(F)` sends `u` to the class of the cross product `α × [S^{m+2}]` of `α`
  with the north pole;
* `u` is nonzero on the top column `E^∞_{m+2,*}` of the index spectral sequence.

Transport then sends the component at the maximum of `u` to the class of `α`
(`cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain`). -/
theorem
    exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero_sphereHeight
    {p : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere (0 : E) 1) = v)
    {a : ℤ} {α : (𝓛).toCochainComplex.X a} (hα : ((𝓛).toCochainComplex.d a (a + 1)).hom α = 0)
    (hαd : (gradedCochainComplexXEquiv a α).val ∉
      LinearMap.range (DGRightModuleCat.differential 𝓛)) :
    -- the right action of the loops on the fibre `{y₀} × F`, needed to elaborate the cross product
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
    ∃ u : (hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S
        (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology
        (a + -(manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) p : ℤ)),
      (homologyMap ((hX.dgMorseComplexFunctor (isMorse_sphereHeight v) hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) _).hom u =
        ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).homologyπ _).hom
          ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).crossChain
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R) rfl α
              ((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
                (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S)
                ).twistedCochainComplexGenerator p)) _ (by simp)
            ((hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).d_crossChain_eq_zero
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R)
              (fun b β ↦ op_smul_liftingLocalSystem_fst y₀ b β) rfl hα
              (hX.d_twistedCochainComplexGenerator_eq_zero_sphereHeight hc hdense
                hθ S p rfl))) ∧
      ((hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).indexToTopColumnEInfty
        (DGRightModuleCat.differential _) (DGRightModuleCat.isDGRightModule _)
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one
          (f := sphereHeight v) x) _).hom u ≠ 0 := by
  classical
  have hmax : manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) p =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) :=
    (manifoldMorseIndex_sphereHeight_of_coe_eq_self hp).trans finrank_euclideanSpace_fin.symm
  have hg := hX.d_twistedCochainComplexGenerator_eq_zero_sphereHeight hc hdense
    hθ S p rfl
  obtain ⟨u, hu, hne⟩ :=
    hX.exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero
      (isMorse_sphereHeight v) hdense hθ hc S 𝓛 (fun b β ↦ op_smul_liftingLocalSystem_fst y₀ b β)
      hmax (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
      (isQuasiIso_transportLocalSystemHom _ y₀) rfl hα hg
      (by rw [TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexGenerator,
        Pi.single_eq_same]; exact isUnit_one) hαd
  rw [dgMorseComplexFunctor_map]
  exact ⟨u, hu, fun h ↦ hne
    (hX.dgMorseMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero _ hdense hθ hc S _ hmax h)⟩

end Sphere

end IsAdaptedPseudoGradient

end TauCeti
