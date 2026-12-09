/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.Sphere

/-!
# The factor swap of `S² × S²` on integral homology

For the product of two area forms of equal area on `S² × S²`, the homologically trivial
stabilizer `TauCeti.SmoothForm.homologicallyTrivialStabilizer σ (ModuleCat.of ℤ (ULift ℤ)) 2`, for
`H₂(·; ℤ)`, is the group `G₀` in Gromov's description of the symplectomorphism group of
`S² × S²`. The factor swap is never in it: it exchanges the classes `A = [S² × pt]` and
`B = [pt × S²]` of the two rulings in `H₂(S² × S²; ℤ)`. This holds both for the round spheres
`S² ⊆ ℝ³` and for the product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, oriented by their
complex structures.

The integral homology of `S² × S²` is free, by the Künneth theorem
(`TauCeti.free_singularHomology_onePoint_prod`). So nothing is lost in passing to real
coefficients: two homeomorphisms of `S² × S²` act in the same way on integral homology exactly
when they do on real homology (`Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat`),
and for every smooth form `σ` on `S² × S²`, a diffeomorphism preserving `σ` acts
trivially on `Hₘ(S² × S²; ℤ)` exactly when it acts trivially on `Hₘ(S² × S²; ℝ)`, or on
`Hₘ(S² × S²; S)` for any flat `ℤ`-algebra `S` into which `ℤ` embeds
(`TauCeti.SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat`). This identifies
`G₀` with the kernel of the action on real homology, where it can be computed with de Rham
cohomology.

## Main results

* `TauCeti.free_singularHomology_onePoint_prod`: the homology of the product of two Riemann
  spheres, with coefficients in any commutative ring, is free.
* `Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat`: two homeomorphisms of
  `S² × S²` act in the same way on integral homology exactly when they do on real homology.
* `TauCeti.SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat`: on `S² × S²`, the
  homologically trivial stabilizer for integral homology is the one for real homology.
* `TauCeti.SmoothForm.prodComm_sphere_notMem_homologicallyTrivialStabilizer`: the factor swap of
  `S² × S²` acts nontrivially on `H₂(S² × S²; ℤ)`.
* `TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`: the same for the
  product of two Riemann spheres.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §2.4 (the symplectomorphism group of `S² × S²`).
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open AlgebraicTopology CategoryTheory MonoidalCategory

/-- **The homology of `S² × S²` is free**, in every degree, with coefficients in any commutative
ring `k`. The product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres is homeomorphic, by
stereographic projection, to the product of two standard `2`-spheres, whose homology is free by the
Künneth theorem. -/
instance free_singularHomology_onePoint_prod (k : Type) [CommRing k] (m : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).obj
      (TopCat.of (OnePoint ℂ × OnePoint ℂ))) :=
  .of_equiv (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (OnePoint ℂ × OnePoint ℂ))
      (Y := TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2)
      (onePointHomeomorphTopCatSphere.prodCongr onePointHomeomorphTopCatSphere))).toLinearEquiv.symm

end TauCeti

namespace Homeomorph

/-- **On `S² × S²`, integral and real homology see the same actions.** Two homeomorphisms of the
product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres act in the same way on
`Hₘ(S² × S²; ℤ)` exactly when they act in the same way on `Hₘ(S² × S²; S)`, for every flat
`ℤ`-algebra `S` into which `ℤ` embeds, such as `ℚ` or `ℝ`: the integral homology of `S² × S²` is
free. -/
theorem singularHomologyAction_onePoint_prod_eq_iff_of_flat (S : Type) [CommRing S]
    [Module.Flat ℤ S] [FaithfulSMul ℤ S] (m : ℕ)
    (ψ₁ ψ₂ : (OnePoint ℂ × OnePoint ℂ) ≃ₜ (OnePoint ℂ × OnePoint ℂ)) :
    singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) m ψ₁ =
        singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) m ψ₂ ↔
      singularHomologyAction (ModuleCat.of S S) m ψ₁ =
        singularHomologyAction (ModuleCat.of S S) m ψ₂ :=
  (singularHomologyAction_eq_iff_of_iso ULift.moduleEquiv.toModuleIso ψ₁ ψ₂).trans
    (singularHomologyAction_eq_iff_of_flat (R := ℤ) m ψ₁ ψ₂).symm

end Homeomorph

namespace TauCeti.SmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}

/-- **The swap of `S² × S²` is not homologically trivial.** For every smooth form `σ` on
`S² × S²`, such as the product of two area forms of equal area, the factor swap does not lie in
the homologically trivial stabilizer of `σ` for `H₂(S² × S²; ℤ)`: it exchanges the classes
`A = [S² × pt]` and `B = [pt × S²]` of the two rulings. -/
theorem prodComm_sphere_notMem_homologicallyTrivialStabilizer
    (σ : SmoothForm ((𝓡 2).prod (𝓡 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) F j) :
    Diffeomorph.prodComm (𝓡 2) (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ ∉
      σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (finrank_euclideanSpace_fin (n := 2))
  exact o.prodComm_notMem_homologicallyTrivialStabilizer finrank_euclideanSpace_fin two_ne_zero σ

/-- **The factor swap of `S² × S²` is not in `G₀`.** For every smooth form `σ` on the product
`OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, such as the equal-area form
`pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, which the swap preserves, the swap `(x, y) ↦ (y, x)` acts
nontrivially on `H₂(S² × S²; ℤ)`: it exchanges the classes `A = [S² × pt]` and `B = [pt × S²]`. -/
theorem prodComm_onePoint_notMem_homologicallyTrivialStabilizer
    (σ : SmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) F j) :
    Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ ∉
      σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  (complexHomologicalOrientation (OnePoint ℂ)).prodComm_notMem_homologicallyTrivialStabilizer
    Complex.finrank_real_complex two_ne_zero σ

/-- **On `S² × S²`, `G₀` is the kernel of the action on real homology.** For every smooth form `σ`
on the product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, such as an equal-area split
symplectic form, and every degree `m`, the diffeomorphisms preserving `σ` and acting trivially on
`Hₘ(S² × S²; ℤ)` are those acting trivially on `Hₘ(S² × S²; S)`, for every flat `ℤ`-algebra `S`
into which `ℤ` embeds, such as `ℚ` or `ℝ`: the integral homology of `S² × S²` is free. -/
theorem homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat (S : Type) [CommRing S]
    [Module.Flat ℤ S] [FaithfulSMul ℤ S]
    (σ : SmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) F j) (m : ℕ) :
    σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) m =
      σ.homologicallyTrivialStabilizer (ModuleCat.of S S) m :=
  homologicallyTrivialStabilizer_eq_of_forall_iff
    (Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat S m)

end TauCeti.SmoothForm
