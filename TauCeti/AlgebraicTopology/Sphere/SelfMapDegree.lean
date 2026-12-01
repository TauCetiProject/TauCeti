/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Self-maps of spheres of every degree

For every integer `m` there is a continuous self-map `f` of the sphere `Sⁿ⁺¹`, the unit sphere of
`EuclideanSpace ℝ (Fin (n + 2))`, of degree `m`: it fixes the north pole, and it acts on the top
homology `Hₙ₊₁(Sⁿ⁺¹; R)` by multiplication by `m`, for every coefficient object `R` of every
abelian category with coproducts at once
(`TauCeti.exists_singularHomologyFunctor_map_sphere_eq_zsmul`).

The map comes from the homotopy group `πₙ₊₁(Sⁿ⁺¹)`. Let `ι` be the class of the tautological loop
`TauCeti.sphereGenLoop (n + 1)`, the quotient map `Iⁿ⁺¹ → Sⁿ⁺¹` collapsing the boundary of the cube
to the north pole, and let `f` be a representative of `ι ^ m`, read as a pointed map out of the
sphere (`GenLoop.toSphere`). The Hurewicz map is a homomorphism, so the Hurewicz class of `ι ^ m`
is `m` times that of `ι`. On the other hand, every Hurewicz class is the image under the
corresponding sphere map of the Hurewicz class of the tautological loop
(`GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp`), and that class is an isomorphism
`R ≅ Hₙ₊₁(Sⁿ⁺¹; R)` (`TauCeti.isIso_hurewicz_sphereGenLoop`). So `f` acts by `m`.

Degree hypotheses on maps between spheres are often stated on reduced homology, from the standard
generator of `TopCat.sphere (n + 1)` (`TauCeti.reducedSingularHomologyTopCatSphereIso`) to the
generator determined by an orthonormal basis (`TauCeti.reducedSingularHomologySphereIso`), as for
the attaching maps of the Moore spaces `Sⁿ⁺¹ ∪_f Dⁿ⁺²` (`TauCeti.sphereMappingCone`). The same
maps realize every integer in that form, for the standard basis
(`TauCeti.exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul`).

## Main results

* `TauCeti.exists_singularHomologyFunctor_map_sphere_eq_zsmul`: `Sⁿ⁺¹` has a based self-map of
  every degree `m`.
* `TauCeti.exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul`: the same, with the degree
  read from the standard generator of `TopCat.sphere (n + 1)` to that of the standard basis.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the degree of a map `Sⁿ → Sⁿ` and its property that every integer is a degree, and
  Section 4.2, the Hurewicz map.
-/

public section

noncomputable section

open CategoryTheory Limits Metric AlgebraicTopology

universe v u

namespace TauCeti

/-- **The sphere has a self-map of every degree.** For every integer `m` there is a continuous
self-map `f` of `Sⁿ⁺¹`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 2))`, fixing the north pole,
which acts on `Hₙ₊₁(Sⁿ⁺¹; R)` by multiplication by `m`, for every coefficient object `R` of every
abelian category with coproducts. -/
theorem exists_singularHomologyFunctor_map_sphere_eq_zsmul (n : ℕ) (m : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C),
        ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom f) = m • 𝟙 _ := by
  -- A representative `p` of the `m`-th power of the class `g` of the tautological loop.
  let g : HomotopyGroup (Fin (n + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (sphereNorthPole (n + 1)) := ⟦sphereGenLoop (n + 1)⟧
  let p := (g ^ m).out
  refine ⟨GenLoop.toSphere p, GenLoop.toSphere_sphereNorthPole p, fun R ↦ ?_⟩
  -- The Hurewicz class of `p` is `m` times that of the tautological loop, since the Hurewicz map
  -- is a homomorphism.
  have hp : GenLoop.hurewicz R p = m • GenLoop.hurewicz R (sphereGenLoop (n + 1)) := by
    have h := map_zsmul (HomotopyGroup.hurewiczHom R n) m (Additive.ofMul g)
    rw [← ofMul_zpow, HomotopyGroup.hurewiczHom_apply, HomotopyGroup.hurewiczHom_apply,
      toMul_ofMul, toMul_ofMul, ← Quotient.out_eq (g ^ m), HomotopyGroup.hurewicz_mk,
      HomotopyGroup.hurewicz_mk] at h
    exact h
  rw [← cancel_epi (GenLoop.hurewicz R (sphereGenLoop (n + 1))),
    ← GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp, hp, Preadditive.comp_zsmul,
    Category.comp_id]

/-- **The sphere has a self-map of every degree, on reduced homology.** For every integer `m` there
is a continuous self-map `f` of `Sⁿ⁺¹`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 2))`,
fixing the north pole, such that, for every coefficient object `R`, the map `TopCat.sphere (n + 1)
→ Sⁿ⁺¹` given by `f` after `ULift.down` sends the standard generator of `H_redₙ₊₁` to `m` times
the generator determined by the standard basis. -/
theorem exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul (n : ℕ) (m : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C),
        (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
            (reducedSingularHomologyFunctor R (n + 1)).map
              (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
          m • (reducedSingularHomologySphereIso R
            (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)).inv := by
  obtain ⟨f, hf₀, hf⟩ := exists_singularHomologyFunctor_map_sphere_eq_zsmul.{v, u} n m
  refine ⟨f, hf₀, fun R ↦ ?_⟩
  -- In positive degree reduced homology is singular homology, on which `f` acts by `m`.
  have hred : (reducedSingularHomologyFunctor R (n + 1)).map (TopCat.ofHom f) = m • 𝟙 _ := by
    rw [← cancel_mono ((reducedSingularHomologySuccIso R n).hom.app _),
      (reducedSingularHomologySuccIso R n).hom.naturality, hf R, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
  -- `TopCat.of` of the carrier of `TopCat.sphere (n + 1)` is `TopCat.sphere (n + 1)` only up to
  -- unfolding, so the factorization through `ULift.down` is stated with that object explicitly.
  calc (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
        (reducedSingularHomologyFunctor R (n + 1)).map
          (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩))
      = (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
          (reducedSingularHomologyFunctor R (n + 1)).map
            (TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩ :
              TopCat.sphere.{0} (n + 1) ⟶
                TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) ≫
            (reducedSingularHomologyFunctor R (n + 1)).map (TopCat.ofHom f) :=
        congrArg _ ((reducedSingularHomologyFunctor R (n + 1)).map_comp
          (TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩ : TopCat.sphere.{0} (n + 1) ⟶ _)
          (TopCat.ofHom f))
    _ = m • (reducedSingularHomologySphereIso R (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)).inv := by
        rw [hred, Preadditive.comp_zsmul, Category.comp_id, Preadditive.comp_zsmul,
          reducedSingularHomologyTopCatSphereIso_inv_comp_map_uliftDown]

end TauCeti
