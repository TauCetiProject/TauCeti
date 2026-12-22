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

For every integer `m` and every sphere `Sⁿ⁺¹` of positive dimension, this file constructs a
pointed map `Sⁿ⁺¹ → Sⁿ⁺¹` of degree `m` (`TauCeti.sphereMapOfDegree n m`). Let `ι` be the
tautological generalized loop `TauCeti.sphereGenLoop (n + 1)`, the collapse `Iⁿ⁺¹ → Sⁿ⁺¹` of the
boundary of the cube to the north pole. The map is `GenLoop.toSphere p` for a representative `p` of
the class `[ι]ᵐ ∈ πₙ₊₁(Sⁿ⁺¹)`; it is pointed, and it sends `[ι]` to `[ι]ᵐ` on `πₙ₊₁`
(`TauCeti.homotopyGroupMap_sphereMapOfDegree`).

Its degree is computed with the Hurewicz map. The Hurewicz class of every generalized loop `p` is
the image of the Hurewicz class of `ι` under `(GenLoop.toSphere p)_*`
(`GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp`), the Hurewicz map is additive, and the Hurewicz
class of `ι` is an isomorphism `R ≅ Hₙ₊₁(Sⁿ⁺¹; R)` (`TauCeti.isIso_hurewicz_sphereGenLoop`). So the
map induces multiplication by `m` on `Hₙ₊₁(Sⁿ⁺¹; R)` and on `H_redₙ₊₁(Sⁿ⁺¹; R)`, for coefficients
`R` in every abelian category with coproducts
(`TauCeti.singularHomologyFunctor_map_sphereMapOfDegree`,
`TauCeti.reducedSingularHomologyFunctor_map_sphereMapOfDegree`).

In the form used for attaching cells, the map sends the standard generator of
`H_redₙ₊₁(TopCat.sphere (n + 1); R)` to `m` times the generator determined by the standard basis
of `EuclideanSpace ℝ (Fin (n + 2))`
(`TauCeti.reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree`). This is the
degree hypothesis of the cones `Sⁿ⁺¹ ∪_f Dⁿ⁺²` of `TauCeti.sphereMappingCone`, so it holds for
`f = TauCeti.sphereMapOfDegree n m` for every `m` and every `n`.

## Main declarations

* `TauCeti.sphereMapOfDegree n m`: a pointed self-map of `Sⁿ⁺¹` of degree `m`.
* `TauCeti.homotopyGroupMap_sphereMapOfDegree`: it sends the class of the tautological loop to its
  `m`-th power.
* `TauCeti.singularHomologyFunctor_map_sphereMapOfDegree`,
  `TauCeti.reducedSingularHomologyFunctor_map_sphereMapOfDegree`: it acts on the top homology and
  reduced homology of `Sⁿ⁺¹` by `m`.
* `TauCeti.reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree`: it sends the
  standard generator of `H_redₙ₊₁(TopCat.sphere (n + 1))` to `m` times the generator of the standard
  basis.
* `TauCeti.exists_singularHomologyFunctor_map_sphere_eq_zsmul`,
  `TauCeti.exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul`: `Sⁿ⁺¹` has a based self-map
  of every degree `m`, in both forms.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2 (the degree of a
  map of spheres, and maps of every degree) and Section 4.2 (the Hurewicz map).
-/

public section

noncomputable section

open CategoryTheory Limits Metric AlgebraicTopology

universe v u

namespace TauCeti

variable (n : ℕ)

/-- **A self-map of the sphere `Sⁿ⁺¹` of degree `m`.** It is `GenLoop.toSphere` of a representative
of the `m`-th power of the class `TauCeti.sphereGenLoopClass (n + 1)` of the tautological loop in
`πₙ₊₁(Sⁿ⁺¹)`. It acts on the top homology of `Sⁿ⁺¹` by `m`
(`TauCeti.singularHomologyFunctor_map_sphereMapOfDegree`). -/
def sphereMapOfDegree (m : ℤ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
  GenLoop.toSphere (Quotient.out (sphereGenLoopClass (n + 1) ^ m))

/-- `TauCeti.sphereMapOfDegree n m` fixes the north pole. -/
@[simp]
theorem sphereMapOfDegree_sphereNorthPole (m : ℤ) :
    sphereMapOfDegree n m (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) :=
  GenLoop.toSphere_sphereNorthPole _

/-- **`TauCeti.sphereMapOfDegree n m` sends the class `[ι]` of the tautological loop to `[ι]ᵐ`** on
`πₙ₊₁(Sⁿ⁺¹)`. -/
theorem homotopyGroupMap_sphereMapOfDegree (m : ℤ) :
    HomotopyGroup.map (sphereMapOfDegree n m) (sphereMapOfDegree_sphereNorthPole n m)
        (sphereGenLoopClass (n + 1)) =
      sphereGenLoopClass (n + 1) ^ m := by
  -- The proof that the map is pointed mentions `sphereMapOfDegree`, so the map is not unfolded by
  -- rewriting; `GenLoop.map_toSphere_sphereGenLoop` applies to it as `GenLoop.toSphere` of the
  -- chosen representative.
  conv_lhs => rw [sphereGenLoopClass_def, HomotopyGroup.map_mk]
  exact (congrArg (fun p ↦ (⟦p⟧ : HomotopyGroup (Fin (n + 1)) _ (sphereNorthPole (n + 1))))
    (GenLoop.map_toSphere_sphereGenLoop _)).trans (Quotient.out_eq _)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- **`TauCeti.sphereMapOfDegree n m` acts on `Hₙ₊₁(Sⁿ⁺¹; R)` by `m`**, for coefficients `R` in
every abelian category with coproducts. -/
theorem singularHomologyFunctor_map_sphereMapOfDegree (m : ℤ) :
    ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom (sphereMapOfDegree n m)) =
      m • 𝟙 _ := by
  -- Precompose with the Hurewicz class of the tautological loop, an isomorphism: the composite is
  -- the Hurewicz class of `[ι]ᵐ`, which is `m` times that of `ι`.
  have hout : (⟦Quotient.out (sphereGenLoopClass (n + 1) ^ m)⟧ :
      HomotopyGroup (Fin (n + 1)) _ (sphereNorthPole (n + 1))) = sphereGenLoopClass (n + 1) ^ m :=
    Quotient.out_eq _
  rw [← cancel_epi (GenLoop.hurewicz R (sphereGenLoop (n + 1))), Preadditive.comp_zsmul,
    Category.comp_id, sphereMapOfDegree, ← GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp,
    ← HomotopyGroup.hurewicz_mk, hout, ← HomotopyGroup.hurewicz_mk, ← sphereGenLoopClass_def]
  simpa using map_zsmul (HomotopyGroup.hurewiczHom R n) m (Additive.ofMul (sphereGenLoopClass _))

/-- **`TauCeti.sphereMapOfDegree n m` acts on `H_redₙ₊₁(Sⁿ⁺¹; R)` by `m`**: in positive degree,
reduced homology is ordinary homology (`TauCeti.reducedSingularHomologySuccIso`). -/
theorem reducedSingularHomologyFunctor_map_sphereMapOfDegree (m : ℤ) :
    (reducedSingularHomologyFunctor R (n + 1)).map (TopCat.ofHom (sphereMapOfDegree n m)) =
      m • 𝟙 _ := by
  rw [← cancel_mono ((reducedSingularHomologySuccIso R n).hom.app _),
    (reducedSingularHomologySuccIso R n).hom.naturality,
    singularHomologyFunctor_map_sphereMapOfDegree, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

/-- **`TauCeti.sphereMapOfDegree n m` has degree `m` on `TopCat.sphere (n + 1)`.** Read along
`ULift.down`, it sends the standard generator of `H_redₙ₊₁(TopCat.sphere (n + 1); R)`
(`TauCeti.reducedSingularHomologyTopCatSphereIso`) to `m` times the generator determined by the
standard basis of `EuclideanSpace ℝ (Fin (n + 2))` (`TauCeti.reducedSingularHomologySphereIso`).
This is the degree hypothesis of the cellular computations for `TauCeti.sphereMappingCone`. -/
theorem reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree (m : ℤ) :
    (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
        (reducedSingularHomologyFunctor R (n + 1)).map
          (TopCat.ofHom ((sphereMapOfDegree n m).comp ⟨ULift.down, continuous_uliftDown⟩)) =
      m • (reducedSingularHomologySphereIso R
        (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ)).inv := by
  -- The composite factors through `ULift.down`, whose source is `TopCat.sphere (n + 1)`, as in the
  -- goal; `TopCat.ofHom_comp` would present that source as `TopCat.of (ULift _)` instead.
  refine (congrArg ((reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫ ·)
    ((reducedSingularHomologyFunctor R (n + 1)).map_comp (X := TopCat.sphere.{0} (n + 1))
      (TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩)
      (TopCat.ofHom (sphereMapOfDegree n m)))).trans ?_
  rw [reducedSingularHomologyFunctor_map_sphereMapOfDegree, Preadditive.comp_zsmul,
    Category.comp_id, Preadditive.comp_zsmul,
    reducedSingularHomologyTopCatSphereIso_inv_comp_map_uliftDown]

/-- **The sphere has a self-map of every degree.** For every integer `m` there is a continuous
self-map `f` of `Sⁿ⁺¹`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 2))`, fixing the north pole,
which acts on `Hₙ₊₁(Sⁿ⁺¹; R)` by multiplication by `m`, for every coefficient object `R` of every
abelian category with coproducts. One such map is `TauCeti.sphereMapOfDegree n m`. -/
theorem exists_singularHomologyFunctor_map_sphere_eq_zsmul (m : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C),
        ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom f) = m • 𝟙 _ :=
  ⟨sphereMapOfDegree n m, sphereMapOfDegree_sphereNorthPole n m,
    fun R ↦ singularHomologyFunctor_map_sphereMapOfDegree n R m⟩

/-- **The sphere has a self-map of every degree, on reduced homology.** For every integer `m` there
is a continuous self-map `f` of `Sⁿ⁺¹`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 2))`,
fixing the north pole, such that, for every coefficient object `R`, the map `TopCat.sphere (n + 1)
→ Sⁿ⁺¹` given by `f` after `ULift.down` sends the standard generator of `H_redₙ₊₁` to `m` times
the generator determined by the standard basis. One such map is `TauCeti.sphereMapOfDegree n m`. -/
theorem exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul (m : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f (sphereNorthPole (n + 1)) = sphereNorthPole (n + 1) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C),
        (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
            (reducedSingularHomologyFunctor R (n + 1)).map
              (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
          m • (reducedSingularHomologySphereIso R
            (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)).inv :=
  ⟨sphereMapOfDegree n m, sphereMapOfDegree_sphereNorthPole n m,
    fun R ↦ reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree n R m⟩

end TauCeti
