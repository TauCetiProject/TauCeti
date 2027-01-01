/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Constructions.UnreducedSuspension.Reduced
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TauCeti.Topology.Constructions.UnreducedSuspension.Cones
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.RelativeHomeomorphism

/-!
# The suspension isomorphism in singular homology

The unreduced suspension `SX` of a nonempty space is the union of two contractible open cones whose
intersection is homotopy equivalent to `X`, so the reduced Mayer–Vietoris connecting morphism gives
an isomorphism `H~ₖ₊₁(SX) ≅ H~ₖ(X)`
(`TauCeti.UnreducedSuspension.reducedSingularHomologyIso`), natural in `X`. When `X` is empty, so is
`SX`, and both sides vanish.

For a space `X` with a basepoint `x₀`, the inverse of this isomorphism followed by the collapse
`SX → ΣX` onto the reduced suspension is the **suspension homomorphism** `H~ₖ(X) ⟶ H~ₖ₊₁(ΣX)`
(`TauCeti.ReducedSuspension.reducedSingularHomologySuspension`). It is natural in based maps, and it
is an isomorphism when `x₀` is closed and a neighbourhood of it deforms into it
(`TauCeti.ReducedSuspension.isIso_reducedSingularHomologySuspension`), for instance when `X` is a CW
complex.

Coefficients are an object of an abelian category with coproducts.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Exercise 20, and Section 2.2, the Mayer–Vietoris
  sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

namespace UnreducedSuspension

variable (X) in
/-- The Mayer–Vietoris connecting morphism of the cover of the suspension by its two open cones, on
reduced homology. -/
private def connecting (k : ℕ) :
    (reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (UnreducedSuspension X)) ⟶
      (reducedSingularHomologyFunctor R k).obj (TopCat.of ↥(lowerCone X ∩ upperCone X)) :=
  (reducedSingularHomologySuccIso R k).hom.app _ ≫
    TopCat.reducedMayerVietorisδ R (X := TopCat.of (UnreducedSuspension X))
      isOpen_lowerCone isOpen_upperCone lowerCone_union_upperCone k

private instance isIso_connecting (k : ℕ) : IsIso (connecting R X k) := by
  cases isEmpty_or_nonempty X
  · have : IsEmpty (UnreducedSuspension X) := mk_surjective.isEmpty
    exact (isZero_reducedSingularHomologyFunctor_of_isEmpty R
      (TopCat.of (UnreducedSuspension X)) _).isIso
      (isZero_reducedSingularHomologyFunctor_of_isEmpty R
        (TopCat.of ↥(lowerCone X ∩ upperCone X)) k) _
  -- The sources of the two morphisms are only definitionally the same object, which instance search
  -- does not see.
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance <|
    TopCat.isIso_reducedMayerVietorisδ_of_contractible R
      (X := TopCat.of (UnreducedSuspension X)) (U := lowerCone X) (V := upperCone X)
      isOpen_lowerCone isOpen_upperCone lowerCone_union_upperCone k

variable (X) in
/-- **The suspension isomorphism** `H~ₖ₊₁(SX) ≅ H~ₖ(X)` of the unreduced suspension of a space:
the Mayer–Vietoris connecting morphism of the cover of `SX` by its two open cones, whose
intersection is identified with `X` up to homotopy by `x ↦ [x, 1 / 2]`. -/
def reducedSingularHomologyIso (k : ℕ) :
    (reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (UnreducedSuspension X)) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of X) :=
  asIso (connecting R X k) ≪≫ ((interConesHomotopyEquiv X).reducedSingularHomologyIso R k).symm

/-- The suspension isomorphism is the Mayer–Vietoris connecting morphism of the cover of `SX` by its
two open cones, followed by the map induced by the projection of their intersection onto `X`. -/
theorem reducedSingularHomologyIso_hom (k : ℕ) :
    (reducedSingularHomologyIso R X k).hom =
      ((reducedSingularHomologySuccIso R k).hom.app _ ≫
        TopCat.reducedMayerVietorisδ R (X := TopCat.of (UnreducedSuspension X))
          isOpen_lowerCone isOpen_upperCone lowerCone_union_upperCone k) ≫
      (reducedSingularHomologyFunctor R k).map
        (TopCat.ofHom (interConesHomotopyEquiv X).invFun) := by
  simp [reducedSingularHomologyIso, connecting]

/-- The suspension isomorphism is natural. -/
@[reassoc]
theorem reducedSingularHomologyIso_hom_naturality (f : C(X, Y)) (k : ℕ) :
    (reducedSingularHomologyIso R X k).hom ≫
        (reducedSingularHomologyFunctor R k).map (TopCat.ofHom f) =
      (reducedSingularHomologyFunctor R (k + 1)).map (TopCat.ofHom (map f)) ≫
        (reducedSingularHomologyIso R Y k).hom := by
  have hU : MapsTo (map f) (lowerCone X) (lowerCone Y) := fun z hz ↦ by simpa using hz
  have hV : MapsTo (map f) (upperCone X) (upperCone Y) := fun z hz ↦ by simpa using hz
  have h := TopCat.reducedMayerVietorisδ_naturality R (X := TopCat.of (UnreducedSuspension X))
    (Y := TopCat.of (UnreducedSuspension Y)) isOpen_lowerCone isOpen_upperCone
    lowerCone_union_upperCone isOpen_lowerCone isOpen_upperCone lowerCone_union_upperCone
    (TopCat.ofHom (map f)) hU hV k
  let g : C(↥(lowerCone X ∩ upperCone X), ↥(lowerCone Y ∩ upperCone Y)) :=
    ⟨(hU.inter_inter hV).restrict, (map f).continuous.restrict (hU.inter_inter hV)⟩
  -- The projections of the intersections of the cones onto the bases of the cylinders commute
  -- with the maps induced by `f`.
  have hg : f.comp (interConesHomotopyEquiv X).invFun = (interConesHomotopyEquiv Y).invFun.comp g :=
    ContinuousMap.ext fun ⟨z, hz⟩ ↦ by
      induction z using UnreducedSuspension.induction with | h p => ?_
      have hgz : g ⟨UnreducedSuspension.mk X p, hz⟩ =
          ⟨UnreducedSuspension.mk Y (f p.1, p.2), by simpa using hU.inter_inter hV hz⟩ :=
        Subtype.ext (map_mk f p.1 p.2)
      -- The map underlying `symm` is by definition `invFun`.
      exact (congrArg f (interConesHomotopyEquiv_symm_mk p hz)).trans
        ((interConesHomotopyEquiv_symm_mk (f p.1, p.2) _).symm.trans
          (congrArg (interConesHomotopyEquiv Y).symm hgz.symm))
  have hg' := congrArg (fun e ↦ (reducedSingularHomologyFunctor R k).map (TopCat.ofHom e)) hg
  simp only [TopCat.ofHom_comp, Functor.map_comp] at hg'
  -- Under the identification of reduced with ordinary homology in positive degrees, the map induced
  -- by `f` is by definition the morphism on the left of the Mayer–Vietoris square.
  have hι : (reducedSingularHomologySuccIso R k).hom.app (TopCat.of (UnreducedSuspension X)) ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (map f))) R (k + 1) =
      (reducedSingularHomologyFunctor R (k + 1)).map (TopCat.ofHom (map f)) ≫
        (reducedSingularHomologySuccIso R k).hom.app (TopCat.of (UnreducedSuspension Y)) :=
    ((reducedSingularHomologySuccIso R k).hom.naturality (TopCat.ofHom (map f))).symm
  -- By definition `connecting` is the composite of this identification with the Mayer–Vietoris
  -- morphism. The objects in the middle agree only by definition, so `rw` does not apply.
  have hδ : connecting R X k ≫ (reducedSingularHomologyFunctor R k).map (TopCat.ofHom g) =
      (reducedSingularHomologyFunctor R (k + 1)).map (TopCat.ofHom (map f)) ≫ connecting R Y k :=
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) hι).trans (Category.assoc _ _ _)
  rw [reducedSingularHomologyIso_hom, reducedSingularHomologyIso_hom, ← connecting, ← connecting,
    Category.assoc, hg', reassoc_of% hδ]

end UnreducedSuspension

namespace ReducedSuspension

open UnreducedSuspension (toReduced)

/-- **The suspension homomorphism** `H~ₖ(X) ⟶ H~ₖ₊₁(ΣX)` of a based space: the inverse of the
suspension isomorphism of the unreduced suspension, followed by the collapse onto the reduced
suspension. -/
def reducedSingularHomologySuspension (x₀ : X) (k : ℕ) :
    (reducedSingularHomologyFunctor R k).obj (TopCat.of X) ⟶
      (reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (ReducedSuspension X x₀)) :=
  (UnreducedSuspension.reducedSingularHomologyIso R X k).inv ≫
    (reducedSingularHomologyFunctor R (k + 1)).map (TopCat.ofHom (toReduced x₀))

theorem reducedSingularHomologySuspension_def (x₀ : X) (k : ℕ) :
    reducedSingularHomologySuspension R x₀ k =
      (UnreducedSuspension.reducedSingularHomologyIso R X k).inv ≫
        (reducedSingularHomologyFunctor R (k + 1)).map (TopCat.ofHom (toReduced x₀)) := (rfl)

/-- The suspension homomorphism is natural in based maps. -/
@[reassoc]
theorem reducedSingularHomologySuspension_naturality {x₀ : X} {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) (k : ℕ) :
    reducedSingularHomologySuspension R x₀ k ≫
        (reducedSingularHomologyFunctor R (k + 1)).map (TopCat.ofHom (map f hf)) =
      (reducedSingularHomologyFunctor R k).map (TopCat.ofHom f) ≫
        reducedSingularHomologySuspension R y₀ k := by
  have h : (map f hf).comp (toReduced x₀) = (toReduced y₀).comp (UnreducedSuspension.map f) :=
    ContinuousMap.ext fun z ↦ (UnreducedSuspension.toReduced_map f hf z).symm
  simp only [reducedSingularHomologySuspension, Category.assoc, ← Functor.map_comp,
    ← TopCat.ofHom_comp, h]
  rw [TopCat.ofHom_comp, Functor.map_comp, Iso.inv_comp_eq,
    UnreducedSuspension.reducedSingularHomologyIso_hom_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The collapse `SX → ΣX` of the base arc induces isomorphisms on reduced homology when the
basepoint is closed and a neighbourhood of it deforms into it. -/
theorem isIso_reducedSingularHomologyFunctor_map_toReduced {x₀ : X}
    (hx₀ : IsClosed ({x₀} : Set X)) (N : NeighborhoodDeformation ({x₀} : Set X)) (n : ℕ) :
    IsIso ((reducedSingularHomologyFunctor R n).map (TopCat.ofHom (toReduced x₀))) :=
  TopPair.isIso_reducedSingularHomologyFunctor_map_of_isQuotientMap_of_contractibleSpace R
    (TopCat.ofHom (toReduced x₀)) (UnreducedSuspension.isQuotientMap_toReduced x₀)
    (fun _ ↦ UnreducedSuspension.toReduced_eq_basepoint_iff x₀)
    (fun _ hz _ _ h ↦ (UnreducedSuspension.toReduced_eq_toReduced_iff.1 h).resolve_right
      fun h ↦ hz h.1)
    (UnreducedSuspension.isClosed_baseArc x₀ hx₀)
    ⟨UnreducedSuspension.baseArcNeighborhoodDeformation N⟩ n

/-- **The suspension isomorphism for the reduced suspension.** The suspension homomorphism
`H~ₖ(X) ⟶ H~ₖ₊₁(ΣX)` is an isomorphism when the basepoint is closed and a neighbourhood of it
deforms into it. -/
theorem isIso_reducedSingularHomologySuspension {x₀ : X} (hx₀ : IsClosed ({x₀} : Set X))
    (N : NeighborhoodDeformation ({x₀} : Set X)) (k : ℕ) :
    IsIso (reducedSingularHomologySuspension R x₀ k) :=
  have := isIso_reducedSingularHomologyFunctor_map_toReduced R hx₀ N (k + 1)
  IsIso.comp_isIso

end ReducedSuspension

end TauCeti
