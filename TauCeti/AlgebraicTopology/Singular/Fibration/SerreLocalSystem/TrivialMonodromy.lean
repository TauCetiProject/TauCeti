/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
-- Lets instance search find the trivial-monodromy hypotheses below when `π₁(B, b)` is trivial.
public import TauCeti.RepresentationTheory.IsTrivial

/-!
# Serre fibrations with trivial monodromy on the homology of the fibre

Let `p : E ⟶ B` be a Serre fibration over a path-connected space. If `π₁(B, b)` acts trivially on
the homology `H_q(p⁻¹(b); N)` of the fibre over `b`, then the local system of fibre homology
`b' ↦ H_q(p⁻¹(b'); N)` (`TauCeti.TopCat.serreFiberLocalSystem`) is isomorphic to the constant system
at `H_q(p⁻¹(b); N)`, by transport along paths from `b`. This applies in every degree when `π₁(B, b)`
is trivial, for instance when `B` is simply connected: instance search then finds the hypothesis on
the monodromy (`Representation.isTrivial_of_subsingleton`).

## Main definitions

* `TauCeti.TopCat.serreFiberLocalSystemIsoConstantOfIsTrivial`: the local system of fibre homology
  with trivial monodromy at `b` is the constant system at the homology of the fibre over `b`.

## Main results

* `TauCeti.TopCat.serreFiberLocalSystemIsoConstantOfIsTrivial_inv_app`: the inverse of this
  isomorphism is transport along any path from `b`.
* `TauCeti.TopCat.serreFiberLocalSystemMapOver_comp_serreFiberLocalSystemIsoConstantOfIsTrivial_hom`:
  a map over `B` corresponds to the map it induces on the homology of the fibre over `b`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory

universe w u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {R : Type w} [Ring R]
  (N : ModuleCat.{u} R) (q : ℕ) [PathConnectedSpace B] (b : B)

/-- Over a path-connected base, if `π₁(B, b)` acts trivially on the homology `H_q(p⁻¹(b); N)` of the
fibre over `b`, then the local system of fibre homology of `p` in degree `q` is isomorphic to the
constant system at `H_q(p⁻¹(b); N)`, by transport along paths from `b`. -/
def serreFiberLocalSystemIsoConstantOfIsTrivial
    [(LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystem hp N q) b).IsTrivial] :
    serreFiberLocalSystem hp N q ≅ (LocalCoefficientSystem.constantFunctor B).obj
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj N).obj (p.fiber b)) :=
  LocalCoefficientSystem.isoConstantOfIsTrivial b (serreFiberLocalSystem hp N q) ≪≫
    (LocalCoefficientSystem.constantFunctor B).mapIso
      (serreFiberLocalSystemObjIso hp N q (FundamentalGroupoid.mk b))

/-- At a point `b'`, the inverse of `serreFiberLocalSystemIsoConstantOfIsTrivial` is transport
along any path from `b` to `b'`. -/
theorem serreFiberLocalSystemIsoConstantOfIsTrivial_inv_app
    [(LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystem hp N q) b).IsTrivial]
    {b' : B} (γ : Path b b') :
    (serreFiberLocalSystemIsoConstantOfIsTrivial hp N q b).inv.app (FundamentalGroupoid.mk b') =
      fiberHomologyTransport hp N q γ ≫
        (serreFiberLocalSystemObjIso hp N q (FundamentalGroupoid.mk b')).inv := by
  rw [serreFiberLocalSystemIsoConstantOfIsTrivial, Iso.trans_inv, NatTrans.comp_app,
    LocalCoefficientSystem.isoConstantOfIsTrivial_inv_app b _ (Path.Homotopic.Quotient.mk γ),
    serreFiberLocalSystem_map_mk]
  simp

/-- The forward trivialization transports fibre homology along the reversed path. -/
theorem serreFiberLocalSystemIsoConstantOfIsTrivial_hom_app
    [(LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystem hp N q) b).IsTrivial]
    {b' : B} (γ : Path b b') :
    (serreFiberLocalSystemIsoConstantOfIsTrivial hp N q b).hom.app (FundamentalGroupoid.mk b') =
      (serreFiberLocalSystemObjIso hp N q (FundamentalGroupoid.mk b')).hom ≫
        fiberHomologyTransport hp N q γ.symm := by
  rw [serreFiberLocalSystemIsoConstantOfIsTrivial, Iso.trans_hom, NatTrans.comp_app,
    LocalCoefficientSystem.isoConstantOfIsTrivial_hom_app b _ (Path.Homotopic.Quotient.mk γ)]
  rw [← Groupoid.inv_eq_inv]
  change (serreFiberLocalSystem hp N q).map
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm)) ≫ _ = _
  rw [serreFiberLocalSystem_map_mk]
  simp

/-- A map `f` over `B` between Serre fibrations with trivial monodromy in degree `q` corresponds,
under the trivializations `serreFiberLocalSystemIsoConstantOfIsTrivial`, to the map that `f` induces
on the homology of the fibres over `b`. -/
@[reassoc]
theorem serreFiberLocalSystemMapOver_comp_serreFiberLocalSystemIsoConstantOfIsTrivial_hom
    {E'' : _root_.TopCat.{u}} {p'' : E'' ⟶ B} (hp'' : serreFibrations p'') {f : E ⟶ E''}
    (hf : f ≫ p'' = p)
    [(LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystem hp N q) b).IsTrivial]
    [(LocalCoefficientSystem.monodromyRepresentation
      (serreFiberLocalSystem hp'' N q) b).IsTrivial] :
    serreFiberLocalSystemMapOver hp hp'' N hf q ≫
        (serreFiberLocalSystemIsoConstantOfIsTrivial hp'' N q b).hom =
      (serreFiberLocalSystemIsoConstantOfIsTrivial hp N q b).hom ≫
        (LocalCoefficientSystem.constantFunctor B).map
          (((singularHomologyFunctor (ModuleCat.{u} R) q).obj N).map
            (f.preimageMap hf {b})) := by
  rw [serreFiberLocalSystemIsoConstantOfIsTrivial, serreFiberLocalSystemIsoConstantOfIsTrivial,
    Iso.trans_hom, Iso.trans_hom,
    LocalCoefficientSystem.isoConstantOfIsTrivial_hom_naturality_assoc, Category.assoc]
  simp [← Functor.map_comp]

end TauCeti.TopCat
