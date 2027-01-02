/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.InvariantAction
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Fppf

/-!
# Torsors of comodule algebras as torsors of schemes

Let `G = Spec H` be an affine group over a ring `R`, and let `A` be a comodule algebra of `H`, so
that `G` acts on `Spec A`. Let `B → A` be a homomorphism of `R`-algebras with values in the
coinvariants. Then `Spec A` is a scheme over `Spec B` with an action of the base change `G_B`
(`TauCeti.ComoduleAlgebra.specModObjOver`).

There are two notions of a torsor in this situation. In coordinates, `A` is a torsor over `B` when
it is faithfully flat over `B` and the Galois map `A ⊗[B] A → A ⊗[R] H` is bijective
(`TauCeti.ComoduleAlgebra.IsTorsor`). In the category of schemes over `Spec B`, the scheme `Spec A`
is a torsor under `G_B` for the fppf topology when the action is simply transitive and `Spec A` has
sections fppf locally (`CategoryTheory.GrothendieckTopology.IsTorsor`). If `G` is flat, a torsor of
schemes is a torsor in coordinates. If `G` is of finite presentation, a torsor in coordinates is a
torsor of schemes.

## Main results

* `TauCeti.ComoduleAlgebra.isTorsor_of_isTorsor_specModObjOver`: for flat `G`, if `Spec A` is a
  torsor over `Spec B` under `G_B`, for a topology coarser than the fpqc topology, then `A` is a
  torsor over `B` in coordinates.
* `TauCeti.ComoduleAlgebra.IsTorsor.isTorsor_specModObjOver`: for `G` of finite presentation, if `A`
  is a torsor over `B` in coordinates, then `Spec A` is an fppf torsor over `Spec B` under `G_B`.
* `TauCeti.ComoduleAlgebra.isTorsor_specModObjOver_iff`: the resulting equivalence for `G` flat and
  of finite presentation.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques* I, North-Holland, 1970, Chapitre III, §4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.ComoduleAlgebra

universe u

variable (R H B A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R H A] [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

variable {R H B A} in
/-- **Torsors of schemes are coordinate torsors.** Let `G = Spec H` be a flat affine group over `R`,
and `B → A` a homomorphism from an `R`-algebra to the coinvariants of a comodule algebra of `H`. If
`Spec A` is a torsor over `Spec B` under `G_B`, for a topology coarser than the fpqc topology, then
`A` is faithfully flat over `B` and its Galois map is bijective. -/
theorem isTorsor_of_isTorsor_specModObjOver [Module.Flat R H]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology)
    (h : letI := specModObjOver R H B A hB
      (J.over (Spec (.of B))).IsTorsor (GroupScheme.hopfSpecOver H (Spec.algebraMap R B))
        (Over.mk (Spec.algebraMap B A))) :
    IsTorsor R H B A := by
  let := specModObjOver R H B A hB
  have : Flat (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)).X.hom :=
    have := (moduleFlat_iff_flat_hopfSpec R (.of R H)).1 ‹_›
    inferInstanceAs (Flat (pullback.snd _ _))
  have hflat : Flat (Spec.algebraMap B A) := GroupScheme.flat_of_isTorsor hJ h
  have hsurj : Surjective (Spec.algebraMap B A) := GroupScheme.surjective_of_isTorsor hJ h
  exact ⟨hB, RingHom.faithfullyFlat_algebraMap_iff.1 <|
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap B A))).1 ⟨hflat, hsurj⟩,
    (isIso_leftSMul_specModObjOver_iff R H B A hB).1 h.isIso_leftSMul⟩

variable {R H B A} in
/-- **Coordinate torsors are fppf torsors.** Let `G = Spec H` be an affine group of finite
presentation over `R`. If `A` is a torsor over `B` in coordinates, then `Spec A` is a torsor over
`Spec B` under `G_B` for the fppf topology. -/
theorem IsTorsor.isTorsor_specModObjOver [Algebra.FinitePresentation R H]
    (hA : IsTorsor R H B A) :
    letI := specModObjOver R H B A hA.algebraMap_mem
    (Scheme.fppfTopology.over (Spec (.of B))).IsTorsor
      (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)) (Over.mk (Spec.algebraMap B A)) := by
  let := specModObjOver R H B A hA.algebraMap_mem
  have := hA.faithfullyFlat
  exact ⟨(isIso_leftSMul_specModObjOver_iff R H B A hA.algebraMap_mem).2 hA.bijective_galoisMap,
    (Scheme.fppfTopology.coversTop_over_iff _).2
      (generate_singleton_SpecMap_mem_fppfTopology_of_bijective_galoisMap hA.algebraMap_mem
        hA.bijective_galoisMap)⟩

/-- **Coordinate torsors and fppf torsors.** Let `G = Spec H` be a flat affine group of finite
presentation over `R`, and `B → A` a homomorphism from an `R`-algebra to the coinvariants of a
comodule algebra of `H`. Then `Spec A` is a torsor over `Spec B` under `G_B` for the fppf topology
if and only if `A` is faithfully flat over `B` and its Galois map is bijective. -/
theorem isTorsor_specModObjOver_iff [Module.Flat R H] [Algebra.FinitePresentation R H]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := specModObjOver R H B A hB
    (Scheme.fppfTopology.over (Spec (.of B))).IsTorsor
      (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)) (Over.mk (Spec.algebraMap B A)) ↔
      IsTorsor R H B A :=
  ⟨isTorsor_of_isTorsor_specModObjOver hB Scheme.fppfTopology_le_fpqcTopology,
    fun hA ↦ hA.isTorsor_specModObjOver⟩

end TauCeti.ComoduleAlgebra
