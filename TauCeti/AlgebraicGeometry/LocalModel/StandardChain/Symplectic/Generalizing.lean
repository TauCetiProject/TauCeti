/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Lift
import TauCeti.AlgebraicGeometry.Morphisms.LocalLift
import TauCeti.AlgebraicGeometry.SpecialFiber.Flat
import TauCeti.Topology.Sober

/-!
# The symplectic incidence scheme of a lattice chain is universally generalizing

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin (2m)` be a strictly increasing
family of lattice indices that is stable under the duality `j ↦ -j`. The symplectic incidence scheme
`TauCeti.AlgebraicGeometry.standardSymplecticChainScheme O π m a` classifies the families of
summands `F_i ⊆ A^(2m)` of rank `m` that are compatible with the transitions of the standard
periodic lattice chain `a` and whose members at dual lattices annihilate each other. This file
proves that all its base changes are generalizing over the base, for every `O` and `π`.
Consequently, over a domain every point is a specialization of a point of the generic fibre.

Over a discrete valuation ring this is the topological half of the flatness of the local model of
`GSp_{2m}`: a locally Noetherian scheme with reduced special fibre is flat when its generic fibre is
dense. So the scheme is flat over a discrete valuation ring if its special fibre is reduced; this
file does not prove that it is.

The proof lifts every point over a field to a local domain with a prescribed kernel in the base;
this is `TauCeti.AlgebraicGeometry.exists_isLocalRing_lift_symplecticChain`.

## The hypotheses on the chain

Neither hypothesis on `a` can be dropped. In both of the following examples `O` is a discrete
valuation ring with uniformizer `π`, and the special fibre contains a family whose dimension exceeds
that of the generic fibre, so that the generic points of the special fibre do not all lift.

* The chain has to be strictly increasing. For `m = 2` and `a = (0, 3, 1)`, which is stable under
  `j ↦ -j`, the transitions compose to multiplication by `π ^ 2` around the chain. The generic
  fibre has dimension `3`. The special fibre contains the family of dimension `5` in which `F_0` is
  any Lagrangian, `F_1` is any plane orthogonal to `e_0`, and `F_2` is the orthogonal of `F_1`.
* The chain has to be self-dual. For `m = 3` and `a = (0, 2)`, the generic fibre is the Lagrangian
  Grassmannian, of dimension `6`. The special fibre contains the family of dimension `7` in which
  `F_0` is any Lagrangian that contains `e_4` and `e_5`, and `F_1` is any subspace of dimension `3`
  of `F_0 + ⟨e_0, e_1⟩`.

## Main results

* `TauCeti.AlgebraicGeometry.universally_generalizingMap_standardSymplecticChainScheme_hom`: every
  base change of the symplectic incidence scheme is generalizing.
* `TauCeti.AlgebraicGeometry.dense_preimage_genericPoint_standardSymplecticChainScheme`: its generic
  fibre over a domain is dense.
* `TauCeti.AlgebraicGeometry.flat_standardSymplecticChainScheme_hom_of_isReduced_specialFiber`: it
  is flat over a discrete valuation ring if its special fibre is reduced.

## References

* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the scheme, its flatness, and the reduction of flatness to reducedness of the special fibre
  and lifting of its generic points.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {r m : ℕ} {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin (m + m)}

/-- Every point of the symplectic incidence scheme over a field `k` lifts to a point over a domain.
For a ring `A` over `O` that maps to `k` and a prime `𝔮` of `A` below the kernel of this map, the
domain can be chosen to be an `A`-algebra with kernel `𝔮`. -/
private theorem exists_lift (ha : StrictMono a) (hdual : ∀ i, ∃ j, a j = -a i)
    {A : CommRingCat.{u}} {k : Type u} [Field k] (α : .of O ⟶ A) (κ : A ⟶ .of k)
    {𝔮 : Ideal A} [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker κ.hom)
    (g : Spec (.of k) ⟶ (standardSymplecticChainScheme O π m a).left)
    (hg : g ≫ (standardSymplecticChainScheme O π m a).hom = Spec.map κ ≫ Spec.map α) :
    ∃ (R : CommRingCat.{u}) (_ : IsDomain R) (φ : A ⟶ R) (ψ : R ⟶ .of k)
      (p : Spec R ⟶ (standardSymplecticChainScheme O π m a).left),
        RingHom.ker φ.hom = 𝔮 ∧ φ ≫ ψ = κ ∧ Spec.map ψ ≫ p = g ∧
          p ≫ (standardSymplecticChainScheme O π m a).hom = Spec.map φ ≫ Spec.map α := by
  let : Algebra O A := α.hom.toAlgebra
  let : Algebra A k := κ.hom.toAlgebra
  let : Algebra O k := (κ.hom.comp α.hom).toAlgebra
  have : IsScalarTower O A k := .of_algebraMap_eq' rfl
  let g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O k))) ⟶
      standardSymplecticChainScheme O π m a := Over.homMk g (by
    simp only [hg, Over.mk_hom, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
      CommRingCat.ofHom_comp, CommRingCat.ofHom_hom])
  obtain ⟨⟨N, hstep, horth⟩, hN⟩ :=
    standardSymplecticChainSchemeHomEquivPi.symm.surjective g'
  rw [IsScalarTower.algebraMap_apply O A k] at hstep
  obtain ⟨R, _, _, _, _, f, M, -, hker, hM, hM', hMN⟩ :=
    exists_isLocalRing_lift_symplecticChain h𝔮 ha hdual hstep horth
  let : Algebra O R := ((algebraMap A R).comp (algebraMap O A)).toAlgebra
  have : IsScalarTower O A R := .of_algebraMap_eq' rfl
  rw [← IsScalarTower.algebraMap_apply] at hM
  refine ⟨.of R, inferInstance, CommRingCat.ofHom (algebraMap A R), CommRingCat.ofHom f,
    (standardSymplecticChainSchemeHomEquivPi.symm ⟨M, hM, hM'⟩).left, hker,
    CommRingCat.hom_ext f.comp_algebraMap, ?_, ?_⟩
  · exact (SpecMap_comp_standardSymplecticChainSchemeHomEquivPi_symm_left (f.restrictScalars O)
      hMN).trans congr(($hN).left)
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_hom α, ← CommRingCat.ofHom_comp,
      ← RingHom.algebraMap_toAlgebra α.hom, ← IsScalarTower.algebraMap_eq O A R]
    exact Over.w _

/-- **The symplectic incidence scheme is universally generalizing.** For a strictly increasing and
self-dual lattice chain, all base changes of the symplectic incidence scheme are generalizing over
the base, as they would be if it were flat. There is no hypothesis on `O` or `π`. -/
theorem universally_generalizingMap_standardSymplecticChainScheme_hom (ha : StrictMono a)
    (hdual : ∀ i, ∃ j, a j = -a i) :
    (topologically GeneralizingMap).universally (standardSymplecticChainScheme O π m a).hom := by
  refine Scheme.Hom.universally_generalizingMap_of_forall_exists_lift _
    fun κ g b hg 𝔮 _ h𝔮 ↦ ?_
  obtain ⟨α, rfl⟩ := Spec.map_surjective b
  exact exists_lift π ha hdual α κ h𝔮 g hg

/-- The symplectic incidence scheme of a strictly increasing and self-dual lattice chain is
generalizing over the base. -/
theorem generalizingMap_standardSymplecticChainScheme_hom (ha : StrictMono a)
    (hdual : ∀ i, ∃ j, a j = -a i) :
    GeneralizingMap (standardSymplecticChainScheme O π m a).hom :=
  universally_generalizingMap_standardSymplecticChainScheme_hom π ha hdual _ _ _
    IsPullback.of_id_snd

/-- **The generic fibre is dense.** Over a domain, the generic fibre of the symplectic incidence
scheme of a strictly increasing and self-dual lattice chain is dense. -/
theorem dense_preimage_genericPoint_standardSymplecticChainScheme [IsDomain O] (ha : StrictMono a)
    (hdual : ∀ i, ∃ j, a j = -a i) :
    Dense ((standardSymplecticChainScheme O π m a).hom ⁻¹' {genericPoint (Spec (.of O))}) :=
  (generalizingMap_standardSymplecticChainScheme_hom π ha hdual).dense_preimage_genericPoint

/-- **Flatness from the special fibre.** Over a discrete valuation ring, the symplectic incidence
scheme of a strictly increasing and self-dual lattice chain is flat if its special fibre is
reduced. -/
theorem flat_standardSymplecticChainScheme_hom_of_isReduced_specialFiber [IsDomain O]
    [IsDiscreteValuationRing O] (ha : StrictMono a) (hdual : ∀ i, ∃ j, a j = -a i)
    [IsReduced (specialFiber O (standardSymplecticChainScheme O π m a).hom).left] :
    Flat (standardSymplecticChainScheme O π m a).hom := by
  have : IsLocallyNoetherian (standardSymplecticChainScheme O π m a).left :=
    LocallyOfFiniteType.isLocallyNoetherian (standardSymplecticChainScheme O π m a).hom
  exact (Scheme.Hom.flat_iff_dense_setOf_ne_closedPoint _).2
    (Scheme.Hom.dense_setOf_ne_closedPoint_of_generalizingMap
      (IsDiscreteValuationRing.not_a_field O) _
      (generalizingMap_standardSymplecticChainScheme_hom π ha hdual))

end TauCeti.AlgebraicGeometry
