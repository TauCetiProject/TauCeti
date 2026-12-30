/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent

/-!
# Isogenies that split over a maximal torus

Over a field of characteristic zero, let `G' → G` be an isogeny from a connected group to a
reductive group. It induces an isomorphism of Lie algebras, so the Lie algebra does not see its
kernel. A maximal torus does: the kernel is central, hence contained in every maximal torus of `G'`.
This file proves that the isogeny is an isomorphism as soon as the inclusion of a split maximal
torus `T → G` lifts to a homomorphism `T → G'`.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsIsogeny.isIso_of_comp_eq_coordinateMap`: in characteristic zero, an
  isogeny from a connected group to a reductive group is an isomorphism if a split maximal torus
  lifts along it.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 (centralizers of maximal tori) and 23
  (isogenies of reductive groups).
-/

public section

open CategoryTheory

universe u

namespace TauCeti.CommHopfAlgCat.IsIsogeny

variable {k : Type u} [Field k] [CharZero k] {K C : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k K] {r : ℕ} {f : K ⟶ C}
  {τ : C ⟶ (DiagonalizableGroup.coordinateRing k
    (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj}

/-- The lifted torus contains every closed central subgroup of `Spec C`. -/
private theorem kerOfSurjective_le_of_isCentral (hf : IsIsogeny f)
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) (hC : geometricallyConnectedCommHopfAlgProperty k C)
    (hτ : f ≫ τ = T.coordinateMap) (hτs : Function.Surjective τ.hom) {I : HopfIdeal k C}
    (hI : I.IsCentral) : HopfIdeal.kerOfSurjective τ.hom hτs ≤ I := by
  have := hf.finiteType_target
  have hCr : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k C) :=
    (reductiveCommHopfAlgProperty_iff_of_isIsogeny (Q := FiniteTypeCommHopfAlgCat.of k K)
      (G := FiniteTypeCommHopfAlgCat.of k C) f hf hC).mp hK
  have := hK.smooth
  have := hCr.smooth
  have := hC.connectedSpace
  have hker := hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  have hcomp : τ.hom.comp f.hom = T.coordinateMap.hom := by
    rw [← _root_.CommHopfAlgCat.hom_comp, hτ]
  refine BialgHom.kerOfSurjective_le_of_isCentral hτs (fun y hy ↦ ?_) hI
  -- The image of `y` in `Lie(Spec K)` has weight zero, so it is tangent to `T`.
  have hy' : Derivation.dualCotangentMap f.hom y ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
    rw [← hcomp, ← hf.map_dualCotangentMap_adjointWeightSpace hker]
    exact Submodule.mem_map_of_mem hy
  have hT := (T.mem_adjointWeightSpace_one_iff hK).mp hy'
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap, T.lieSubalgebra_definingIdeal,
    LieHom.mem_range, ← hcomp] at hT
  obtain ⟨e, he⟩ := hT
  rw [derivationCompLieHom_comp, LieHom.comp_apply, ← derivationCompLieHom_apply] at he
  rw [BialgHom.lieSubalgebra_kerOfSurjective]
  exact ⟨e, (hf.derivationCompLieHom_bijective_of_etaleKernel hker).injective he⟩

/-- **An isogeny along which a split maximal torus lifts is an isomorphism.** In characteristic
zero, let `Spec C → Spec K` be an isogeny from a connected group to a reductive group with split
maximal torus `T`. If the inclusion of `T` factors through `Spec C`, then the isogeny is an
isomorphism. -/
theorem isIso_of_comp_eq_coordinateMap (hf : IsIsogeny f)
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) (hC : geometricallyConnectedCommHopfAlgProperty k C)
    (hτ : f ≫ τ = T.coordinateMap) : IsIso f := by
  have hτs : Function.Surjective τ.hom := .of_comp (g := f.hom) <| by
    rw [← BialgHom.coe_comp, ← _root_.CommHopfAlgCat.hom_comp, hτ]
    exact T.surjective
  have hker := hf.kerOfSurjective_le_of_isCentral hK T hC hτ hτs
    (hf.isCentralIsogeny_of_charZero hC).isCentral_kernelHopfIdeal
  -- The lifted torus maps isomorphically to `T`, so it meets the kernel trivially.
  have h := (kernelHopfIdeal f).comapOfSurjective_map τ.hom hτs
  rw [← kernelHopfIdeal_comp, hτ, kernelHopfIdeal_eq_augmentation_of_surjective _ T.surjective,
    HopfIdeal.comapOfSurjective_augmentation, sup_eq_left.mpr hker] at h
  exact hf.isIso_iff_kernelHopfIdeal_eq_augmentation.mpr h.symm

end TauCeti.CommHopfAlgCat.IsIsogeny
