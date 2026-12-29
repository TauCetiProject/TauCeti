/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent

/-!
# Isogenies that split over a maximal torus

An isogeny `G' → G` of connected reductive groups induces an isomorphism of Lie algebras in
characteristic zero, so the Lie algebra does not see its kernel. A maximal torus does: the kernel
is central, hence contained in every maximal torus of `G'`. This file proves that an isogeny onto a
reductive group `G` is an isomorphism as soon as the inclusion of a split maximal torus `T → G`
lifts to a homomorphism `T → G'`.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsIsogeny.isIso_of_comp_eq_coordinateMap`: an isogeny onto a reductive
  group is an isomorphism if a split maximal torus lifts along it.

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

/-- Every closed central subgroup of `Spec C` is contained in the lifted torus: the functions
vanishing on the torus vanish on the central subgroup. -/
private theorem mem_of_isCentral (hf : IsIsogeny f)
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) (hC : geometricallyConnectedCommHopfAlgProperty k C)
    (hτ : f ≫ τ = T.coordinateMap) {I : HopfIdeal k C} (hI : I.IsCentral) {x : C}
    (hx : τ.hom x = 0) : x ∈ I := by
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
  have hτs : Function.Surjective τ.hom := fun y ↦
    (T.surjective y).imp' f.hom fun a ha ↦ by rw [← ha, ← hcomp, BialgHom.comp_apply]
  -- Choose a cocharacter of the torus whose centralizer in `Spec C` is as small as possible.
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights τ.hom)
    fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp h).1 rfl
  let L := Cocharacter.leviDefiningHopfIdeal (τ.hom.cocharacter ψ)
  have hLI : L ≤ I :=
    (BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal _).trans_le
      (hI.centralizerHopfIdeal_le _)
  suffices h : HopfIdeal.kerOfSurjective τ.hom hτs ≤ L from
    hLI (h ((HopfIdeal.mem_kerOfSurjective _ _).mpr hx))
  -- That centralizer is connected, so it is enough to compare Lie algebras.
  refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
    (τ.hom.cocharacter
      ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal ?_
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
    Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun χ hχ y hy ↦ ?_
  by_cases h₁ : χ = 1
  · subst h₁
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
    rw [Submodule.mem_comap, LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_kerOfSurjective]
    exact ⟨e, (hf.derivationCompLieHom_bijective_of_etaleKernel hker).injective he⟩
  · by_cases hy₀ : y = 0
    · exact hy₀ ▸ zero_mem _
    · exact absurd hχ (hψ χ ((Derivation.mem_nontrivialAdjointWeights ..).mpr
        ⟨h₁, fun h ↦ hy₀ ((Submodule.eq_bot_iff _).mp h y hy)⟩))

/-- **An isogeny along which a split maximal torus lifts is an isomorphism.** In characteristic
zero, let `Spec C → Spec K` be an isogeny from a connected group to a reductive group with split
maximal torus `T`. If the inclusion of `T` factors through `Spec C`, then the isogeny is an
isomorphism. -/
theorem isIso_of_comp_eq_coordinateMap (hf : IsIsogeny f)
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) (hC : geometricallyConnectedCommHopfAlgProperty k C)
    (hτ : f ≫ τ = T.coordinateMap) : IsIso f := by
  have hcentral := (hf.isCentralIsogeny_of_charZero hC).isCentral_kernelHopfIdeal
  refine hf.isIso_iff_kernelHopfIdeal_eq_augmentation.mpr
    (le_antisymm (HopfIdeal.le_augmentation k C _) fun x hx ↦ ?_)
  rw [HopfIdeal.mem_augmentation] at hx
  -- Correct `x` by a function pulled back from `Spec K` so that it vanishes on the torus.
  obtain ⟨a, ha⟩ := T.surjective (τ.hom x)
  have ha' : τ.hom (f.hom a) = τ.hom x := by
    rw [← ha, ← hτ, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  have hε : Coalgebra.counit (R := k) a = 0 := by
    rw [← CoalgHomClass.counit_comp_apply T.coordinateMap.hom, ha,
      CoalgHomClass.counit_comp_apply, hx]
  have hsub := hf.mem_of_isCentral hK T hC hτ hcentral (x := x - f.hom a)
    (by rw [map_sub, ha', sub_self])
  have h := (kernelHopfIdeal f).toIdeal.add_mem (HopfIdeal.mem_toIdeal.mpr hsub)
    (HopfIdeal.mem_toIdeal.mpr (mem_kernelHopfIdeal_of_mem_augmentation f hε))
  rwa [sub_add_cancel] at h

end TauCeti.CommHopfAlgCat.IsIsogeny
