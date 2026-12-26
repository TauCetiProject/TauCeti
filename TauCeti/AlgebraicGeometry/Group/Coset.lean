/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import TauCeti.AlgebraicGeometry.Group.Cartier
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.OfCoset
public import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Cartier's theorem for cosets in a group scheme

Let `A` be a group scheme over a ring `V`, and `Spec S ⟶ A` a monomorphism over `V`, with `S` of
finite type over `V`, whose image is stable under `(x, y, z) ↦ x * y⁻¹ * z` on `T`-points for every
scheme `T` over `V`. After a base change where `Spec S` has a point, it is a coset of a subgroup
scheme, in the sense of the functor of points. Let `K` be a field of characteristic zero over `V`.

The base change of `Spec S` to `K` is smooth over `K`. Over an algebraic closure `L` of `K`, the
base change is empty or has an `L`-point; a point turns it into a group scheme over `L`
(`CategoryTheory.Adjunction.grpObjOfPointedCoset`), which is smooth by Cartier's theorem
(`TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero`); and smoothness descends from `L` to
`K`. So `K ⊗[V] S` is reduced. For `K` algebraically closed, a reduced algebra of finite type over
`K` is separated by its `K`-points; so if moreover `S` is flat over `V` and `V ⟶ K` is injective,
then `S` embeds in `K ⊗[V] S`, and every nonzero element of `S` is nonzero at some `V`-algebra map
`S ⟶ K`.

## Main results

* `TauCeti.AlgebraicGeometry.smooth_pullback_snd_of_coset`: the base change of `Spec S` to a field
  `K` of characteristic zero is smooth over `K`.
* `TauCeti.AlgebraicGeometry.isReduced_tensorProduct_of_coset`: `K ⊗[V] S` is reduced.
* `TauCeti.AlgebraicGeometry.exists_algHom_apply_ne_zero_of_coset`: for `S` flat over `V ⊆ K` and
  `K` algebraically closed, every nonzero element of `S` is nonzero at a `V`-algebra map `S ⟶ K`.

## References

* P. Cartier, *Groupes algébriques et groupes formels*, Colloque sur la théorie des groupes
  algébriques (Bruxelles, 1962), pp. 87–111, for the theorem that group schemes of finite type
  over a field of characteristic zero are smooth.
* Compare `New.Variety.cartier` (`Lib/Shimura/CongruenceRelation/KernelReduction`, in the folder
  `grh` of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for Cartier's theorem for finite flat schemes
  with a monomorphism to a group scheme whose image is stable under `x − y + z`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

variable {V K S : Type u} [CommRing V] [Field K] [CharZero K] [Algebra V K] [CommRing S]
  [Algebra V S] [Algebra.FiniteType V S] {A : Over (Spec (.of V))} [GrpObj A]
  {i : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V S))) ⟶ A} [Mono i]

/-- **A coset in a group scheme is smooth in characteristic zero.** Let `Spec S ⟶ A` be a
monomorphism over `V` to a group scheme, with `S` of finite type, whose image is stable under
`(x, y, z) ↦ x * y⁻¹ * z` on `T`-points for every scheme `T` over `V`. For every field `K` of
characteristic zero over `V`, the base change of `Spec S` to `K` is smooth over `K`. -/
theorem smooth_pullback_snd_of_coset
    (hi : ∀ ⦃T : Over (Spec (.of V))⦄
      (x y z : T ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V S)))),
      ∃ w, w ≫ i = x ≫ i * (y ≫ i)⁻¹ * z ≫ i) :
    Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap V S)))
      (Spec.map (CommRingCat.ofHom (algebraMap V K)))) := by
  let L := AlgebraicClosure K
  let s : Spec (.of S) ⟶ Spec (.of V) := Spec.map (CommRingCat.ofHom (algebraMap V S))
  let f : Spec (.of L) ⟶ Spec (.of V) := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap V K))
  have hf : f = Spec.map (CommRingCat.ofHom (algebraMap V L)) :=
    (Spec.map_comp _ _).symm.trans
      (by rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
  have : LocallyOfFiniteType s := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)
  -- Over the algebraic closure `L` of `K`, the base change is empty or has an `L`-point.
  have hL : Smooth (pullback.snd s f) := by
    cases subsingleton_or_nontrivial (L ⊗[V] S)
    · have : Subsingleton (S ⊗[V] L) := (Algebra.TensorProduct.comm V S L).toEquiv.subsingleton
      have : IsEmpty ↥(Spec (.of (S ⊗[V] L))) :=
        inferInstanceAs (IsEmpty (PrimeSpectrum (S ⊗[V] L)))
      have : IsEmpty ↥(pullback s f) := Function.isEmpty (hf ▸ (pullbackSpecIso V S L).hom)
      infer_instance
    · obtain ⟨ψ, -⟩ := exists_algHom_apply_ne_zero_of_not_isNilpotent (k := L) (K := L)
        (x := (1 : L ⊗[V] S)) not_isNilpotent_one
      -- An `L`-point `φ` turns it into a group scheme with unit `φ`, smooth by Cartier's theorem.
      let φ : S →ₐ[V] L := (ψ.restrictScalars V).comp Algebra.TensorProduct.includeRight
      let a : (Over.map f).obj (𝟙_ (Over (Spec (.of L)))) ⟶ Over.mk s :=
        Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
          simp [s, hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap])
      let : GrpObj ((Over.pullback f).obj (Over.mk s)) :=
        (Over.mapPullbackAdj f).grpObjOfPointedCoset hi a
      -- `(Over.pullback f).obj (Over.mk s)` is by definition `Over.mk (pullback.snd s f)`
      -- (`Over.pullback_obj_left`, `Over.pullback_obj_hom`). After `simp only` with those lemmas
      -- instance search fails on the result, so the instances are stated on that definitional
      -- form with `inferInstanceAs`, and the conclusion `Smooth (pullback.snd s f)` is read off
      -- `smooth_of_grpObj_of_charZero` by the same definitional equality.
      have : IsAffine ((Over.pullback f).obj (Over.mk s)).left :=
        inferInstanceAs (IsAffine (pullback s f))
      have : LocallyOfFiniteType ((Over.pullback f).obj (Over.mk s)).hom :=
        inferInstanceAs (LocallyOfFiniteType (pullback.snd s f))
      exact smooth_of_grpObj_of_charZero ((Over.pullback f).obj (Over.mk s))
  -- Smoothness descends along `Spec L ⟶ Spec K`.
  have hKL : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong hKL ?_
  rw [← pullbackLeftPullbackSndIso_hom_snd]
  infer_instance

/-- Let `Spec S ⟶ A` be a monomorphism over `V` to a group scheme, with `S` of finite type, whose
image is stable under `(x, y, z) ↦ x * y⁻¹ * z` on `T`-points for every scheme `T` over `V`. For
every field `K` of characteristic zero over `V`, `K ⊗[V] S` is reduced. -/
theorem isReduced_tensorProduct_of_coset
    (hi : ∀ ⦃T : Over (Spec (.of V))⦄
      (x y z : T ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V S)))),
      ∃ w, w ≫ i = x ≫ i * (y ≫ i)⁻¹ * z ≫ i) : IsReduced (K ⊗[V] S) := by
  have := smooth_pullback_snd_of_coset (K := K) hi
  have : AlgebraicGeometry.IsReduced (pullback
      (Spec.map (CommRingCat.ofHom (algebraMap V S)))
      (Spec.map (CommRingCat.ofHom (algebraMap V K)))) :=
    Scheme.Hom.isReduced_of_smooth (pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap V S)))
      (Spec.map (CommRingCat.ofHom (algebraMap V K))))
  have : AlgebraicGeometry.IsReduced (Spec (.of (S ⊗[V] K))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso V S K).inv
  have : IsReduced (S ⊗[V] K) := (affine_isReduced_iff _).1 this
  exact isReduced_of_injective (Algebra.TensorProduct.comm V K S)
    (Algebra.TensorProduct.comm V K S).injective

variable [IsAlgClosed K]

/-- **Cartier's theorem for cosets.** Let `V` be a subring of an algebraically closed field `K` of
characteristic zero, `S` a flat `V`-algebra of finite type, and `Spec S ⟶ A` a monomorphism over
`V` to a group scheme whose image is stable under `(x, y, z) ↦ x * y⁻¹ * z` on `T`-points for every
scheme `T` over `V`. Then every nonzero element of `S` is nonzero at some `V`-algebra map
`S ⟶ K`. -/
theorem exists_algHom_apply_ne_zero_of_coset [Module.Flat V S] [FaithfulSMul V K]
    (hi : ∀ ⦃T : Over (Spec (.of V))⦄
      (x y z : T ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V S)))),
      ∃ w, w ≫ i = x ≫ i * (y ≫ i)⁻¹ * z ≫ i)
    {s : S} (hs : s ≠ 0) : ∃ φ : S →ₐ[V] K, φ s ≠ 0 := by
  have := isReduced_tensorProduct_of_coset (K := K) hi
  have h : (1 : K) ⊗ₜ[V] s ≠ 0 := fun h ↦ hs <|
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective V K)
      (h.trans (map_zero _).symm)
  obtain ⟨ψ, hψ⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) h
  exact ⟨(ψ.restrictScalars V).comp Algebra.TensorProduct.includeRight, hψ⟩

end TauCeti.AlgebraicGeometry
