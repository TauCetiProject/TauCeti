/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Comma.Over.Lift

/-!
# Fibres of homomorphisms of abelian varieties on points

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K`. For a `K`-algebra `L`, the
fibre of `A(L) → B(L)` over a point `Q` is the set of lifts of the morphism `Q : Spec L ⟶ B` along
`f` as morphisms of schemes (`AbelianVariety.Points.fiberEquiv`): such a lift is automatically a
morphism over `K`. This gives the following facts about points.

* `AbelianVariety.Points.natCard_ker_mapHom_eq_natCard_comp_eq`: the kernel of `A(L) → B(L)` has as
  many elements as the set of lifts of the image of any `L`-valued point of `A`.
* `AbelianVariety.Points.finite_ker_mapHom`: if `f` is finite, then the kernel of `A(L) → B(L)` is
  finite for every reduced `K`-algebra `L` whose spectrum has finitely many connected components,
  for instance a domain.
* `AbelianVariety.Points.mem_range_map_of_mapHom_eq_map`: if `f` is unramified, then the points in
  the fibre over a point with values in a separably closed field `Ω` have values in `Ω`.
* `AbelianVariety.Points.mapHom_surjective_of_isAlgClosed`: if `f` is surjective, for instance an
  isogeny, then `A(Ω) → B(Ω)` is surjective for every algebraically closed extension `Ω` of `K`.
  When `f` is smooth it is enough that `Ω` be separably closed
  (`AbelianVariety.exists_comp_eq_of_isSepClosed`).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety.Points

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- The points of `A` with values in `L` lying over a point `Q` of `B` are the lifts of the
underlying morphism of schemes of `Q` along `f`. -/
noncomputable def fiberEquiv (f : A ⟶ B) {L : Type u} [CommRing L] [Algebra K L]
    (Q : B.Points L) :
    {P : A.Points L // mapHom L f P = Q} ≃
      {l : Spec (.of L) ⟶ A.toScheme // l ≫ Hom.toSchemeHom f = Q.toMul.left} :=
  (Additive.toMul.subtypeEquiv fun P ↦ by
    rw [← toMul_mapHom, Additive.toMul.injective.eq_iff]).trans
    ((Hom.toOverHom f).liftEquiv Q.toMul)

@[simp]
theorem fiberEquiv_apply_val (f : A ⟶ B) {L : Type u} [CommRing L] [Algebra K L]
    (Q : B.Points L) (P : {P : A.Points L // mapHom L f P = Q}) :
    (fiberEquiv f Q P).val = P.val.toMul.left := by
  rw [fiberEquiv]
  exact (Hom.toOverHom f).liftEquiv_apply_val _ _

@[simp]
theorem fiberEquiv_symm_apply_val_left (f : A ⟶ B) {L : Type u} [CommRing L] [Algebra K L]
    (Q : B.Points L) (l : {l : Spec (.of L) ⟶ A.toScheme // l ≫ Hom.toSchemeHom f = Q.toMul.left}) :
    ((fiberEquiv f Q).symm l).val.toMul.left = l.val := by
  rw [fiberEquiv]
  exact (Hom.toOverHom f).liftEquiv_symm_apply_val_left _ _

/-- All nonempty fibres of `A(L) → B(L)` have as many elements as the kernel: the kernel is in
bijection with the scheme-theoretic lifts along `f` of the image of any `L`-valued point `P` of
`A`. -/
theorem natCard_ker_mapHom_eq_natCard_comp_eq (f : A ⟶ B) {L : Type u} [CommRing L] [Algebra K L]
    (P : A.Points L) :
    Nat.card (mapHom L f).ker =
      Nat.card {l : Spec (.of L) ⟶ A.toScheme // l ≫ Hom.toSchemeHom f =
        (mapHom L f P).toMul.left} :=
  Nat.card_congr (((mapHom L f).fiberEquivKer P).symm.trans (fiberEquiv f _))

/-- The kernel of a finite homomorphism of abelian varieties on points with values in a reduced ring
whose spectrum has finitely many connected components, for instance a domain, is finite. -/
theorem finite_ker_mapHom (f : A ⟶ B) [IsFinite (Hom.toSchemeHom f)] (L : Type u) [CommRing L]
    [IsReduced L] [Finite (ConnectedComponents (PrimeSpectrum L))] [Algebra K L] :
    Finite (mapHom L f).ker := by
  -- the underlying space of `Spec L` is the prime spectrum of `L`, by definition
  have : Finite (ConnectedComponents (Spec (.of L))) :=
    inferInstanceAs (Finite (ConnectedComponents (PrimeSpectrum L)))
  -- the zero of `B(L)` is the zero of `B(K)`, viewed over `L`
  have h0 : (0 : B.Points L).toMul.left =
      Spec.map (CommRingCat.ofHom (Algebra.ofId K L).toRingHom) ≫ (0 : B.Points K).toMul.left := by
    rw [← map_zero (map (Algebra.ofId K L)), toMul_map_left]
  -- the kernel is the fibre over `0` by definition
  exact (fiberEquiv f 0).finite_iff.mpr (h0 ▸ (Hom.toSchemeHom f).finite_comp_eq_comp _ _)

/-- **The fibres of an unramified homomorphism do not change under extension of a separably closed
field.** Let `f : A ⟶ B` be unramified, for instance étale, and `ψ : Ω → L` a homomorphism of
`K`-algebras from a separably closed field to a ring with connected or empty spectrum, for instance
a local ring or a domain. A point `P` of `A` with values in `L` whose image under `f` comes from a
point `Q` with values in `Ω` itself comes from a point with values in `Ω`. -/
theorem mem_range_map_of_mapHom_eq_map (f : A ⟶ B) [FormallyUnramified (Hom.toSchemeHom f)]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [CommRing L]
    [PreconnectedSpace (PrimeSpectrum L)] [Algebra K L] (ψ : Ω →ₐ[K] L) {P : A.Points L}
    {Q : B.Points Ω} (h : mapHom L f P = map ψ Q) :
    P ∈ (map ψ : A.Points Ω →+ A.Points L).range := by
  have := isProper_toSchemeHom f
  -- the underlying space of `Spec L` is the prime spectrum of `L`, by definition
  have : PreconnectedSpace (Spec (.of L)) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum L))
  cases isEmpty_or_nonempty (Spec (.of L))
  · -- over the zero ring there is only one point
    exact ⟨0, Points.ext ((isInitialOfIsEmpty (X := Spec (.of L))).hom_ext _ _)⟩
  have : ConnectedSpace (Spec (.of L)) := ⟨‹_›⟩
  obtain ⟨⟨l, hl⟩, hl'⟩ :=
    ((Hom.toSchemeHom f).bijective_comp_of_connectedSpace_of_formallyUnramified
      (Spec.map (CommRingCat.ofHom ψ.toRingHom)) Q.toMul.left).2
      ⟨P.toMul.left, by rw [← toMul_map_left, ← h, toMul_mapHom, Over.comp_left]⟩
  refine ⟨((fiberEquiv f Q).symm ⟨l, hl⟩).val, ?_⟩
  ext1
  rw [toMul_map_left, fiberEquiv_symm_apply_val_left]
  exact congrArg Subtype.val hl'

/-- **A surjective homomorphism of abelian varieties is surjective on geometric points**: for an
algebraically closed extension `Ω` of `K`, the map `A(Ω) → B(Ω)` is surjective. -/
theorem mapHom_surjective_of_isAlgClosed (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] : Function.Surjective (mapHom Ω f) := by
  intro Q
  obtain ⟨l, hl⟩ := (Scheme.Hom.exists_comp_eq_iff_mem_range (Hom.toSchemeHom f) Q.toMul.left).mpr
    ((Hom.toSchemeHom f).surjective _)
  exact ⟨_, ((fiberEquiv f Q).symm ⟨l, hl⟩).property⟩

end TauCeti.AlgebraicGeometry.AbelianVariety.Points
