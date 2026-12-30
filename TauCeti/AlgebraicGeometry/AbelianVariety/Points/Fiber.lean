/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Comma.Over.Lift

/-!
# Fibres of homomorphisms of abelian varieties on points

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K`. For a `K`-algebra `L`, the
fibre of `A(L) → B(L)` over a point `Q` is the set of lifts of the morphism `Q : Spec L ⟶ B` along
`f` as morphisms of schemes (`AbelianVariety.Points.fiberEquiv`): such a lift is automatically a
morphism over `K`. This gives two facts about points.

* `AbelianVariety.Points.finite_ker_mapHom`: if `f` is finite, then the kernel of `A(L) → B(L)` is
  finite for every `K`-algebra `L` that is a domain.
* `AbelianVariety.Points.mapHom_surjective_of_isAlgClosed`: if `f` is surjective, for instance an
  isogeny, then `A(Ω) → B(Ω)` is surjective for every algebraically closed extension `Ω` of `K`.
  When `f` is étale it is enough that `Ω` be separably closed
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

/-- The kernel of a finite homomorphism of abelian varieties on points with values in a domain, for
instance a field, is finite. -/
theorem finite_ker_mapHom (f : A ⟶ B) [IsFinite (Hom.toSchemeHom f)] (L : Type u) [CommRing L]
    [IsDomain L] [Algebra K L] : Finite (mapHom L f).ker := by
  -- over the fraction field `F`, the kernel is the fibre over `0` by definition
  let F := FractionRing L
  have : Finite (mapHom F f).ker := (fiberEquiv f 0).finite_iff.mpr
    ((Hom.toSchemeHom f).finite_comp_eq (0 : B.Points F).toMul.left)
  -- a point with values in `L` is determined by its values in `F`, as `A` is separated
  let φ := IsScalarTower.toAlgHom K L F
  have : IsDominant (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective L F)).trans_le bot_le)⟩
  have : IsReduced (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))).left :=
    inferInstanceAs (IsReduced (Spec (.of L)))
  refine .of_injective (β := (mapHom F f).ker) (fun P ↦ ⟨map φ P.val, by
    rw [AddMonoidHom.mem_ker, ← map_mapHom, P.property, map_zero]⟩) fun P Q h ↦ ?_
  have h' := congr(($(congrArg Subtype.val h)).toMul.left)
  simp only [toMul_map_left] at h'
  exact Subtype.ext <| Points.ext <|
    ext_of_isDominant_of_isSeparated A.toOver.hom ((Over.w _).trans (Over.w _).symm) _ h'

/-- **A surjective homomorphism of abelian varieties is surjective on geometric points**: for an
algebraically closed extension `Ω` of `K`, the map `A(Ω) → B(Ω)` is surjective. -/
theorem mapHom_surjective_of_isAlgClosed (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] : Function.Surjective (mapHom Ω f) := by
  intro Q
  obtain ⟨l, hl⟩ := (Scheme.Hom.exists_comp_eq_iff_mem_range (Hom.toSchemeHom f) Q.toMul.left).mpr
    ((Hom.toSchemeHom f).surjective _)
  exact ⟨_, ((fiberEquiv f Q).symm ⟨l, hl⟩).property⟩

end TauCeti.AlgebraicGeometry.AbelianVariety.Points
