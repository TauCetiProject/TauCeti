/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Product

/-!
# The Weyl group of a product of split maximal tori

Let `G k`, for `k` in a finite type, be affine groups of finite type over a ring `R`, with split
maximal tori `T k`. The product of the tori is a split maximal torus of `∏ k, G k`
(`TauCeti.SplitMaximalTorus.pi`), and its character lattice is the product of those of the `T k`. A
point of `∏ k, G k` acts on the product torus exactly as its components act on the `T k`. So, over a
ring with connected spectrum, the Weyl group of the product torus is the product of the Weyl groups
of the `T k`.

The Weyl group of a torus is here the group of the automorphisms of its characters which are induced
by conjugation by rational points, as in `BialgHom.weylGroup`. An element of it for the product
torus is not assumed to preserve the character lattices of the factors. This is proved: if the point
`g` acts through `w`, then the component at `k` of `w(t)` depends only on the component of `t` at
`k`, as it is the conjugate of the latter by the component of `g`.

## Main results

* `TauCeti.SplitMaximalTorus.conjugatesBy_pi_iff`: a point acts on the product torus through a
  product of endomorphisms exactly when its components act through the factors.
* `TauCeti.SplitMaximalTorus.mem_weylGroup_pi_iff`: the Weyl group of the product torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open CategoryTheory WithConv TauCeti.DiagonalizableGroup

universe u v

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {κ : Type*} [Finite κ] [DecidableEq κ]
  {H : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}
  (T : ∀ k, SplitMaximalTorus R (H k) (r k))
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

omit [Finite κ] in
/-- The inclusion of a factor followed by the projection to it is the identity. -/
private theorem piProjection_comp_piInclusion (k : κ) :
    (SplitTorus.piProjection φ k).hom.hom.comp (SplitTorus.piInclusion φ k).hom.hom =
      .id (Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ)) := by
  refine MonoidHom.ext fun χ ↦ ?_
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective (α := _ →₀ ℤ) χ
  refine (congrArg (SplitTorus.piProjection φ k).hom.hom
    (SplitTorus.piInclusion_ofAdd φ k χ)).trans ((SplitTorus.piProjection_ofAdd φ k _).trans ?_)
  exact congrArg Multiplicative.ofAdd (by rw [AddEquiv.symm_apply_apply, Pi.single_eq_same])

omit [Finite κ] in
/-- Compatibility with the inclusion of a factor, as an identity of homomorphisms and on
characters. -/
private theorem comp_piInclusion_eq_iff {k : κ}
    {w : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    {v : Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ) →*
      Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ)} :
    w.comp (SplitTorus.piInclusion φ k).hom.hom =
        (SplitTorus.piInclusion φ k).hom.hom.comp v ↔
      ∀ χ, w (.ofAdd (φ (Pi.single k χ))) = .ofAdd (φ (Pi.single k (v (.ofAdd χ)).toAdd)) := by
  have hl (χ : ULift.{u} (Fin (r k)) →₀ ℤ) := SplitTorus.piInclusion_ofAdd φ k χ
  refine ⟨fun h χ ↦ ?_, fun h ↦ MonoidHom.ext fun χ ↦ ?_⟩
  · exact (congrArg w (hl χ)).symm.trans ((DFunLike.congr_fun h (.ofAdd χ)).trans (hl _))
  · obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective (α := _ →₀ ℤ) χ
    exact (congrArg w (hl χ)).trans ((h χ).trans (hl _).symm)

omit [Finite κ] in
/-- If `w` maps the characters of the factor `k` to themselves, then a left inverse of `w` induces a
left inverse of the induced homomorphism. -/
private theorem comp_comp_eq_id (k : κ)
    {w w' : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (hw : w.comp (SplitTorus.piInclusion φ k).hom.hom = (SplitTorus.piInclusion φ k).hom.hom.comp
      (((SplitTorus.piProjection φ k).hom.hom.comp w).comp
        (SplitTorus.piInclusion φ k).hom.hom))
    (h : w'.comp w = .id _) :
    (((SplitTorus.piProjection φ k).hom.hom.comp w').comp
        (SplitTorus.piInclusion φ k).hom.hom).comp
      (((SplitTorus.piProjection φ k).hom.hom.comp w).comp
        (SplitTorus.piInclusion φ k).hom.hom) =
      .id (Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ)) := by
  rw [MonoidHom.comp_assoc _ (SplitTorus.piInclusion φ k).hom.hom, ← hw, MonoidHom.comp_assoc,
    ← MonoidHom.comp_assoc _ w, h, MonoidHom.id_comp, piProjection_comp_piInclusion]

section Points

variable {B : Type v} [CommRing B] [Algebra R B]
  {g : WithConv (CommHopfAlgCat.iteratedTensorProduct.{u, u} R H →ₐ[R] B)}

/-- The equation `g t = w(t) g` for a point `t` of the product torus, tested on the factors. -/
private theorem mul_mapDomain_eq_iff
    (w : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin n) →₀ ℤ))
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) →ₐ[R] B)) :
    g * (pi T φ).coordinateMap.hom.mapDomain t =
        (pi T φ).coordinateMap.hom.mapDomain (pointsMap w t) * g ↔
      ∀ k, (CommHopfAlgCat.includeFactor.{u, u} R H k).hom.mapDomain g *
          (T k).coordinateMap.hom.mapDomain
            (pointsMap (SplitTorus.piInclusion φ k).hom.hom t) =
        (T k).coordinateMap.hom.mapDomain
            (pointsMap (w.comp (SplitTorus.piInclusion φ k).hom.hom) t) *
          (CommHopfAlgCat.includeFactor.{u, u} R H k).hom.mapDomain g := by
  rw [← (CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, v, u} R
    (CommAlgCat.of R B) H).injective.eq_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply,
    iteratedTensorProductPointsMulEquiv_mapDomain_pi_coordinateMap,
    iteratedTensorProductPointsMulEquiv_mapDomain_pi_coordinateMap,
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain,
    pointsMap_comp, MonoidHom.comp_apply]

/-- **The action of a point on a product of split tori is the action of its components on the
factors.** -/
theorem conjugatesBy_pi_iff
    {w : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    {v : ∀ k, Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ) →*
      Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ)}
    (h : ∀ k χ, w (.ofAdd (φ (Pi.single k χ))) =
      .ofAdd (φ (Pi.single k (v k (.ofAdd χ)).toAdd))) :
    (pi T φ).coordinateMap.hom.ConjugatesBy g w ↔
      ∀ k, (T k).coordinateMap.hom.ConjugatesBy
        ((CommHopfAlgCat.includeFactor.{u, u} R H k).hom.mapDomain g) (v k) := by
  simp_rw [← comp_piInclusion_eq_iff] at h
  refine ⟨fun hg k ↦ (BialgHom.conjugatesBy_iff _).2 fun t ↦ ?_,
    fun hg ↦ (BialgHom.conjugatesBy_iff _).2 fun t ↦ ?_⟩
  · have ht := (mul_mapDomain_eq_iff T φ w _).1 (hg.mapValue_mul_mapDomain
      (IsScalarTower.toAlgHom R B _) (pointsMap (SplitTorus.piProjection φ k).hom.hom t)) k
    rwa [h, pointsMap_comp, MonoidHom.comp_apply, ← MonoidHom.comp_apply (pointsMap _),
      ← pointsMap_comp, piProjection_comp_piInclusion, pointsMap_id, MonoidHom.id_apply,
      BialgHom.mapDomain_mapValue_apply] at ht
  · refine (mul_mapDomain_eq_iff T φ w t).2 fun k ↦ ?_
    rw [h, pointsMap_comp, MonoidHom.comp_apply, BialgHom.mapDomain_mapValue_apply]
    exact (hg k).mapValue_mul_mapDomain _ _

/-- A point which acts on the product torus through `w` maps the characters of every factor to
characters of this factor. -/
private theorem comp_piInclusion_eq [Nontrivial B]
    {w : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (hg : (pi T φ).coordinateMap.hom.ConjugatesBy g w) (k : κ) :
    w.comp (SplitTorus.piInclusion φ k).hom.hom = (SplitTorus.piInclusion φ k).hom.hom.comp
      (((SplitTorus.piProjection φ k).hom.hom.comp w).comp
        (SplitTorus.piInclusion φ k).hom.hom) := by
  let ι := (SplitTorus.piInclusion φ k).hom.hom
  let ρ := (SplitTorus.piProjection φ k).hom.hom
  -- The points `t` and `t'` of the product torus have the same component at `k`.
  let t := groupLikePoint R B (.id (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
  let t' := pointsMap (ι.comp ρ) t
  have key := (mul_mapDomain_eq_iff T φ w _).1
    (hg.mapValue_mul_mapDomain (IsScalarTower.toAlgHom R B _) t) k
  have key' := (mul_mapDomain_eq_iff T φ w _).1
    (hg.mapValue_mul_mapDomain (IsScalarTower.toAlgHom R B _) t') k
  have ht : pointsMap ι t' = pointsMap ι t := by
    rw [← MonoidHom.comp_apply, ← pointsMap_comp, MonoidHom.comp_assoc,
      piProjection_comp_piInclusion, MonoidHom.comp_id]
  rw [ht, key] at key'
  have := BialgHom.mapDomain_injective_of_surjective _ (T k).surjective (mul_right_cancel key')
  rw [← MonoidHom.comp_apply, ← pointsMap_comp, pointsMap_groupLikePoint, pointsMap_groupLikePoint,
    MonoidHom.id_comp, MonoidHom.id_comp] at this
  exact groupLikePoint_injective R B this

end Points

variable [ConnectedSpace (PrimeSpectrum R)]

/-- **The Weyl group of a product of split maximal tori is the product of the Weyl groups.** An
automorphism of the characters of the product torus lies in its Weyl group exactly when it acts on
the characters of every factor through an element of the Weyl group of this factor. -/
theorem mem_weylGroup_pi_iff {w : MulAut (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))} :
    w ∈ BialgHom.weylGroup (pi T φ).coordinateMap.hom (pi T φ).surjective ↔
      ∃ v : ∀ k, BialgHom.weylGroup (T k).coordinateMap.hom (T k).surjective,
        ∀ k χ, w (.ofAdd (φ (Pi.single k χ))) =
          .ofAdd (φ (Pi.single k ((v k).val (.ofAdd χ)).toAdd)) := by
  simp_rw [BialgHom.mem_weylGroup_iff_exists_conjugatesBy]
  constructor
  · rintro ⟨g, hg⟩
    have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    have hw := comp_piInclusion_eq T φ hg
    have hw' := comp_piInclusion_eq T φ hg.inv
    -- The automorphism of the characters of the factor `k`.
    let v (k : κ) : MulAut (Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ)) :=
      MonoidHom.toMulEquiv _ _
        (comp_comp_eq_id φ k (hw k) (MonoidHom.ext w.symm_apply_apply))
        (comp_comp_eq_id φ k (hw' k) (MonoidHom.ext w.apply_symm_apply))
    have hv (k : κ) := (comp_piInclusion_eq_iff φ (v := (v k).toMonoidHom)).1 (hw k)
    exact ⟨fun k ↦ ⟨v k, (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ _).2
      ⟨_, (conjugatesBy_pi_iff T φ hv).1 hg k⟩⟩, hv⟩
  · rintro ⟨v, hv⟩
    choose g hg using fun k ↦
      (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ _).1 (v k).property
    refine ⟨(CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, u, u} R (.of R R) H).symm g,
      (conjugatesBy_pi_iff T φ (v := fun k ↦ (v k).val.toMonoidHom) hv).2 fun k ↦ ?_⟩
    have h := CommHopfAlgCat.mapDomain_iteratedTensorProductPointsMulEquiv_symm.{u, u, u} R
      (.of R R) H g k
    exact h.symm ▸ hg k

end TauCeti.SplitMaximalTorus
