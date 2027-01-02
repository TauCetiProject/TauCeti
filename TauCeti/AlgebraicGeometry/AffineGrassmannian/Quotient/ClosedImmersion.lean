/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Isogeny
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.GeneralLinear
import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.ClosedImmersion
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Composition

/-!
# Proper schemes in loop Grassmannians are closed

Let `G` be an affine group scheme over `k` which is a closed subgroup of some `GLₙ`; over a Dedekind
domain, and in particular over a field, every flat affine group scheme of finite type is one. We
show that every monomorphism from a proper scheme `X` over `k` to the loop Grassmannian `Gr_G` is a
closed immersion. The map `Gr_G ⟶ Gr_{GLₙ}` is a monomorphism, `Gr_{GLₙ}` is the lattice functor,
and this is an ind-scheme presented by projective schemes, so the statement follows from the one for
schemes: a proper monomorphism is a closed immersion.

This is used to compare loop Grassmannians along a homomorphism `G' ⟶ G`. If `Gr_G' ⟶ Gr_G` is a
monomorphism, then it restricts to a closed immersion on every subfunctor of `Gr_G'` represented by
a proper scheme, such as the flag curve of a rank-one group. The map of loop Grassmannians is a
monomorphism if `G' ⟶ G` is a central isogeny whose kernel has rank prime to the characteristic, by
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Isogeny`. We do not say that the map
`Gr_G' ⟶ Gr_G` itself is a closed immersion, and we do not describe its image.

The loop Grassmannian takes values in a larger universe than the functor of points of a scheme, so
the latter is composed with `uliftFunctor`.

## Main results

* `TauCeti.HopfAlgebra.isClosedImmersion_loopGrassmannian_generalLinear_of_mono`: monomorphisms from
  proper schemes to `Gr_{GLₙ}` are closed immersions.
* `TauCeti.HopfAlgebra.isClosedImmersion_loopGrassmannian_of_mono_loopGrassmannianMap`,
  `TauCeti.HopfAlgebra.isClosedImmersion_loopGrassmannian_of_mono_of_surjective`,
  `TauCeti.HopfAlgebra.isClosedImmersion_loopGrassmannian_of_mono`: monomorphisms from
  proper schemes to `Gr_G` are closed immersions, if some homomorphism `G ⟶ GLₙ` induces a
  monomorphism of loop Grassmannians, for a closed subgroup `G` of `GLₙ`, and for `G` flat of finite
  type over a Dedekind domain.
* `TauCeti.HopfAlgebra.exists_mono_loopGrassmannianMap_coordinateHopfAlgebra`: in the last case some
  homomorphism `G ⟶ GLₙ` induces a monomorphism of loop Grassmannians.
* `CommHopfAlgCat.Hom.isClosedImmersion_comp_loopGrassmannianMap_of_mono_loopGrassmannianMap`,
  `CommHopfAlgCat.Hom.isClosedSubfunctor_image_loopGrassmannianMap_of_mono_loopGrassmannianMap`:
  the comparison along a homomorphism `G' ⟶ G` that induces a monomorphism of loop Grassmannians,
  over a commutative ring, if some homomorphism `G ⟶ GLₙ` induces a monomorphism of loop
  Grassmannians;
  `CommHopfAlgCat.Hom.isClosedImmersion_comp_loopGrassmannianMap`,
  `CommHopfAlgCat.Hom.isClosedSubfunctor_image_loopGrassmannianMap`: the case of `G` flat of finite
  type over a Dedekind domain.
* `IsCentralIsogeny.isClosedImmersion_comp_loopGrassmannianMap_of_isUnit_rankAtStalk`,
  `IsCentralIsogeny.isClosedImmersion_comp_loopGrassmannianMap_of_natCast_finrank_ne_zero`
  (namespace `TauCeti.CommHopfAlgCat`): the comparison along a central isogeny whose kernel has
  invertible rank, over a Dedekind domain and over a field.
* `TauCeti.HopfAlgebra.exists_isIndProjectiveIndScheme_iso_loopGrassmannian_of_isClosedImmersion`:
  if `Gr_G ⟶ Gr_{GLₙ}` is a closed immersion, then `Gr_G` is ind-projective.

## References

* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, proof of Proposition 5.2.3.
* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
  (2008), 118–198, §6.a.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.HopfAlgebra

universe u

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

namespace TauCeti.HopfAlgebra

/-- **Proper schemes in the loop Grassmannian of `GLₙ` are closed.** Every monomorphism from a
proper scheme over a commutative ring `k` to the loop Grassmannian of `GLₙ` is a closed
immersion. -/
theorem isClosedImmersion_loopGrassmannian_generalLinear_of_mono [IsProper X.hom] {n : ℕ}
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k (GeneralLinear.coordinateHopfAlgebra k n)).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion p := by
  let e := AffineGrassmannian.loopGrassmannianIsoLatticeFunctor k n
  -- Up to universe lifting, `p` is a monomorphism `q` to the lattice functor.
  let hU := fullyFaithfulULiftFunctor.{u + 1, u}.whiskeringRight (CommAlgCat.{u} k)ᵒᵖᵒᵖ
  let q := hU.preimage (p ≫ e.hom)
  have hq : Functor.whiskerRight q uliftFunctor.{u + 1} = p ≫ e.hom := hU.map_preimage _
  have : Mono q := by
    have := hU.faithful
    have : Mono (Functor.whiskerRight q uliftFunctor.{u + 1}) := by rw [hq]; infer_instance
    exact ((Functor.whiskeringRight (CommAlgCat.{u} k)ᵒᵖᵒᵖ _ _).obj
      uliftFunctor.{u + 1, u}).mono_of_mono_map this
  refine .of_comp (p := e.hom) (hq ▸ FunctorOfPoints.IsClosedImmersion.whiskerRight_uliftFunctor ?_)
  refine (AffineGrassmannian.isIndProjectiveIndScheme_latticeFunctor k n).isClosedImmersion_of_mono
    (fun Y hY ↦ ?_) q
  have : IsProper Y.hom := Scheme.IsProjectiveOver.isProper (R := k) (X := Y.left)
  infer_instance

variable {H : _root_.CommHopfAlgCat.{u} k}

/-- Let `ψ` be a homomorphism from the coordinate Hopf algebra of `GLₙ` that induces a monomorphism
of loop Grassmannians `Gr_G ⟶ Gr_{GLₙ}`, and let `X` be a proper scheme over `k`. Every monomorphism
from `X` to the loop Grassmannian of `G` is a closed immersion. -/
theorem isClosedImmersion_loopGrassmannian_of_mono_loopGrassmannianMap [IsProper X.hom] {n : ℕ}
    (ψ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H) [Mono ψ.loopGrassmannianMap]
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k H).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion p := by
  have : Mono ψ.loopGrassmannianMap.hom := (sheafToPresheaf _ _).map_mono ψ.loopGrassmannianMap
  exact (isClosedImmersion_loopGrassmannian_generalLinear_of_mono
    (p ≫ ψ.loopGrassmannianMap.hom)).of_comp

/-- **Proper schemes in the loop Grassmannian of a linear group are closed.** Let `G` be a closed
subgroup of `GLₙ` over a commutative ring `k`, given by a surjection `ψ` from the coordinate Hopf
algebra of `GLₙ`, and let `X` be a proper scheme over `k`. Every monomorphism from `X` to the loop
Grassmannian of `G` is a closed immersion. -/
theorem isClosedImmersion_loopGrassmannian_of_mono_of_surjective [IsProper X.hom] {n : ℕ}
    {ψ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H} (hψ : Function.Surjective ψ.hom)
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k H).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion p :=
  have := ψ.mono_loopGrassmannianMap_of_surjective hψ
  isClosedImmersion_loopGrassmannian_of_mono_loopGrassmannianMap ψ p

variable (H) in
/-- A flat affine group scheme `G` of finite type over a Dedekind domain has a homomorphism to some
`GLₙ` that induces a monomorphism of loop Grassmannians. -/
theorem exists_mono_loopGrassmannianMap_coordinateHopfAlgebra [IsDedekindDomain k]
    [Module.Flat k H] [Algebra.FiniteType k H] :
    ∃ (n : ℕ) (ψ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H), Mono ψ.loopGrassmannianMap := by
  obtain ⟨n, ψ, hψ⟩ := Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective (k := k) (H := H)
  exact ⟨n, CommHopfAlgCat.ofHom ψ,
    (CommHopfAlgCat.ofHom ψ).mono_loopGrassmannianMap_of_surjective hψ⟩

/-- **Proper schemes in a loop Grassmannian are closed.** Let `G` be a flat affine group scheme of
finite type over a Dedekind domain `k`, for instance over a field, and `X` a proper scheme over `k`.
Every monomorphism from `X` to the loop Grassmannian of `G` is a closed immersion. -/
theorem isClosedImmersion_loopGrassmannian_of_mono [IsDedekindDomain k] [Module.Flat k H]
    [Algebra.FiniteType k H] [IsProper X.hom]
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k H).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion p := by
  obtain ⟨n, ψ, _⟩ := exists_mono_loopGrassmannianMap_coordinateHopfAlgebra H
  exact isClosedImmersion_loopGrassmannian_of_mono_loopGrassmannianMap ψ p

/-- Let `ψ` be a homomorphism from the coordinate Hopf algebra of `GLₙ` that induces a closed
immersion of loop Grassmannians `Gr_G ⟶ Gr_{GLₙ}`. Then `Gr_G` is an ind-projective ind-scheme, up
to lifting the values to a larger universe. -/
theorem exists_isIndProjectiveIndScheme_iso_loopGrassmannian_of_isClosedImmersion {n : ℕ}
    {ψ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H}
    (hψ : FunctorOfPoints.IsClosedImmersion ψ.loopGrassmannianMap.hom) :
    ∃ F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u, F.IsIndProjectiveIndScheme ∧
      Nonempty ((loopGrassmannian k H).obj ≅ F ⋙ uliftFunctor.{u + 1}) := by
  let e := AffineGrassmannian.loopGrassmannianIsoLatticeFunctor k n
  obtain ⟨S, hS, i, -⟩ := (hψ.comp (.of_isIso e.hom)).exists_iso_comp_uliftFunctor
  refine ⟨S.toFunctor, (AffineGrassmannian.isIndProjectiveIndScheme_latticeFunctor k n
    ).of_isClosedImmersion (fun Y Z f _ hZ ↦ ?_) hS.isClosedImmersion_ι, ⟨i⟩⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k f.left

end TauCeti.HopfAlgebra

namespace CommHopfAlgCat.Hom

variable {H K : _root_.CommHopfAlgCat.{u} k} (φ : H ⟶ K) [Mono φ.loopGrassmannianMap]
  [IsProper X.hom]

section General

variable {n : ℕ} (ψ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H) [Mono ψ.loopGrassmannianMap]
include ψ

/-- **Closed comparison of proper pieces of loop Grassmannians.** Let `G' ⟶ G` be a homomorphism of
affine group schemes over a commutative ring `k` that induces a monomorphism of loop Grassmannians,
and suppose that some homomorphism `ψ : G ⟶ GLₙ` does so too, such as the inclusion of a closed
subgroup. If a proper scheme `X` over `k` has a monomorphism to `Gr_G'`, the composite
`X ⟶ Gr_G' ⟶ Gr_G` is a closed immersion. -/
theorem isClosedImmersion_comp_loopGrassmannianMap_of_mono_loopGrassmannianMap
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k K).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion (p ≫ φ.loopGrassmannianMap.hom) :=
  have : Mono φ.loopGrassmannianMap.hom := (sheafToPresheaf _ _).map_mono φ.loopGrassmannianMap
  isClosedImmersion_loopGrassmannian_of_mono_loopGrassmannianMap ψ _

/-- In the situation of
`CommHopfAlgCat.Hom.isClosedImmersion_comp_loopGrassmannianMap_of_mono_loopGrassmannianMap`, let `Z`
be a subfunctor of `Gr_G'` represented by a proper scheme. Its image in `Gr_G` is a closed
subfunctor. -/
theorem isClosedSubfunctor_image_loopGrassmannianMap_of_mono_loopGrassmannianMap
    {Z : Subfunctor (loopGrassmannian k K).obj}
    (e : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ≅ Z.toFunctor) :
    FunctorOfPoints.IsClosedSubfunctor (Z.image φ.loopGrassmannianMap.hom) := by
  have h := (φ.isClosedImmersion_comp_loopGrassmannianMap_of_mono_loopGrassmannianMap ψ
    (e.hom ≫ Z.ι)).isClosedSubfunctor_range
  rwa [Subfunctor.range_comp, Subfunctor.range_comp, Subfunctor.range_eq_top,
    Subfunctor.image_top, Subfunctor.range_ι] at h

end General

variable [IsDedekindDomain k] [Module.Flat k H] [Algebra.FiniteType k H]

/-- **Closed comparison over a Dedekind domain.** Let `G' ⟶ G` be a homomorphism of affine group
schemes over a Dedekind domain `k`, with `G` flat of finite type, that induces a monomorphism of
loop Grassmannians. If a proper scheme `X` over `k` has a monomorphism to `Gr_G'`, the composite
`X ⟶ Gr_G' ⟶ Gr_G` is a closed immersion. -/
theorem isClosedImmersion_comp_loopGrassmannianMap
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k K).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion (p ≫ φ.loopGrassmannianMap.hom) := by
  obtain ⟨n, ψ, _⟩ := exists_mono_loopGrassmannianMap_coordinateHopfAlgebra H
  exact φ.isClosedImmersion_comp_loopGrassmannianMap_of_mono_loopGrassmannianMap ψ p

/-- In the situation of `CommHopfAlgCat.Hom.isClosedImmersion_comp_loopGrassmannianMap`, let `Z` be
a subfunctor of `Gr_G'` represented by a proper scheme. Its image in `Gr_G` is a closed
subfunctor. -/
theorem isClosedSubfunctor_image_loopGrassmannianMap {Z : Subfunctor (loopGrassmannian k K).obj}
    (e : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ≅ Z.toFunctor) :
    FunctorOfPoints.IsClosedSubfunctor (Z.image φ.loopGrassmannianMap.hom) := by
  obtain ⟨n, ψ, _⟩ := exists_mono_loopGrassmannianMap_coordinateHopfAlgebra H
  exact φ.isClosedSubfunctor_image_loopGrassmannianMap_of_mono_loopGrassmannianMap ψ e

end CommHopfAlgCat.Hom

namespace TauCeti.CommHopfAlgCat

/-- **Closed comparison along central isogenies of invertible rank.** Let `G' ⟶ G` be a central
isogeny of affine group schemes over a Dedekind domain `k`, with `G` flat of finite type, whose
kernel has constant rank `n` invertible in `k`. If a proper scheme `X` over `k` has a monomorphism
to `Gr_G'`, the composite `X ⟶ Gr_G' ⟶ Gr_G` is a closed immersion. -/
theorem IsCentralIsogeny.isClosedImmersion_comp_loopGrassmannianMap_of_isUnit_rankAtStalk
    [IsDedekindDomain k] [IsProper X.hom] {H K : _root_.CommHopfAlgCat.{u} k} [Module.Flat k H]
    [Algebra.FiniteType k H] {φ : H ⟶ K} (hφ : IsCentralIsogeny φ) {n : ℕ} (hu : IsUnit (n : k))
    (hn : ∀ p, Module.rankAtStalk (R := k) (K ⧸ (kernelHopfIdeal φ).toIdeal) p = n)
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k K).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion (p ≫ φ.loopGrassmannianMap.hom) :=
  have := hφ.mono_loopGrassmannianMap_of_isUnit_rankAtStalk hu hn
  φ.isClosedImmersion_comp_loopGrassmannianMap p

/-- **Closed comparison along prime-to-`p` central isogenies.** Let `G' ⟶ G` be a central isogeny of
affine group schemes over a field `k`, with `G` of finite type, whose kernel has rank nonzero in
`k`. If a proper scheme `X` over `k` has a monomorphism to `Gr_G'`, the composite
`X ⟶ Gr_G' ⟶ Gr_G` is a closed immersion. -/
theorem IsCentralIsogeny.isClosedImmersion_comp_loopGrassmannianMap_of_natCast_finrank_ne_zero
    {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {H K : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {φ : H ⟶ K}
    (hφ : IsCentralIsogeny φ)
    (hn : (Module.finrank k (K ⧸ (kernelHopfIdeal φ).toIdeal) : k) ≠ 0)
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k K).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion (p ≫ φ.loopGrassmannianMap.hom) :=
  hφ.isClosedImmersion_comp_loopGrassmannianMap_of_isUnit_rankAtStalk hn.isUnit
    (fun _ ↦ by rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]) p

end TauCeti.CommHopfAlgCat
