/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Topology.ConnectedComponents
import TauCeti.AlgebraicGeometry.AugmentationPoint.ConnectedComponent
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Translations of the identity component

Right translation by a `k`-point induces a homeomorphism of the prime spectrum. This file
proves that a point in the connected component of the counit translates that component onto itself
and preserves its defining idempotent and ideal.

Left translation by a point in the image of a connected affine monoid does not change the values of
an idempotent function at `k`-points.

## Main declarations

* `rightTranslationHomeomorph_image_connectedComponent_augmentationPoint_eq_self`: a point in the
  identity component translates that component to itself.
* `rightTranslationHomeomorph_kernelPoint`: right translation sends the kernel point of `g` to
  the kernel point of the convolution product.
* `map_connectedComponentIdempotent_augmentationPoint_eq_one_of_mem`: a point in the identity
  component evaluates its component idempotent to one.
* `map_rightTranslationAlgAut_connectedComponentIdeal_eq_self`: translation by an
  identity-component point fixes its defining ideal.
* `BialgHom.ofConv_mapDomain_mul_apply_of_isIdempotentElem`: the values of an idempotent function
  at `k`-points are invariant under left translation by the image of a connected affine monoid.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 2.37.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 6.7.
-/

public section

open AlgebraicGeometry WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v

variable {k : Type u} [CommRing k] [IsDomain k]
variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- Right translation sends the kernel point of `g` to the kernel point of the convolution
product `g * h`. -/
theorem rightTranslationHomeomorph_kernelPoint
    (g h : WithConv (H →ₐ[k] k)) :
    rightTranslationHomeomorph h (AlgHom.kernelPoint g.ofConv) =
      AlgHom.kernelPoint (g * h).ofConv := by
  rw [rightTranslationHomeomorph_apply]
  -- `Spec (CommRingCat.of H)` has `PrimeSpectrum H` as its reducible carrier; expose that carrier
  -- and the algebra-hom composition before applying the kernel-point API.
  change PrimeSpectrum.comap
      ((rightTranslationAlgAut h).toAlgHom : H →+* H)
        (AlgHom.kernelPoint g.ofConv) = _
  rw [AlgHom.comap_kernelPoint, rightTranslationAlgAut_toAlgHom]
  congr 1
  exact congrArg WithConv.ofConv (toConv_comp_rightTranslationAlgHom g h)

omit [IsDomain k] in
/-- Right translation transports the connected component of a point to the connected component
of its translate. -/
theorem rightTranslationHomeomorph_image_connectedComponent
    (g : WithConv (H →ₐ[k] k)) (x : Spec (CommRingCat.of H)) :
    rightTranslationHomeomorph g '' connectedComponent x =
      connectedComponent (rightTranslationHomeomorph g x) :=
  (rightTranslationHomeomorph g).image_connectedComponent x

/-- A point in the identity component right-translates that component onto itself. -/
theorem rightTranslationHomeomorph_image_connectedComponent_augmentationPoint_eq_self
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) :
    rightTranslationHomeomorph g ''
        connectedComponent (Bialgebra.augmentationPoint k H) =
      connectedComponent (Bialgebra.augmentationPoint k H) := by
  rw [rightTranslationHomeomorph_image_connectedComponent,
    rightTranslationHomeomorph_apply, AlgEquiv.toRingEquiv_toRingHom,
    comap_rightTranslationAlgAut_augmentationPoint]
  exact (connectedComponent_eq hg).symm

variable [LocallyConnectedSpace (PrimeSpectrum H)]

omit [_root_.HopfAlgebra k H] in
/-- Points in the identity component have the same connected-component idempotent as the
augmentation point. -/
@[simp]
theorem connectedComponentIdempotent_kernelPoint_eq_augmentationPoint
    [_root_.Bialgebra k H]
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) :
    PrimeSpectrum.connectedComponentIdempotent (AlgHom.kernelPoint g.ofConv) =
      PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H) := by
  let p : PrimeSpectrum H := AlgHom.kernelPoint g.ofConv
  let e : PrimeSpectrum H := Bialgebra.augmentationPoint k H
  -- `Spec (CommRingCat.of H)` has `PrimeSpectrum H` as its reducible carrier.
  change PrimeSpectrum.connectedComponentIdempotent p =
    PrimeSpectrum.connectedComponentIdempotent e
  change p ∈ connectedComponent e at hg
  apply (PrimeSpectrum.eq_connectedComponentIdempotent_iff
    (PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent p) e).mpr
  rw [PrimeSpectrum.basicOpen_connectedComponentIdempotent]
  exact (connectedComponent_eq hg).symm

/-- A `k`-point in the identity component evaluates the idempotent selecting that component
to one. -/
theorem map_connectedComponentIdempotent_augmentationPoint_eq_one_of_mem
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) :
    g.ofConv
        (PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)) = 1 := by
  rw [← connectedComponentIdempotent_kernelPoint_eq_augmentationPoint g hg]
  exact AlgHom.map_connectedComponentIdempotent_kernelPoint_eq_one g.ofConv

private theorem connectedComponentIdeal_kernelPoint_eq_augmentationPoint
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) :
    PrimeSpectrum.connectedComponentIdeal (AlgHom.kernelPoint g.ofConv) =
      PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) := by
  let p : PrimeSpectrum H := AlgHom.kernelPoint g.ofConv
  let e : PrimeSpectrum H := Bialgebra.augmentationPoint k H
  have h := connectedComponentIdempotent_kernelPoint_eq_augmentationPoint g hg
  -- Reduce the two `Spec` point abbreviations once, then use the named idempotent equality.
  change PrimeSpectrum.connectedComponentIdempotent p =
    PrimeSpectrum.connectedComponentIdempotent e at h
  change PrimeSpectrum.connectedComponentIdeal p = PrimeSpectrum.connectedComponentIdeal e
  apply Ideal.ext
  intro x
  rw [PrimeSpectrum.mem_connectedComponentIdeal_iff,
    PrimeSpectrum.mem_connectedComponentIdeal_iff, h]

/-- The inverse coordinate-algebra automorphism of translation by an identity-component point
fixes the idempotent selecting the identity component. -/
@[simp]
theorem rightTranslationAlgAut_symm_connectedComponentIdempotent_eq_self
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) :
    (rightTranslationAlgAut g).symm
        (PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)) =
      PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H) := by
  have he : PrimeSpectrum.comap
      ((rightTranslationAlgAut g).toRingEquiv : H →+* H)
        (Bialgebra.augmentationPoint k H) =
      AlgHom.kernelPoint g.ofConv :=
    comap_rightTranslationAlgAut_augmentationPoint g
  calc
    (rightTranslationAlgAut g).symm
        (PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)) =
      PrimeSpectrum.connectedComponentIdempotent
        (PrimeSpectrum.comap
          (((rightTranslationAlgAut g).symm.toRingEquiv).symm : H →+* H)
            (Bialgebra.augmentationPoint k H)) :=
      PrimeSpectrum.map_connectedComponentIdempotent
        (rightTranslationAlgAut g).symm.toRingEquiv (Bialgebra.augmentationPoint k H)
    _ = PrimeSpectrum.connectedComponentIdempotent
        (PrimeSpectrum.comap
          ((rightTranslationAlgAut g).toRingEquiv : H →+* H)
            (Bialgebra.augmentationPoint k H)) := by
      rw [AlgEquiv.symm_toRingEquiv, RingEquiv.symm_symm]
    _ = PrimeSpectrum.connectedComponentIdempotent (AlgHom.kernelPoint g.ofConv) :=
      congrArg PrimeSpectrum.connectedComponentIdempotent he
    _ = PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H) :=
      connectedComponentIdempotent_kernelPoint_eq_augmentationPoint g hg

/-- Translation by an identity-component point fixes the idempotent selecting the identity
component. -/
@[simp]
theorem rightTranslationAlgHom_connectedComponentIdempotent_eq_self
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) :
    rightTranslationAlgHom g
        (PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)) =
      PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H) := by
  have h := congrArg (rightTranslationAlgAut g)
    (rightTranslationAlgAut_symm_connectedComponentIdempotent_eq_self g hg)
  simpa using h.symm

/-- Translation by a point in the identity component fixes the ideal cutting out that
component. -/
@[simp]
theorem map_rightTranslationAlgAut_connectedComponentIdeal_eq_self
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) :
    Ideal.map (rightTranslationAlgAut g)
        (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)) =
      PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) := by
  let φ : H ≃+* H := (rightTranslationAlgAut g).toRingEquiv
  let p : PrimeSpectrum H := AlgHom.kernelPoint g.ofConv
  let e : PrimeSpectrum H := Bialgebra.augmentationPoint k H
  let I : Ideal H := PrimeSpectrum.connectedComponentIdeal e
  -- Reduce the algebra-equivalence and `Spec` wrappers once; the proof below stays in the generic
  -- ring-equivalence and prime-spectrum API.
  change Ideal.map (φ : H →+* H) I = I
  have he : PrimeSpectrum.comap (φ : H →+* H) e = p := by
    change PrimeSpectrum.comap
        ((rightTranslationAlgAut g).toRingEquiv : H →+* H)
          (Bialgebra.augmentationPoint k H) =
      AlgHom.kernelPoint g.ofConv
    exact comap_rightTranslationAlgAut_augmentationPoint g
  have hp : PrimeSpectrum.connectedComponentIdeal p = I := by
    change PrimeSpectrum.connectedComponentIdeal (AlgHom.kernelPoint g.ofConv) =
      PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)
    exact connectedComponentIdeal_kernelPoint_eq_augmentationPoint g hg
  have hsymm : Ideal.map (φ.symm : H →+* H) I = I := by
    calc
      Ideal.map (φ.symm : H →+* H) I =
          PrimeSpectrum.connectedComponentIdeal
            (PrimeSpectrum.comap (φ.symm.symm : H →+* H) e) :=
        PrimeSpectrum.map_connectedComponentIdeal φ.symm e
      _ = PrimeSpectrum.connectedComponentIdeal (PrimeSpectrum.comap (φ : H →+* H) e) := by
        rw [RingEquiv.symm_symm]
      _ = PrimeSpectrum.connectedComponentIdeal p :=
        congrArg PrimeSpectrum.connectedComponentIdeal he
      _ = I := hp
  calc
    Ideal.map (φ : H →+* H) I = Ideal.map (φ : H →+* H) (Ideal.map (φ.symm : H →+* H) I) := by
      rw [hsymm]
    _ = Ideal.map ((φ : H →+* H).comp (φ.symm : H →+* H)) I :=
      Ideal.map_map (φ.symm : H →+* H) (φ : H →+* H)
    _ = I := by simp

/-- Membership in the identity-component ideal is invariant under translation by a point of the
identity component. -/
@[simp]
theorem rightTranslationAlgHom_mem_connectedComponentIdeal_iff
    (g : WithConv (H →ₐ[k] k))
    (hg : AlgHom.kernelPoint g.ofConv ∈
      connectedComponent (Bialgebra.augmentationPoint k H)) {x : H} :
    rightTranslationAlgHom g x ∈
        PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) ↔
      x ∈ PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) := by
  rw [← coe_rightTranslationAlgAut]
  have hmap := map_rightTranslationAlgAut_connectedComponentIdeal_eq_self g hg
  calc
    rightTranslationAlgAut g x ∈
          PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) ↔
        rightTranslationAlgAut g x ∈
          Ideal.map (rightTranslationAlgAut g)
            (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)) := by
      rw [hmap]
    _ ↔ x ∈ PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) :=
      Ideal.apply_mem_of_equiv_iff
        (I := PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H))
        (f := (rightTranslationAlgAut g).toRingEquiv) (x := x)

end TauCeti.HopfAlgebra

/-- Let `K → G` be a homomorphism of affine monoids over a commutative semiring `k`, given by `φ`,
and let the coordinate algebra of `K` be a ring with preconnected spectrum. The values of an
idempotent function on `G` at `k`-points do not change under left translation by the image of a
`k`-point of `K`: the pullback to `K` of every translate is an idempotent, so `0` or `1`. -/
theorem BialgHom.ofConv_mapDomain_mul_apply_of_isIdempotentElem {k H L : Type*} [CommSemiring k]
    [Semiring H] [Bialgebra k H] [CommRing L] [Bialgebra k L]
    [PreconnectedSpace (PrimeSpectrum L)] (φ : H →ₐc[k] L) {e : H} (he : IsIdempotentElem e)
    (f : WithConv (L →ₐ[k] k)) (g : WithConv (H →ₐ[k] k)) :
    (φ.mapDomain f * g).ofConv e = g.ofConv e := by
  -- The pullback to `K` of the translate `x ↦ e (x * g)` is `ψ e`.
  let ψ : WithConv (H →ₐ[k] L) :=
    φ.mapDomain (toConv (.id k L)) * AlgHom.mapValue (Algebra.ofId k L) g
  have hψ (f : WithConv (L →ₐ[k] k)) : AlgHom.mapValue f.ofConv ψ = φ.mapDomain f * g := by
    rw [map_mul, ← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_mapValue,
      Subsingleton.elim (f.ofConv.comp (Algebra.ofId k L)) (.id k k), AlgHom.mapValue_id,
      AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv, MonoidHom.id_apply]
  have h : f.ofConv (ψ.ofConv e) = (1 : WithConv (L →ₐ[k] k)).ofConv (ψ.ofConv e) := by
    rcases (he.map ψ.ofConv).eq_zero_or_eq_one_of_preconnectedSpace with h | h <;>
      simp only [h, map_zero, map_one]
  rw [← hψ, ← one_mul g, ← map_one φ.mapDomain, ← hψ]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] using h
