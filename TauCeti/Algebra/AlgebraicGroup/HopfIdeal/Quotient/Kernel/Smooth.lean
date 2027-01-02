/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tensor
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.Descent
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# Smooth affine group homomorphisms detected on their kernels

A faithfully flat homomorphism of affine group schemes is smooth exactly when its
scheme-theoretic kernel is smooth over the base. The base may be any commutative ring,
and neither ambient group is required to be smooth or of finite type. This reduces
smoothness of quotient homomorphisms to the geometry of their identity fibres. For a short exact
sequence `1 → N → G → Q → 1` it says that `G → Q` is smooth exactly when `N` is
(`TauCeti.CommHopfAlgCat.IsShortExact.smooth_iff_algebraSmooth`), also as a morphism of schemes
(`TauCeti.CommHopfAlgCat.IsShortExact.smooth_hopfSpec_map_iff`), and it follows that an extension of
smooth groups is smooth (`TauCeti.CommHopfAlgCat.IsShortExact.algebraSmooth`).

The forward implication identifies the kernel with the fibre over the identity using
`CommHopfAlgCat.quotientKernelHopfIdealAlgEquiv`. For the converse,
`CommHopfAlgCat.kernelPairTensorEquiv` identifies the source base change of the
homomorphism with the projection from the source times the kernel. Smoothness of this
projection descends along the faithfully flat coordinate map, using Mathlib's
`Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §14.
* J. S. Milne, *Algebraic Groups* (2017), §1.e.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace CommHopfAlgCat

open TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- The scheme-theoretic kernel of a smooth affine group homomorphism is smooth over
the base, without any smoothness assumption on the ambient groups. -/
theorem algebraSmooth_quotient_kernelHopfIdeal_of_smooth {f : H ⟶ K}
    (hf : f.hom.toAlgHom.toRingHom.Smooth) :
    Algebra.Smooth R (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  let := f.hom.toAlgHom.toAlgebra
  let := (Bialgebra.counitAlgHom R H).toAlgebra
  have : Algebra.Smooth H K := hf
  have : Algebra.Smooth R (K ⊗[H] R) :=
    Algebra.Smooth.of_equiv ((Algebra.TensorProduct.comm H R K).restrictScalars R)
  exact Algebra.Smooth.of_equiv
    ((quotientKernelHopfIdealAlgEquiv f).restrictScalars R).symm

/-- A faithfully flat affine group homomorphism is smooth exactly when its
scheme-theoretic kernel is smooth over the base. No finite-presentation hypothesis is
needed: smoothness of the kernel supplies it by faithfully flat descent. -/
theorem smooth_iff_algebraSmooth_quotient_kernelHopfIdeal (f : H ⟶ K)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    f.hom.toAlgHom.toRingHom.Smooth ↔
      Algebra.Smooth R (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  refine ⟨algebraSmooth_quotient_kernelHopfIdeal_of_smooth, fun h ↦ ?_⟩
  let := f.hom.toAlgHom.toAlgebra
  have : Module.FaithfullyFlat H K := hf
  have : Algebra.Smooth K (K ⊗[H] K) :=
    Algebra.Smooth.of_equiv (kernelPairTensorEquiv f).symm
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K

/-- Smoothness is closed under faithfully flat extensions of affine groups: if the target of a
faithfully flat homomorphism and its scheme-theoretic kernel are smooth over the base, then so
is its source. For the coordinate morphism `f : H ⟶ K`, the source group is `Spec K`. -/
theorem algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal (f : H ⟶ K)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) [Algebra.Smooth R H]
    (hker : Algebra.Smooth R (K ⧸ (kernelHopfIdeal f).toIdeal)) :
    Algebra.Smooth R K := by
  let := f.hom.toAlgHom.toAlgebra
  have : IsScalarTower R H K := .of_algebraMap_eq fun r ↦ (f.hom.toAlgHom.commutes r).symm
  have : Algebra.Smooth H K := (smooth_iff_algebraSmooth_quotient_kernelHopfIdeal f hf).mpr hker
  exact Algebra.Smooth.comp R H K

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u v

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- In a short exact sequence of affine groups `1 → N → G → Q → 1`, the quotient map `G → Q` is
smooth exactly when the subgroup `N` is smooth over the base. -/
theorem smooth_iff_algebraSmooth (h : IsShortExact p i) :
    p.hom.toAlgHom.toRingHom.Smooth ↔ Algebra.Smooth R N := by
  rw [_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal p h.faithfullyFlat]
  let e := (_root_.CommHopfAlgCat.ofIso h.kernelIso).toAlgEquiv
  exact ⟨fun _ ↦ .of_equiv e, fun _ ↦ .of_equiv e.symm⟩

/-- **An extension of smooth affine groups is smooth**: in a short exact sequence
`1 → N → G → Q → 1`, if `N` and `Q` are smooth over the base, then so is `G`. -/
theorem algebraSmooth (h : IsShortExact p i) [Algebra.Smooth R Q] [Algebra.Smooth R N] :
    Algebra.Smooth R G :=
  _root_.CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal p h.faithfullyFlat
    (.of_equiv (_root_.CommHopfAlgCat.ofIso h.kernelIso).toAlgEquiv.symm)

section Scheme

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{u} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- The quotient map `G ⟶ Q` of a short exact sequence is a smooth morphism of schemes exactly when
the subgroup `N` is smooth over the base. -/
theorem smooth_hopfSpec_map_iff (h : IsShortExact p i) :
    AlgebraicGeometry.Smooth
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map p.op).hom.hom.left ↔
      Algebra.Smooth R N := by
  rw [hopfSpec_map_hom_hom_left, ← h.smooth_iff_algebraSmooth]
  exact AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)

end Scheme

end TauCeti.CommHopfAlgCat.IsShortExact
