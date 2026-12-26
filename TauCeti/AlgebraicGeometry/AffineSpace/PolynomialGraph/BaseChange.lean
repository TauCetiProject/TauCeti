/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.PolynomialGraph.MarkedComponent
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Base change of the projections of a marked component

Let a chart `π : V ⟶ Spec k[X₀,…,Xₘ₋₁]` and its rational point over the origin be extended
to a field `K`. Form the graph pullback over each field separately, using the same base `B`.
The comparison of fibre products induced by coefficient extension pulls the marked component
over `k` back to the marked component constructed over `K`, even if the fibre products are
disconnected.

The restricted comparison `AlgebraicGeometry.Scheme.Hom.markedComponentMap` preserves the mark.
Both projections give Cartesian squares, by `isPullback_markedComponentMap_fst` for the chart
and `isPullback_markedComponentMap_snd` for the line. Applying `CommSq.preimage_preimage_eq`
to the first square gives `g_K⁻¹(U_K) = (g⁻¹(U))_K` for every open `U` of the chart. These
comparisons need only charts locally of finite type.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

universe u

/-- The square of Kronecker graphs induced by extension of coefficients is Cartesian for
every number of variables and every base. -/
theorem RingHom.isPullback_SpecMap_polynomialGraph {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (m B : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (polynomialGraph S m B)))
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) f)))
      (Spec.map (CommRingCat.ofHom (polynomialGraph R m B))) := by
  let _ := f.toAlgebra
  let _ : Algebra (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) S) :=
    MvPolynomial.algebraMvPolynomial
  -- Cancel the base change square of affine space from that of the affine line.
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R S (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) S))
  rw [MvPolynomial.algebraMap_def] at h
  refine .of_right ?_ ?_ h
  · rw [SpecMap_polynomialGraph_comp_SpecMap_algebraMap,
      SpecMap_polynomialGraph_comp_SpecMap_algebraMap]
    exact (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial R S).flip
  · simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g))
      (RingHom.ext fun p ↦ polynomialGraph_map f p)

namespace AlgebraicGeometry.Scheme.Hom

variable {k K : Type u} [Field k] [Field K] {f : k →+* K} {m B : ℕ}
  {V V' : Scheme.{u}} (π : V ⟶ Spec (.of (MvPolynomial (Fin m) k)))
  {π' : V' ⟶ Spec (.of (MvPolynomial (Fin m) K))} {v : V' ⟶ V}
  (H : IsPullback π' v (Spec.map (CommRingCat.ofHom (MvPolynomial.map f))) π)
  [LocallyOfFiniteType π] [LocallyOfFiniteType π'] (hB : B ≠ 0)
  {y : Spec (.of k) ⟶ V} {y' : Spec (.of K) ⟶ V'}
  (hy : y ≫ π = Spec.map (CommRingCat.ofHom constantCoeff))
  (hy' : y' ≫ π' = Spec.map (CommRingCat.ofHom constantCoeff))
  (hv : y' ≫ v = Spec.map (CommRingCat.ofHom f) ≫ y)

include hv in
private theorem markedComponentPoint_ι_pullbackMap :
    π'.markedComponentPoint hB y' hy' ≫ (π'.markedComponent hB y' hy').ι ≫
        pullback.map π' _ π _ v _ _ H.w (f.isPullback_SpecMap_polynomialGraph m B).w =
      Spec.map (CommRingCat.ofHom f) ≫ π.markedComponentPoint hB y hy ≫
        (π.markedComponent hB y hy).ι := by
  apply pullback.hom_ext
  · simp [pullback.map, hv]
  · simp only [Category.assoc, pullback.map, pullback.lift_snd, markedComponentPoint_ι_snd_assoc,
      markedComponentPoint_ι_snd]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g))
      (RingHom.ext fun p ↦ Polynomial.coeff_map (p := p) f 0)

include hv in
/-- Forming the component through the extended mark in the graph pullback over `K` gives
exactly the inverse image of the marked component over `k`. -/
theorem preimage_markedComponent :
    pullback.map π' _ π _ v _ _ H.w (f.isPullback_SpecMap_polynomialGraph m B).w ⁻¹ᵁ
      π.markedComponent hB y hy = π'.markedComponent hB y' hy' := by
  let _ := f.toAlgebra
  have P := (H.pullback_map_snd (f.isPullback_SpecMap_polynomialGraph m B).w).paste_vert
    (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial k K)
  let x := (π'.markedComponent hB y' hy').ι (π'.markedComponentPoint hB y' hy' default)
  have hx : x ∈ pullback.map π' _ π _ v _ _ H.w
      (f.isPullback_SpecMap_polynomialGraph m B).w ⁻¹ᵁ π.markedComponent hB y hy := by
    rw [mem_preimage]
    dsimp only [x]
    rw [← comp_apply, ← comp_apply, markedComponentPoint_ι_pullbackMap π H hB hy hy' hv,
      comp_apply, comp_apply]
    exact (π.markedComponent hB y hy).range_ι.le ⟨_, rfl⟩
  -- Transport the known component in the abstract base change to the graph over K.
  rw [← P.isoPullback_hom_fst, comp_preimage] at hx ⊢
  rw [mem_preimage, ← SetLike.mem_coe, coe_pullback_fst_preimage_markedComponent] at hx
  rw [← SetLike.coe_set_eq, coe_preimage, coe_markedComponent π',
    coe_pullback_fst_preimage_markedComponent, connectedComponent_eq hx]
  exact P.isoPullback.hom.homeomorph.isQuotientMap.isCoinducing.preimage_connectedComponent
    (fun _ ↦ P.isoPullback.hom.homeomorph.isConnected_preimage.mpr isConnected_singleton) x

/-- The comparison from the marked component over `K` to the one over `k`, obtained by
restricting the coefficient map between the two graph pullbacks. -/
def markedComponentMap (hv : y' ≫ v = Spec.map (CommRingCat.ofHom f) ≫ y) :
    (π'.markedComponent hB y' hy').toScheme ⟶ (π.markedComponent hB y hy).toScheme :=
  (pullback.map π' _ π _ v _ _ H.w (f.isPullback_SpecMap_polynomialGraph m B).w).resLE _ _
    (π.preimage_markedComponent H hB hy hy' hv).symm.le

/-- The inclusion of the marked component over `K` is the base change of the original
inclusion along the comparison of graph pullbacks. -/
theorem isPullback_markedComponentMap_ι :
    IsPullback (π.markedComponentMap H hB hy hy' hv) (π'.markedComponent hB y' hy').ι
      (π.markedComponent hB y hy).ι
      (pullback.map π' _ π _ v _ _ H.w (f.isPullback_SpecMap_polynomialGraph m B).w) :=
  isPullback_resLE_of_eq _ _ (π.preimage_markedComponent H hB hy hy' hv).symm

/-- The comparison commutes with the inclusions of the marked components. -/
@[reassoc (attr := simp)]
theorem markedComponentMap_ι :
    π.markedComponentMap H hB hy hy' hv ≫ (π.markedComponent hB y hy).ι =
      (π'.markedComponent hB y' hy').ι ≫
        pullback.map π' _ π _ v _ _ H.w (f.isPullback_SpecMap_polynomialGraph m B).w :=
  (π.isPullback_markedComponentMap_ι H hB hy hy' hv).w

/-- The comparison sends the extended mark to the original mark. -/
@[reassoc (attr := simp)]
theorem markedComponentPoint_markedComponentMap :
    π'.markedComponentPoint hB y' hy' ≫ π.markedComponentMap H hB hy hy' hv =
      Spec.map (CommRingCat.ofHom f) ≫ π.markedComponentPoint hB y hy := by
  rw [← cancel_mono (π.markedComponent hB y hy).ι, Category.assoc, markedComponentMap_ι,
    markedComponentPoint_ι_pullbackMap π H hB hy hy' hv, Category.assoc]

/-- The projection of the marked component to the chart over `K` is the base change of
the original projection along `v : V' ⟶ V`. -/
theorem isPullback_markedComponentMap_fst :
    IsPullback (π.markedComponentMap H hB hy hy' hv)
      ((π'.markedComponent hB y' hy').ι ≫ pullback.fst _ _)
      ((π.markedComponent hB y hy).ι ≫ pullback.fst _ _) v :=
  (π.isPullback_markedComponentMap_ι H hB hy hy' hv).paste_vert
    (IsPullback.pullback_map_fst H.w (f.isPullback_SpecMap_polynomialGraph m B))

/-- The projection of the marked component to the line over `K` is the base change of
the original projection along `Spec K[T] ⟶ Spec k[T]`. -/
theorem isPullback_markedComponentMap_snd :
    IsPullback (π.markedComponentMap H hB hy hy' hv)
      ((π'.markedComponent hB y' hy').ι ≫ pullback.snd _ _)
      ((π.markedComponent hB y hy).ι ≫ pullback.snd _ _)
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f))) :=
  (π.isPullback_markedComponentMap_ι H hB hy hy' hv).paste_vert
    (H.pullback_map_snd (f.isPullback_SpecMap_polynomialGraph m B).w)

end AlgebraicGeometry.Scheme.Hom
