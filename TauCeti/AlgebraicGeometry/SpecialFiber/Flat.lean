/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Fibers

import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Module.DiscreteValuationRing.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.Topology.Sober
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Flatness over a discrete valuation ring from the special fibre

Let `R` be a discrete valuation ring and `X` a locally Noetherian scheme over `R` whose special
fibre `X_k` is reduced. Then `X` is flat over `R` exactly when its generic fibre, the set of
points not lying over the closed point, is dense in `X`
(`AlgebraicGeometry.Scheme.Hom.flat_iff_dense_setOf_ne_closedPoint`). As `X` is locally
Noetherian, this density says that the generic point of every irreducible component of `X_k` is a
specialization of a point of the generic fibre. Incidence equations of a local model cut out a
scheme over `R` that need not be flat; this criterion reduces its flatness to reducedness of the
special fibre and a lifting of the generic points of its components.

Flatness over `R` is torsion-freeness, which on an affine open `Spec A` says that a uniformizer
`ϖ` is a nonzerodivisor of `A`. The special fibre of `Spec A` is `Spec (A / ϖ A)` and its generic
fibre is the basic open set `D(ϖ)`. So the criterion is the affine statement
`PrimeSpectrum.mem_nonZeroDivisors_iff_dense_basicOpen`: in a Noetherian ring `A` with `A / (a)`
reduced, `a` is a nonzerodivisor exactly when `D(a)` is dense. That the generic fibre of a flat
scheme is dense holds over every domain, because flat morphisms are generalizing
(`GeneralizingMap.dense_preimage_genericPoint`, for any generalizing map to an irreducible
quasi-sober space). Over a local domain that is not a field, the larger set of points not lying
over the closed point is therefore dense too, for every generalizing morphism
(`AlgebraicGeometry.Scheme.Hom.dense_setOf_ne_closedPoint_of_generalizingMap`); over a
discrete valuation ring the two sets coincide.

For `R = ℤ_p`, the scheme `Spec ℤ_p[x] / (p x)` has reduced special fibre `Spec 𝔽_p[x]` but its
generic fibre is not dense, and `Spec ℤ_p[x] / (x², p x)` has a dense generic fibre but a
nonreduced special fibre; neither is flat. Local Noetherianity is needed too: the ring
`ℤ_p[x₁, x₂, …] / (p x₁, x₁ - p x₂, x₂ - p x₃, …)` has special fibre `Spec 𝔽_p` and its
spectrum is homeomorphic to `Spec ℤ_p`, but `x₁ ≠ 0` is killed by `p`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.dense_setOf_ne_closedPoint_of_generalizingMap`: over a local
  domain that is not a field, the points not lying over the closed point form a dense set in every
  scheme whose structure morphism is generalizing, for instance flat.
* `AlgebraicGeometry.Scheme.Hom.flat_iff_dense_setOf_ne_closedPoint`: a locally Noetherian
  scheme over a discrete valuation ring with reduced special fibre is flat exactly when its
  generic fibre is dense.
* `AlgebraicGeometry.Scheme.Hom.flat_iff_generalizingMap`: under the same hypotheses, the scheme is
  flat exactly when its structure morphism is generalizing.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*,
  Math. Ann. 321 (2001), 689–727, where flatness of the standard local models of `GL_n` is
  deduced from reducedness of their special fibres and from lifting the generic points of the
  irreducible components of these special fibres to the generic fibre.
-/

public section

noncomputable section

open CategoryTheory Limits IsLocalRing
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti

universe u

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}

/-- Over a local domain `R` that is not a field, let `X` be a scheme whose structure morphism is
generalizing, for instance flat. Then the points of `X` that do not lie over the closed point form a
dense set, as they contain the generic fibre (`GeneralizingMap.dense_preimage_genericPoint`). -/
theorem dense_setOf_ne_closedPoint_of_generalizingMap [IsLocalRing R] (hR : maximalIdeal R ≠ ⊥)
    (toBase : X ⟶ Spec (.of R)) (h : GeneralizingMap toBase) :
    Dense {x : X | toBase x ≠ closedPoint R} := by
  refine h.dense_preimage_genericPoint.mono fun x hx hc ↦ hR ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff, genericPoint_eq_bot_of_affine, hc] at hx
  -- this is the definition of the closed point, for which Mathlib has no lemma
  have hm : (closedPoint R).asIdeal = maximalIdeal R := rfl
  rw [← hm, hx, PrimeSpectrum.asIdeal_bot]

variable [IsDiscreteValuationRing R]

/-- For an algebra over a discrete valuation ring with reduced special fibre, the quotient
by the image of any uniformizer is reduced. -/
theorem _root_.CommRingCat.Hom.isReduced_quotient_of_isReduced_specialFiber {A : CommRingCat.{u}}
    (φ : CommRingCat.of R ⟶ A) {ϖ : R} (hϖ : Irreducible ϖ)
    [IsReduced (specialFiber R (Spec.map φ)).left] :
    _root_.IsReduced (A ⧸ Ideal.span {φ ϖ}) := by
  algebraize [φ.hom]
  -- The special fibre of `Spec A` is `Spec (A ⊗[R] k)`, with `k = R ⧸ maximalIdeal R`. The
  -- abbreviation `specialFiber` unfolds to the pullback below, as `φ = ofHom (algebraMap R A)`.
  have : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))) :=
    ‹IsReduced (specialFiber R (Spec.map φ)).left›
  have : IsReduced (Spec (.of (A ⊗[R] ResidueField R))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso R A (ResidueField R)).inv
  have : _root_.IsReduced (A ⊗[R] (R ⧸ maximalIdeal R)) := (affine_isReduced_iff _).1 this
  have hspan : (maximalIdeal R).map (algebraMap R A) = Ideal.span {φ ϖ} := by
    rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, RingHom.algebraMap_toAlgebra]
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (maximalIdeal R)).toRingEquiv
  have : _root_.IsReduced (A ⧸ (maximalIdeal R).map (algebraMap R A)) :=
    isReduced_of_injective e e.injective
  exact hspan ▸ this

/-- The affine case of `AlgebraicGeometry.Scheme.Hom.flat_iff_dense_setOf_ne_closedPoint`. -/
private theorem flat_of_isAffine {A : CommRingCat.{u}} [IsNoetherianRing A]
    (g : Spec A ⟶ Spec (.of R)) [IsReduced (specialFiber R g).left]
    (h : Dense {x : Spec A | g x ≠ closedPoint R}) : Flat g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := φ.isReduced_quotient_of_isReduced_specialFiber hϖ
  have hD : Dense (PrimeSpectrum.basicOpen (φ ϖ) : Set (PrimeSpectrum A)) :=
    Dense.mono (s₁ := {x : Spec A | Spec.map φ x ≠ closedPoint R})
      (fun p hp ↦ (PrimeSpectrum.mem_basicOpen _ _).2
        fun hϖp ↦ hp (((Spec.map φ p).mem_asIdeal_iff_eq_closedPoint
          (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) hϖ.ne_zero).1 hϖp)) h
  have hreg := (PrimeSpectrum.mem_nonZeroDivisors_iff_dense_basicOpen.2 hD)
  let : Algebra R A := φ.hom.toAlgebra
  have : Module.IsTorsionFree R A :=
    (Module.isTorsionFree_iff_isSMulRegular_of_irreducible hϖ).2
      ((isSMulRegular_algebraMap_iff A (r := ϖ)).1
        (isRegular_iff_mem_nonZeroDivisors.2 hreg).left.isSMulRegular)
  rw [Flat.SpecMap_iff, ← RingHom.algebraMap_toAlgebra φ.hom, RingHom.flat_algebraMap_iff]
  infer_instance

/-- The hypotheses of `AlgebraicGeometry.Scheme.Hom.flat_iff_dense_setOf_ne_closedPoint` restrict
to an affine open `Spec A` of `X`, where they give flatness. -/
private theorem flat_comp_of_isOpenImmersion [IsLocallyNoetherian X] (toBase : X ⟶ Spec (.of R))
    [IsReduced (specialFiber R toBase).left] {A : CommRingCat.{u}} (j : Spec A ⟶ X)
    [IsOpenImmersion j] (h : Dense {x : X | toBase x ≠ closedPoint R}) : Flat (j ≫ toBase) := by
  have : IsNoetherianRing A :=
    isLocallyNoetherian_Spec.1 (isLocallyNoetherian_of_isOpenImmersion j)
  let s := Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))
  -- The special fibre of `Spec A` is an open subscheme of the special fibre of `X`, which the
  -- abbreviation `specialFiber` unfolds to the pullback of `toBase` along `s`.
  have : IsReduced (pullback toBase s) := ‹IsReduced (specialFiber R toBase).left›
  have : IsReduced (specialFiber R (j ≫ toBase)).left :=
    isReduced_of_isOpenImmersion
      (pullback.map (j ≫ toBase) s toBase s j (𝟙 _) (𝟙 _) (by simp) (by simp))
  exact flat_of_isAffine (j ≫ toBase) (h.preimage j.isOpenEmbedding.isOpenMap)

/-- **Flatness over a discrete valuation ring from a reduced special fibre.** A locally Noetherian
scheme `X` over a discrete valuation ring `R` whose special fibre is reduced is flat over `R`
exactly when its generic fibre, the set of points not lying over the closed point, is dense in
`X`. -/
theorem flat_iff_dense_setOf_ne_closedPoint [IsLocallyNoetherian X] (toBase : X ⟶ Spec (.of R))
    [IsReduced (specialFiber R toBase).left] :
    Flat toBase ↔ Dense {x : X | toBase x ≠ closedPoint R} := by
  refine ⟨fun _ ↦ toBase.dense_setOf_ne_closedPoint_of_generalizingMap
    (IsDiscreteValuationRing.not_a_field R) (Flat.generalizingMap toBase), fun h ↦ ?_⟩
  have : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover X.affineOpenCover.openCover fun i ↦ ?_
  have : IsOpenImmersion (X.affineOpenCover.f i) := X.affineOpenCover.map_prop i
  exact flat_comp_of_isOpenImmersion toBase (X.affineOpenCover.f i) h

/-- **Flatness over a discrete valuation ring from lifting of points.** A locally Noetherian scheme
over a discrete valuation ring whose special fibre is reduced is flat exactly when its structure
morphism is generalizing. -/
theorem flat_iff_generalizingMap [IsLocallyNoetherian X] (toBase : X ⟶ Spec (.of R))
    [IsReduced (specialFiber R toBase).left] : Flat toBase ↔ GeneralizingMap toBase :=
  ⟨fun _ ↦ Flat.generalizingMap toBase, fun h ↦ toBase.flat_iff_dense_setOf_ne_closedPoint.2
    (toBase.dense_setOf_ne_closedPoint_of_generalizingMap
      (IsDiscreteValuationRing.not_a_field R) h)⟩

end AlgebraicGeometry.Scheme.Hom
