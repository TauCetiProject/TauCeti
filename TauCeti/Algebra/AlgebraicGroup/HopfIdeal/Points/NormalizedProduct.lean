/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.RingTheory.Ideal.Quotient.KerEquiv

/-!
# The product of a closed subgroup with a homomorphism normalizing it

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, let `N ⊆ G` be the closed
subgroup cut out by a Hopf ideal `I`, and let `f : T → G` be a homomorphism from an affine group
scheme `T = Spec K`, with coordinate map `φ : H → K`. Multiplication `N × T → G`, `(u, s) ↦ u f(s)`,
is the spectrum of an algebra map

```text
I.mulPullback φ : H → (H ⧸ I) ⊗ K.
```

Suppose that multiplication is a closed immersion, that is, `I.mulPullback φ` is surjective. For
this it is enough that the functions on `T` lie in its image
(`TauCeti.HopfIdeal.mulPullback_surjective`): over the image `S`, the universal point `u f(s)` and
the point `f(s)` are both defined, hence so is `u`. If `T` moreover normalizes `N` on points, then
the image of multiplication is a closed subgroup scheme `N T` of `G`
(`TauCeti.HopfIdeal.normalizedProduct`), with coordinate ring `(H ⧸ I) ⊗ K`. As a group scheme it
is a semidirect product of `N` and `T`. The ring `R` is arbitrary and nothing is assumed flat.

Over a field, when `T` is also a closed subgroup of `G` and `N` is normal in `G`,
`TauCeti.CommHopfAlgCat.productOfNormal` is the scheme-theoretic image of multiplication without
the assumption on closed immersions. Here `N` need only be normalized by `T`, as for the unipotent
part of a Borel subgroup.

## Main declarations

* `TauCeti.HopfIdeal.mulPullback`: the pullback of functions along `N × T → G`.
* `TauCeti.HopfIdeal.mulPullback_surjective`: a criterion for `N × T → G` to be a closed immersion.
* `TauCeti.HopfIdeal.normalizedProduct`: the closed subgroup `N T`.
* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_normalizedProduct_iff`: its points are the products
  of a point of `N` and a point of `T`, without any sheafification.
* `TauCeti.HopfIdeal.le_normalizedProduct_iff`: `N T` is the smallest closed subgroup which contains
  `N` and through which `T → G` factors.
* `TauCeti.HopfIdeal.quotientNormalizedProductEquiv`: its coordinate ring is `(H ⧸ I) ⊗ K`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, for semidirect products of affine group
  schemes.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v v' w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}
  {K : _root_.CommHopfAlgCat.{v'} R} (I : HopfIdeal R H) (φ : H →ₐc[R] K)

/-- The pullback of functions along the multiplication `N × T → G`, `(u, s) ↦ u f(s)`, where `N` is
the closed subgroup cut out by `I` and `f : T → G` is the homomorphism with coordinate map `φ`. It
is the product of the universal points of `N` and `T`. -/
noncomputable def mulPullback : H →ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K :=
  ofConv (toConv ((Algebra.TensorProduct.includeLeft : _ →ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K).comp
      (Ideal.Quotient.mkₐ R I.toIdeal)) *
    φ.mapDomain (toConv (Algebra.TensorProduct.includeRight : K →ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K)))

/-- As a point of `G`, the pullback along `N × T → G` is the product of the universal points. -/
theorem toConv_mulPullback : toConv (I.mulPullback φ) =
    toConv (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ R I.toIdeal)) *
      φ.mapDomain (toConv (Algebra.TensorProduct.includeRight : K →ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K)) :=
  (rfl)

/-- A specialization of the pullback along `N × T → G` is the product of the two specialized
points. -/
theorem toConv_comp_mulPullback {A : Type w} [CommRing A] [Algebra R A]
    (f : (H ⧸ I.toIdeal) ⊗[R] K →ₐ[R] A) :
    toConv (f.comp (I.mulPullback φ)) =
      toConv ((f.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R I.toIdeal)) *
        φ.mapDomain (toConv (f.comp Algebra.TensorProduct.includeRight)) := by
  have h := map_mul (AlgHom.mapValue (H := H) f)
    (toConv (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ R I.toIdeal)))
    (φ.mapDomain (toConv
      (Algebra.TensorProduct.includeRight : K →ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K)))
  rw [← toConv_mulPullback] at h
  simpa only [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    AlgHom.comp_assoc] using h

/-- The specializations of the pullback along `N × T → G` are the products of a point of `N` and a
point of `T`. -/
theorem exists_comp_mulPullback_eq_iff {A : Type w} [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) :
    (∃ f : (H ⧸ I.toIdeal) ⊗[R] K →ₐ[R] A, f.comp (I.mulPullback φ) = g.ofConv) ↔
      ∃ u ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A),
        ∃ s : WithConv (K →ₐ[R] A), u * φ.mapDomain s = g := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, CommHopfAlgCat.toConv_comp_mkₐ_mem_quotientPointsSubgroup H I (CommAlgCat.of R A) _,
      _, (I.toConv_comp_mulPullback φ f).symm.trans (congrArg toConv hf)⟩
  · rintro ⟨_, ⟨u, rfl⟩, s, rfl⟩
    refine ⟨Algebra.TensorProduct.lift u.ofConv s.ofConv fun _ _ ↦ .all _ _,
      WithConv.toConv_injective ?_⟩
    rw [toConv_comp_mulPullback, Algebra.TensorProduct.lift_comp_includeLeft,
      Algebra.TensorProduct.lift_comp_includeRight', toConv_ofConv, toConv_ofConv]
    exact congrArg (· * φ.mapDomain s)
      (CommHopfAlgCat.quotientPointsHom_apply H I (CommAlgCat.of R A) u).symm

/-- **A criterion for `N × T → G` to be a closed immersion.** The pullback of functions is
surjective as soon as the functions on `T` lie in its image. -/
theorem mulPullback_surjective (h : ∀ y : K, 1 ⊗ₜ[R] y ∈ (I.mulPullback φ).range) :
    Function.Surjective (I.mulPullback φ) := by
  -- The points with values in the range form a subgroup. It contains `u f(s)` and `f(s)`, so `u`.
  have hmem (a : H →ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K) :
      toConv a ∈ (AlgHom.mapValue (H := H) (I.mulPullback φ).range.val).range ↔
        ∀ x, a x ∈ (I.mulPullback φ).range := by
    simpa only [MonoidHom.mem_mrange, MonoidHom.mem_range, Subalgebra.range_val] using
      AlgHom.mem_mrange_mapValue_iff (φ := (I.mulPullback φ).range.val) (f := toConv a)
        Subtype.val_injective
  have hs := (hmem (Algebra.TensorProduct.includeRight.comp (φ : H →ₐ[R] K))).mpr fun x ↦ h (φ x)
  have hp := (hmem _).mpr (I.mulPullback φ).mem_range_self
  rw [toConv_mulPullback, BialgHom.mapDomain_apply, ofConv_toConv] at hp
  have hl := (hmem _).mp ((Subgroup.mul_mem_cancel_right _ hs).mp hp)
  rw [← AlgHom.range_eq_top, ← top_le_iff, ← Algebra.TensorProduct.adjoin_tmul_eq_top,
    Algebra.adjoin_le_iff]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa using mul_mem (hl x) (h y)

/-- **The product of a closed subgroup with a homomorphism normalizing it.** If the functions on `T`
lie in the image of the pullback along `N × T → G`, and `T` normalizes `N` on points, then the
products `u f(s)` form a closed subgroup scheme `N T` of `G`. -/
noncomputable def normalizedProduct (h : ∀ y : K, 1 ⊗ₜ[R] y ∈ (I.mulPullback φ).range)
    (hnorm : ∀ A : CommAlgCat.{v} R, (φ.mapDomain (A := A)).range ≤ Subgroup.normalizer
      (CommHopfAlgCat.quotientPointsSubgroup H I A : Set (WithConv (H →ₐ[R] A)))) :
    HopfIdeal R H :=
  (I.mulPullback φ).kerOfPointsSubgroup (I.mulPullback_surjective φ h)
    (fun A ↦ CommHopfAlgCat.quotientPointsSubgroup H I A ⊔ (φ.mapDomain (A := A)).range)
    fun A g ↦ by
      rw [Subgroup.mem_sup_of_right_le_normalizer_left (hnorm A), exists_comp_mulPullback_eq_iff]
      simp only [MonoidHom.mem_range, exists_exists_eq_and]
      -- The two sides differ only by the bundling `CommAlgCat.of R A` of `A`.
      exact Iff.rfl

variable (h : ∀ y : K, 1 ⊗ₜ[R] y ∈ (I.mulPullback φ).range)
  (hnorm : ∀ A : CommAlgCat.{v} R, (φ.mapDomain (A := A)).range ≤ Subgroup.normalizer
    (CommHopfAlgCat.quotientPointsSubgroup H I A : Set (WithConv (H →ₐ[R] A))))

/-- The Hopf ideal of `N T` consists of the functions on `G` whose pullback to `N × T` vanishes. -/
@[simp]
theorem normalizedProduct_toIdeal : (I.normalizedProduct φ h hnorm).toIdeal =
    RingHom.ker (I.mulPullback φ : H →+* (H ⧸ I.toIdeal) ⊗[R] K) :=
  AlgHom.kerOfPointsSubgroup_toIdeal _ _ _ _

/-- The points of `N T` are the products of a point of `N` and a point of `T`, over value algebras
in every universe. -/
theorem mem_quotientPointsSubgroup_normalizedProduct_iff {A : CommAlgCat.{w} R}
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H (I.normalizedProduct φ h hnorm) A ↔
      ∃ u ∈ CommHopfAlgCat.quotientPointsSubgroup H I A,
        ∃ s : WithConv (K →ₐ[R] A), u * φ.mapDomain s = g :=
  (AlgHom.mem_quotientPointsSubgroup_kerOfPointsSubgroup_iff _ _ _ _ A g).trans
    (I.exists_comp_mulPullback_eq_iff φ g)

/-- The coordinate ring of `N T` is that of `N × T`. -/
noncomputable def quotientNormalizedProductEquiv :
    (H ⧸ (I.normalizedProduct φ h hnorm).toIdeal) ≃ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq (I.mulPullback_surjective φ h)
    (I.normalizedProduct_toIdeal φ h hnorm).symm

/-- The identification of the coordinate ring of `N T` is pullback along multiplication. -/
@[simp]
theorem quotientNormalizedProductEquiv_mk (x : H) :
    I.quotientNormalizedProductEquiv φ h hnorm (Ideal.Quotient.mk _ x) = I.mulPullback φ x :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq_mk _ _ x

/-- The closed subgroup `N` is contained in `N T`. -/
theorem normalizedProduct_le : I.normalizedProduct φ h hnorm ≤ I :=
  (le_iff_forall_quotientPointsSubgroup_le _ _).mpr fun _ g hg ↦
    (I.mem_quotientPointsSubgroup_normalizedProduct_iff φ h hnorm).mpr
      ⟨g, hg, 1, by rw [map_one, mul_one]⟩

/-- The homomorphism `T → G` factors through `N T`: its coordinate map kills the Hopf ideal of
`N T`. -/
theorem normalizedProduct_toIdeal_le_ker :
    (I.normalizedProduct φ h hnorm).toIdeal ≤ RingHom.ker (φ : H →+* K) := by
  have hφ := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ (.of R K) _).mp <|
    (I.mem_quotientPointsSubgroup_normalizedProduct_iff φ h hnorm (A := .of R K)).mpr
      ⟨1, one_mem _, toConv (AlgHom.id R K), one_mul _⟩
  rwa [BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv, AlgHom.id_comp] at hφ

/-- **The universal property of `N T`.** A closed subgroup of `G` contains `N T` if and only if it
contains `N` and the homomorphism `T → G` factors through it. -/
theorem le_normalizedProduct_iff {J : HopfIdeal R H} : J ≤ I.normalizedProduct φ h hnorm ↔
    J ≤ I ∧ J.toIdeal ≤ RingHom.ker (φ : H →+* K) := by
  refine ⟨fun hJ ↦ ⟨hJ.trans (I.normalizedProduct_le φ h hnorm),
    (toIdeal_le_toIdeal.mpr hJ).trans (I.normalizedProduct_toIdeal_le_ker φ h hnorm)⟩,
    fun ⟨hI, hφ⟩ ↦ ?_⟩
  refine (le_iff_forall_quotientPointsSubgroup_le _ _).mpr fun A g hg ↦ ?_
  obtain ⟨u, hu, s, rfl⟩ := (I.mem_quotientPointsSubgroup_normalizedProduct_iff φ h hnorm).mp hg
  refine mul_mem (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hI A hu)
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦ ?_)
  have hx' : φ x = 0 := by simpa using hφ (mem_toIdeal.mpr hx)
  rw [BialgHom.mapDomain_apply_apply, hx', map_zero]

end TauCeti.HopfIdeal
