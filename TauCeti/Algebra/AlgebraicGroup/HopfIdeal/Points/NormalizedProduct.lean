/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Group.Subgroup.Pointwise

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

When `N` is normal in all of `G`, `TauCeti.CommHopfAlgCat.productOfNormal` is the scheme-theoretic
image of multiplication without the assumption on closed immersions. Here `N` need only be
normalized by `T`, as for the unipotent part of a Borel subgroup.

## Main declarations

* `TauCeti.HopfIdeal.mulPullback`: the pullback of functions along `N × T → G`.
* `TauCeti.HopfIdeal.mulPullback_surjective`: a criterion for `N × T → G` to be a closed immersion.
* `TauCeti.HopfIdeal.normalizedProduct`: the closed subgroup `N T`.
* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_normalizedProduct_iff`: its points are the products
  of a point of `N` and a point of `T`, without any sheafification.
* `TauCeti.HopfIdeal.quotientNormalizedProductEquiv`: its coordinate ring is `(H ⧸ I) ⊗ K`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, for semidirect products of affine group
  schemes.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}
  (I : HopfIdeal R H) (φ : H →ₐc[R] K)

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

/-- **A factor of a product is defined wherever the product and the other factor are.** Let the
point `p` of `G` be the product of a point `a` of `G` and the image of a point `b` of `T`. If the
values of `b` lie in the range of `p`, then so do the values of `a`. -/
theorem apply_mem_range_of_toConv_eq_mul {A : Type w} [CommRing A] [Algebra R A] {p a : H →ₐ[R] A}
    {b : K →ₐ[R] A} (h : toConv p = toConv a * φ.mapDomain (toConv b))
    (hb : ∀ y, b y ∈ p.range) (x : H) : a x ∈ p.range := by
  let r : K →ₐ[R] p.range := b.codRestrict p.range hb
  let q : WithConv (H →ₐ[R] p.range) := toConv p.rangeRestrict * (φ.mapDomain (toConv r))⁻¹
  have hq : AlgHom.mapValue p.range.val q = toConv a := by
    have hr : AlgHom.mapValue (H := H) p.range.val (φ.mapDomain (toConv r)) =
        φ.mapDomain (toConv b) := by
      rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, ofConv_toConv,
        ofConv_toConv, ofConv_toConv, ← AlgHom.comp_assoc, AlgHom.val_comp_codRestrict]
    have hp : AlgHom.mapValue (H := H) p.range.val (toConv p.rangeRestrict) = toConv p := by
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.val_comp_rangeRestrict]
    have h' := congrArg (AlgHom.mapValue (H := H) p.range.val)
      (inv_mul_cancel_right (toConv p.rangeRestrict) (φ.mapDomain (toConv r)))
    rw [map_mul, hr, hp] at h'
    exact mul_right_cancel (h'.trans h)
  have hx := congr(ofConv $hq x)
  rw [AlgHom.mapValue_apply] at hx
  exact hx ▸ (q.ofConv x).property

/-- **A criterion for `N × T → G` to be a closed immersion.** The pullback of functions is
surjective as soon as the functions on `T` lie in its image. -/
theorem mulPullback_surjective (h : ∀ y : K, 1 ⊗ₜ[R] y ∈ (I.mulPullback φ).range) :
    Function.Surjective (I.mulPullback φ) := by
  have hl := apply_mem_range_of_toConv_eq_mul φ (I.toConv_mulPullback φ) h
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa using mul_mem (hl x) (h y)
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ x y⟩

/-- **The product of a closed subgroup with a homomorphism normalizing it.** If the functions on `T`
lie in the image of the pullback along `N × T → G`, and `T` normalizes `N` on points, then the
products `u f(s)` form a closed subgroup scheme `N T` of `G`. -/
noncomputable def normalizedProduct (h : ∀ y : K, 1 ⊗ₜ[R] y ∈ (I.mulPullback φ).range)
    (hnorm : ∀ A : CommAlgCat.{v} R, (φ.mapDomain (A := A)).range ≤ Subgroup.normalizer
      (CommHopfAlgCat.quotientPointsSubgroup H I A : Set (WithConv (H →ₐ[R] A)))) :
    HopfIdeal R H :=
  kerOfPointsSubgroup (I.mulPullback φ) (I.mulPullback_surjective φ h)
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
  kerOfPointsSubgroup_toIdeal _ _ _ _

/-- The points of `N T` are the products of a point of `N` and a point of `T`, over value algebras
in every universe. -/
theorem mem_quotientPointsSubgroup_normalizedProduct_iff {A : CommAlgCat.{w} R}
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H (I.normalizedProduct φ h hnorm) A ↔
      ∃ u ∈ CommHopfAlgCat.quotientPointsSubgroup H I A,
        ∃ s : WithConv (K →ₐ[R] A), u * φ.mapDomain s = g :=
  (mem_quotientPointsSubgroup_kerOfPointsSubgroup_iff _ _ _ _ A g).trans
    (I.exists_comp_mulPullback_eq_iff φ g)

/-- The coordinate ring of `N T` is that of `N × T`. -/
noncomputable def quotientNormalizedProductEquiv :
    (H ⧸ (I.normalizedProduct φ h hnorm).toIdeal) ≃ₐ[R] (H ⧸ I.toIdeal) ⊗[R] K :=
  (Ideal.quotientEquivAlgOfEq R (I.normalizedProduct_toIdeal φ h hnorm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (I.mulPullback_surjective φ h))

/-- The identification of the coordinate ring of `N T` is pullback along multiplication. -/
@[simp]
theorem quotientNormalizedProductEquiv_mk (x : H) :
    I.quotientNormalizedProductEquiv φ h hnorm (Ideal.Quotient.mk _ x) = I.mulPullback φ x := by
  rw [quotientNormalizedProductEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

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

end TauCeti.HopfIdeal
