/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Convolution groups of algebra homomorphisms out of a Hopf algebra

For an arbitrary Hopf algebra `H` over `R` and a commutative `R`-algebra `A`, the convolution
monoid of `R`-algebra homomorphisms `H →ₐ[R] A` is a **group**, with inverse `f ↦ f ∘ S`,
where `S` is the antipode of `H`. The source `H` need only be a Hopf algebra; it is *not*
required to be commutative.

Mathlib already constructs the convolution `Monoid` on `WithConv (H →ₐ[R] A)` for `H` a
bialgebra (`Mathlib/RingTheory/Bialgebra/Convolution.lean`): multiplication is the
convolution product `(f * g)(h) = ∑ f(h₍₁₎) * g(h₍₂₎)` and the unit is
`algebraMap ∘ ε`.
What is added here is the **inverse** and hence the **group** structure, available when `H`
carries an antipode `S`: the inverse of `f` is `f ∘ S`.
Mathlib's `AlgHom.convInv` and `AlgHom.convGroup` additionally assume that the source is
commutative and the value algebra is a bialgebra; the constructions here remove those requirements.

The construction is functorial in the value algebra: post-composition with an `R`-algebra
homomorphism `φ : A →ₐ[R] B` gives a monoid homomorphism `mapValue φ` between the convolution
monoids, preserving identities and composition. This part needs only the bialgebra structure
on `H` (the convolution monoid), so it lives in its own `Bialgebra` section.

## Application: affine group schemes

When `R` and `H` are commutative rings, `Spec H` is an affine group scheme over `Spec R`, and
the above is the group structure on its functor of points `A ↦ (H →ₐ[R] A)` for commutative rings
`A` over `R`, with functoriality in `A` realizing the `R-Alg ⥤ Grp` structure, where the counit is
the identity and `f ∘ S` is the inverse.

## Main results

* `WithConv.algHom_inv_apply`: pointwise, the convolution inverse of `f` sends `h` to `f (S h)`.
* `AlgHom.convGroupOfSemiring`, `AlgHom.convCommGroupOfSemiring`: for `H` a Hopf algebra over `R`
  and `A` a commutative `R`-algebra, `WithConv (H →ₐ[R] A)` is a group, commutative when `H`
  is cocommutative.
* `WithConv.algHom_toConv_mul_toConv_inv`, `WithConv.algHom_toConv_inv_mul_toConv`: a point and
  its inverse are convolution inverses as linear maps.
* `AlgHom.mapValue`: post-composition with `φ : A →ₐ[R] B` as a monoid homomorphism of
  convolution monoids, with `AlgHom.ofConv_comp_mapValue` describing it on underlying
  homomorphisms, `AlgHom.mapValue_id`, `AlgHom.mapValue_comp`, `AlgHom.mapValue_mapValue` and
  `AlgHom.mapValue_comp_mapValue_eq` recording its functoriality in the value algebra,
  `AlgHom.mapValue_eq_mapValue_iff` recording when two points have the same image,
  `AlgHom.mapValue_injective` recording that it loses no information when `φ` does not,
  `AlgHom.mapValue_quotientMk_eq_iff` recording that two points have the same reduction
  modulo an ideal exactly when they agree modulo it,
  `AlgHom.range_mapValue` describing its image and `AlgHom.mapValue_surjective` recording that
  points lift when algebra homomorphisms do.
* `AlgHom.mem_mrange_mapValue_iff_mapValue_eq_mapValue`: points preserve equalizers; when an
  injective `φ` maps onto the equalizer of `ψ₁` and `ψ₂`, the points coming from the source of `φ`
  are those on which `mapValue ψ₁` and `mapValue ψ₂` agree.
* `AlgHom.mem_mrange_mapValue_iff_mapValue_eq`: when the image of an injective `φ` is the fixed
  ring of an endomorphism `τ`, the points coming from the source of `φ` are those fixed by
  `mapValue τ`. For a Hopf algebra, `AlgHom.pointsEquivFixedSubgroup` is the resulting isomorphism
  of the points valued in the source of `φ` with the subgroup fixed by `mapValue τ`.
* `AlgHom.mem_mrange_mapValue_toAlgHom_iff`: when `K` is the ring of invariants of `L`, for instance
  when `L / K` is a Galois extension of fields, the points coming from `K` are those fixed by the
  automorphisms of `L` over `K`.
* `AlgHom.periodicPts_mapValue_subset_range`: when the image of an injective `φ` contains the
  periodic points of an endomorphism `τ`, the periodic points of `mapValue τ` come from the source
  of `φ`.
* `AlgHom.mapValue_toAlgHom_mapValue_eq` and `AlgHom.range_mapValue_le_comap_mapValue_toAlgHom`: for
  a group acting compatibly on `A` and on an `A`-algebra `B`, the map from `A`-valued to `B`-valued
  points is equivariant, so the action on `B`-valued points preserves its range.
* `AlgHom.iterate_mapValue`: the iterates of the action of an endomorphism of the value algebra on
  points are the actions of its powers; `AlgEquiv.iterate_mapValue` is the form for automorphisms.
* `AlgEquiv.mapValueMulEquiv`: an isomorphism of value algebras induces an isomorphism of
  convolution monoids.
* `AlgEquiv.mapValueMulAut`: the action of the automorphism group of the value algebra on points.
* `AlgHom.piValueMulEquiv`: points valued in a product of commutative algebras are families of
  points valued in the factors.
* `AlgHom.ofConv_convPow_id_apply`: the convolution powers of the identity of a commutative
  bialgebra are the coordinate maps of the power maps on points.
* `AlgHom.mapValue_mapValue_ofId`: extending a base-valued point to `A` and then mapping it along
  `φ : A →ₐ[R] B` extends it to `B`.

* `Algebra.TensorProduct.lift_comp_lTensor_counit`, `Algebra.TensorProduct.lift_comp_lTensor_comul`:
  for `p : A →ₐ[R] S`, evaluation at `p` and at `Algebra.ofId R S` after `A ⊗ ε` is evaluation at
  `p` and at the convolution unit `1`. Evaluation at `p`, `g` and `h` after `A ⊗ Δ` is evaluation at
  `p` and at the convolution product `g * h`. Here `ε` is the counit and `Δ` the comultiplication.

## References

The convolution monoid on algebra homomorphisms builds on Mathlib's convolution monoid of
Yaël Dillies and Michał Mrugała, and the Hopf convolution algebra developed by
Yaël Dillies, Michał Mrugała, and Yunzhou Xie.
-/

public section

open _root_.Coalgebra HopfAlgebra TensorProduct WithConv

namespace AlgHom

variable {R H A : Type*} [CommSemiring R]

section Hopf

variable [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A]

/-- Precomposition of an algebra homomorphism `f : H →ₐ[R] A` with the antipode `S` of
`H`, as an `R`-algebra homomorphism `H →ₐ[R] A`. Its underlying linear map is
`f.toLinearMap ∘ₗ HopfAlgebra.antipode R`. This is well-defined even when `H` is
noncommutative: `S` is an antihomomorphism (`HopfAlgebra.antipode_mul_antidistrib`), and `A` is
commutative, so `f ∘ S` is a homomorphism. The construction composes
`HopfAlgebra.antipodeAlgHomOp` with `AlgHom.fromOpposite`. -/
noncomputable def antipodeComp (f : H →ₐ[R] A) : H →ₐ[R] A :=
  (f.fromOpposite fun x y => Commute.all (f x) (f y)).comp (HopfAlgebra.antipodeAlgHomOp R H)

/-- Evaluation of `antipodeComp f` at an element `h : H` is `f (S h)`. -/
@[simp]
lemma antipodeComp_apply (f : H →ₐ[R] A) (h : H) :
    antipodeComp f h = f (antipode R h) := (rfl)

/-- The underlying linear map of `antipodeComp f` is `f.toLinearMap ∘ₗ antipode R`. -/
@[simp]
lemma toLinearMap_antipodeComp (f : H →ₐ[R] A) :
    (antipodeComp f).toLinearMap = f.toLinearMap ∘ₗ antipode R :=
  LinearMap.ext (antipodeComp_apply f)

/-- The convolution inverse of an `R`-algebra homomorphism `f : H →ₐ[R] A` out of a Hopf
algebra is `f ∘ S`, where `S` is the antipode. The source need only be a semiring, so it can be
noncommutative, and the commutative value algebra `A` need not be a bialgebra. -/
noncomputable instance convInvOfSemiring : Inv (WithConv (H →ₐ[R] A)) where
  inv f := toConv (antipodeComp f.ofConv)

/-- The convolution inverse of `f` is `f ∘ S`, where `S` is the antipode:
`f⁻¹ = toConv (antipodeComp f.ofConv)`. -/
lemma _root_.WithConv.algHom_inv_def (f : WithConv (H →ₐ[R] A)) :
    f⁻¹ = toConv (antipodeComp f.ofConv) := rfl

/-- Pointwise, the convolution inverse of `f` sends `h` to `f (S h)`, where `S` is the
antipode. -/
@[simp]
lemma _root_.WithConv.algHom_inv_apply (f : WithConv (H →ₐ[R] A)) (h : H) :
    f⁻¹ h = f.ofConv (antipode R h) := by
  -- `algHom_inv_def` exposes `toConv (antipodeComp f.ofConv)`; under the coercion from `WithConv`,
  -- `(toConv g) h` evaluates as `g h`.
  rw [WithConv.algHom_inv_def, AlgHom.antipodeComp_apply]

/-- For a Hopf algebra `H` over `R` and a commutative `R`-algebra `A`, the convolution
monoid of `R`-algebra homomorphisms `H →ₐ[R] A` is a group, with inverse `f ↦ f ∘ S`. When
`R`, `H` and `A` are commutative rings, `Spec H` is an affine group scheme over `Spec R` and this
is the group structure on its functor of points evaluated at `A`. -/
noncomputable instance convGroupOfSemiring : Group (WithConv (H →ₐ[R] A)) where
  inv_mul_cancel f := by
    -- Pass to linear maps to use the Sweedler formula for convolution.
    refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective (WithConv.toConv_injective ?_))
    rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne, algHom_inv_def, toConv_ofConv,
      AlgHom.toLinearMap_antipodeComp]
    ext h
    rw [(ℛ R h).convMul_apply]
    simp only [LinearMap.comp_apply, AlgHom.coe_toLinearMap, LinearMap.convOne_apply,
      ← map_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes]

/-- A point convolved with its inverse, as linear maps, is the convolution unit. -/
lemma _root_.WithConv.algHom_toConv_mul_toConv_inv (f : WithConv (H →ₐ[R] A)) :
    toConv f.ofConv.toLinearMap * toConv (f⁻¹).ofConv.toLinearMap = 1 := by
  rw [← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne]

/-- The inverse of a point convolved with the point, as linear maps, is the convolution unit. -/
lemma _root_.WithConv.algHom_toConv_inv_mul_toConv (f : WithConv (H →ₐ[R] A)) :
    toConv (f⁻¹).ofConv.toLinearMap * toConv f.ofConv.toLinearMap = 1 := by
  rw [← AlgHom.toLinearMap_convMul, inv_mul_cancel, AlgHom.toLinearMap_convOne]

/-- Precomposing an algebra homomorphism into a commutative algebra twice with the antipode gives
it back: `f ∘ S² = f`, since `f ∘ S` is the convolution inverse of `f` and inversion in the
convolution group is involutive. The antipode itself need not be involutive. -/
@[simp]
lemma antipodeComp_antipodeComp (f : H →ₐ[R] A) : antipodeComp (antipodeComp f) = f := by
  simpa only [WithConv.algHom_inv_def, ofConv_toConv] using
    congrArg WithConv.ofConv (inv_inv (toConv f))

/-- Pointwise form of `antipodeComp_antipodeComp`: an algebra homomorphism into a commutative
algebra is invariant under the square of the antipode, `f (S (S h)) = f h`. -/
@[simp]
lemma apply_antipode_antipode (f : H →ₐ[R] A) (h : H) :
    f (antipode R (antipode R h)) = f h := by
  simpa only [antipodeComp_apply] using DFunLike.congr_fun (antipodeComp_antipodeComp f) h

end Hopf

section Bialgebra

variable [Semiring H] [_root_.Bialgebra R H] [CommSemiring A] [Algebra R A]
variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- Functoriality of `A ↦ (H →ₐ[R] A)` in the value algebra: an `R`-algebra homomorphism
`φ : A →ₐ[R] B` induces, by post-composition, a monoid homomorphism between the convolution
monoids. This needs only the bialgebra structure on `H`. When `H` is moreover a Hopf algebra,
these convolution monoids are the convolution groups (`convGroupOfSemiring`); a `MonoidHom`
between groups is automatically a group homomorphism, so no separate construction is needed
there. -/
noncomputable def mapValue (φ : A →ₐ[R] B) :
    WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] B) where
  toFun f := toConv (φ.comp f.ofConv)
  map_one' := by simp [AlgHom.convOne_def, ← AlgHom.comp_assoc]
  map_mul' f g := by simp [AlgHom.comp_convMul_distrib]

/-- `mapValue φ` acts pointwise by post-composition: `(mapValue φ f) = φ ∘ f`. -/
@[simp]
lemma mapValue_apply (φ : A →ₐ[R] B) (f : WithConv (H →ₐ[R] A)) :
    mapValue φ f = toConv (φ.comp f.ofConv) := (rfl)

/-- On underlying homomorphisms, `mapValue φ` is post-composition with `φ`, as functions. -/
lemma ofConv_comp_mapValue (φ : A →ₐ[R] B) :
    ofConv ∘ mapValue (H := H) φ = (fun f : H →ₐ[R] A ↦ φ.comp f) ∘ ofConv := by
  ext f h
  simp

/-- `mapValue` preserves the identity: `mapValue (𝟙 A)` is the identity monoid homomorphism. -/
@[simp]
lemma mapValue_id :
    mapValue (H := H) (AlgHom.id R A) = MonoidHom.id (WithConv (H →ₐ[R] A)) := by
  ext f : 1
  simp

/-- Two points `x` and `y` have the same image under `mapValue φ` exactly when `φ` sends `x h` and
`y h` to the same element for every `h` in `H`. -/
lemma mapValue_eq_mapValue_iff {φ : A →ₐ[R] B} {x y : WithConv (H →ₐ[R] A)} :
    mapValue φ x = mapValue φ y ↔ ∀ h, φ (x.ofConv h) = φ (y.ofConv h) := by
  simp only [mapValue_apply, WithConv.toConv_injective.eq_iff, AlgHom.ext_iff, AlgHom.comp_apply]

/-- An injective homomorphism of value algebras induces an injective map on points: a point is
determined by its values. -/
lemma mapValue_injective {φ : A →ₐ[R] B} (hφ : Function.Injective φ) :
    Function.Injective (mapValue (H := H) φ) := fun _ _ hfg ↦
  WithConv.ofConv_injective <| AlgHom.ext fun h ↦ hφ (mapValue_eq_mapValue_iff.mp hfg h)

/-- Two convolution points with values in a commutative ring `S` have equal reductions modulo
an ideal `I` exactly when their values agree modulo `I` on every element of `H`. -/
theorem mapValue_quotientMk_eq_iff {S : Type*} [CommRing S] [Algebra R S] {I : Ideal S}
    {x y : WithConv (H →ₐ[R] S)} :
    mapValue (Ideal.Quotient.mkₐ R I) x = mapValue (Ideal.Quotient.mkₐ R I) y ↔
      ∀ h, x.ofConv h - y.ofConv h ∈ I := by
  simp only [mapValue_eq_mapValue_iff, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem]

/-- The image of `mapValue φ` consists of the points whose underlying homomorphisms factor
through `φ`. -/
lemma range_mapValue (φ : A →ₐ[R] B) :
    Set.range (mapValue (H := H) φ) = ofConv ⁻¹' Set.range fun f : H →ₐ[R] A ↦ φ.comp f := by
  ext f
  refine ⟨?_, fun ⟨g, hg⟩ => ⟨toConv g, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.ofConv, by simp⟩
  · simp [hg]

/-- If post-composition with `φ` is surjective on algebra homomorphisms from `H`, then the map on
points is surjective. -/
lemma mapValue_surjective {φ : A →ₐ[R] B}
    (hφ : Function.Surjective fun f : H →ₐ[R] A ↦ φ.comp f) :
    Function.Surjective (mapValue (H := H) φ) := by
  rw [← Set.range_eq_univ, range_mapValue, Set.range_eq_univ.mpr hφ, Set.preimage_univ]

/-- For an injective homomorphism `φ` of value algebras, a point comes from a point valued in the
source of `φ` exactly when each of its values lies in the range of `φ`. -/
lemma mem_mrange_mapValue_iff {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {f : WithConv (H →ₐ[R] B)} :
    f ∈ MonoidHom.mrange (mapValue (H := H) φ) ↔ ∀ h, f.ofConv h ∈ φ.range := by
  refine ⟨?_, fun hf => ?_⟩
  · rintro ⟨g, rfl⟩ h
    rw [mapValue_apply, ofConv_toConv]
    exact φ.mem_range_self _
  · -- The values lie in the range of `φ`; invert `φ` there.
    refine ⟨toConv ((AlgEquiv.ofInjective φ hφ).symm.toAlgHom.comp (f.ofConv.codRestrict _ hf)),
      WithConv.ofConv_injective (AlgHom.ext fun h => ?_)⟩
    simp [← AlgEquiv.ofInjective_apply _ hφ]

variable {C : Type*} [CommSemiring C] [Algebra R C]

/-- **Points preserve equalizers.** When an injective `φ : A →ₐ[R] B` maps onto the equalizer of
`ψ₁ ψ₂ : B →ₐ[R] C`, a point comes from a point valued in `A` exactly when its two images under
`mapValue ψ₁` and `mapValue ψ₂` agree. -/
lemma mem_mrange_mapValue_iff_mapValue_eq_mapValue {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {ψ₁ ψ₂ : B →ₐ[R] C} (hψ : {b | ψ₁ b = ψ₂ b} = Set.range φ) {f : WithConv (H →ₐ[R] B)} :
    f ∈ MonoidHom.mrange (mapValue (H := H) φ) ↔ mapValue ψ₁ f = mapValue ψ₂ f := by
  simp [mem_mrange_mapValue_iff hφ, AlgHom.ext_iff, ← SetLike.mem_coe, ← hψ]

/-- When the image of an injective `φ : A →ₐ[R] B` is exactly the set of fixed points of an
endomorphism `τ` of `B`, a point comes from a point valued in `A` exactly when it is fixed by
`mapValue τ`: descent of points along an extension of coefficients whose fixed ring is the base. -/
lemma mem_mrange_mapValue_iff_mapValue_eq {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {τ : B →ₐ[R] B} (hτ : {b | τ b = b} = Set.range φ) {f : WithConv (H →ₐ[R] B)} :
    f ∈ MonoidHom.mrange (mapValue (H := H) φ) ↔ mapValue τ f = f := by
  rw [mem_mrange_mapValue_iff_mapValue_eq_mapValue hφ (ψ₂ := AlgHom.id R B) hτ, mapValue_id,
    MonoidHom.id_apply]

/-- Let `K` be the ring of invariants of `L`, for instance let `L / K` be a Galois extension of
fields. A point valued in `L` comes from a point valued in `K` exactly when it is fixed by the
automorphisms of `L` over `K`. -/
lemma mem_mrange_mapValue_toAlgHom_iff (K : Type*) {L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [FaithfulSMul K L]
    [Algebra.IsInvariant K L (L ≃ₐ[K] L)] {t : WithConv (H →ₐ[R] L)} :
    t ∈ MonoidHom.mrange (mapValue (H := H) (IsScalarTower.toAlgHom R K L)) ↔
      ∀ γ : L ≃ₐ[K] L, mapValue ((γ : L →ₐ[K] L).restrictScalars R) t = t := by
  refine (mem_mrange_mapValue_iff (FaithfulSMul.algebraMap_injective K L)).trans
    ⟨fun h γ ↦ ?_, fun h x ↦ ?_⟩
  · refine WithConv.ext (AlgHom.ext fun x ↦ ?_)
    obtain ⟨a, ha⟩ := h x
    simp [← ha]
  · refine Algebra.IsInvariant.isInvariant (self := ‹Algebra.IsInvariant K L (L ≃ₐ[K] L)›) _
      fun γ ↦ ?_
    simpa using congrArg (fun s : WithConv (H →ₐ[R] L) ↦ s.ofConv x) (h γ)

/-- When the image of an injective `φ : A →ₐ[R] B` contains the periodic points of an endomorphism
`τ` of `B`, every periodic point of `mapValue τ` comes from a point valued in `A`. -/
lemma periodicPts_mapValue_subset_range {φ : A →ₐ[R] B} (hφ : Function.Injective φ) {τ : B →ₐ[R] B}
    (hτ : Function.periodicPts τ ⊆ Set.range φ) :
    Function.periodicPts (mapValue (H := H) τ) ⊆ Set.range (mapValue φ) := by
  rintro f ⟨n, hn, hf⟩
  have heval (x : H) : Function.Semiconj (fun g : WithConv (H →ₐ[R] B) ↦ g.ofConv x)
      (mapValue τ) τ := fun g ↦ by simp
  exact (mem_mrange_mapValue_iff hφ).mpr fun x ↦ hτ ⟨n, hn, hf.map (heval x)⟩

/-- `mapValue` preserves composition: `mapValue (ψ ∘ φ) = mapValue ψ ∘ mapValue φ`. -/
lemma mapValue_comp (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) :
    mapValue (H := H) (ψ.comp φ) = (mapValue ψ).comp (mapValue φ) := by
  ext f : 1
  simp [AlgHom.comp_assoc]

/-- Mapping a point along `φ` and then along `ψ` maps it along `ψ ∘ φ`. -/
lemma mapValue_mapValue (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) (f : WithConv (H →ₐ[R] A)) :
    mapValue ψ (mapValue φ f) = mapValue (ψ.comp φ) f := by
  rw [mapValue_comp, MonoidHom.comp_apply]

/-- A commutative square of value algebras induces a commutative square on points. For two equal
sides, a map that intertwines endomorphisms of the value algebras also intertwines the endomorphisms
of the points. -/
lemma mapValue_comp_mapValue_eq {D : Type*} [CommSemiring D] [Algebra R D] {ψ : B →ₐ[R] D}
    {φ : A →ₐ[R] B} {ψ' : C →ₐ[R] D} {φ' : A →ₐ[R] C} (h : ψ.comp φ = ψ'.comp φ') :
    (mapValue (H := H) ψ).comp (mapValue φ) = (mapValue ψ').comp (mapValue φ') := by
  rw [← mapValue_comp, h, mapValue_comp]

/-- The iterates of the map on points along an endomorphism `φ` of the value algebra are the maps
along the powers of `φ`. -/
lemma iterate_mapValue (φ : A →ₐ[R] A) (n : ℕ) :
    (⇑(mapValue (H := H) φ))^[n] = mapValue (φ ^ n) := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    ext
    simp [ih]

/-- Extending a base-valued point to `A` and then mapping it along `φ : A →ₐ[R] B` extends it to
`B`. -/
lemma mapValue_mapValue_ofId (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] R)) :
    mapValue φ (mapValue (Algebra.ofId R A) g) = mapValue (Algebra.ofId R B) g := by
  rw [← MonoidHom.comp_apply, ← mapValue_comp, Algebra.comp_ofId]

/-- The iterates of the action of an automorphism `σ` on points are the actions of the powers of
`σ`. -/
lemma _root_.AlgEquiv.iterate_mapValue (σ : A ≃ₐ[R] A) (n : ℕ) (g : WithConv (H →ₐ[R] A)) :
    (mapValue (σ : A →ₐ[R] A))^[n] g = mapValue ((σ ^ n : A ≃ₐ[R] A) : A →ₐ[R] A) g := by
  rw [AlgHom.iterate_mapValue, ← AlgEquiv.toAlgHomHom_apply, ← AlgEquiv.toAlgHomHom_apply, map_pow]

/-- An isomorphism `e : A ≃ₐ[R] B` of value algebras induces, by post-composition, an
isomorphism of convolution monoids, with inverse induced by `e.symm`. -/
noncomputable def _root_.AlgEquiv.mapValueMulEquiv (e : A ≃ₐ[R] B) :
    WithConv (H →ₐ[R] A) ≃* WithConv (H →ₐ[R] B) where
  toFun := mapValue (e : A →ₐ[R] B)
  invFun := mapValue (e.symm : B →ₐ[R] A)
  left_inv f := by
    rw [← MonoidHom.comp_apply, ← mapValue_comp, AlgEquiv.symm_comp, mapValue_id,
      MonoidHom.id_apply]
  right_inv f := by
    rw [← MonoidHom.comp_apply, ← mapValue_comp, AlgEquiv.comp_symm, mapValue_id,
      MonoidHom.id_apply]
  map_mul' := map_mul _

@[simp]
lemma _root_.AlgEquiv.mapValueMulEquiv_apply (e : A ≃ₐ[R] B) (f : WithConv (H →ₐ[R] A)) :
    e.mapValueMulEquiv f = mapValue (e : A →ₐ[R] B) f := (rfl)

@[simp]
lemma _root_.AlgEquiv.mapValueMulEquiv_symm_apply (e : A ≃ₐ[R] B) (f : WithConv (H →ₐ[R] B)) :
    e.mapValueMulEquiv.symm f = mapValue (e.symm : B →ₐ[R] A) f := (rfl)

variable (R H A) in
/-- The automorphism group of a commutative `R`-algebra `A` acts on the convolution monoid of
`A`-valued points by automorphisms, through the values. -/
noncomputable def _root_.AlgEquiv.mapValueMulAut :
    (A ≃ₐ[R] A) →* MulAut (WithConv (H →ₐ[R] A)) where
  toFun σ := σ.mapValueMulEquiv
  map_one' := by
    ext g : 1
    exact ofConv_injective (AlgHom.ext fun a ↦ by simp)
  map_mul' σ τ := by
    ext g : 1
    exact ofConv_injective (AlgHom.ext fun a ↦ by simp)

@[simp]
lemma _root_.AlgEquiv.mapValueMulAut_apply_apply (σ : A ≃ₐ[R] A) (g : WithConv (H →ₐ[R] A)) :
    AlgEquiv.mapValueMulAut R H A σ g = mapValue (σ : A →ₐ[R] A) g :=
  σ.mapValueMulEquiv_apply g

/-- The `n`-th convolution power of the identity of a commutative bialgebra `K` is the coordinate
map of `x ↦ x ^ n` on points. -/
lemma ofConv_convPow_id_apply {K : Type*} [CommSemiring K] [_root_.Bialgebra R K]
    (x : WithConv (K →ₐ[R] A)) (n : ℕ) (f : K) :
    x.ofConv ((toConv (AlgHom.id R K) ^ n).ofConv f) = (x ^ n).ofConv f := by
  simpa using congrArg (fun z ↦ z.ofConv f)
    (map_pow (mapValue (H := K) x.ofConv) (toConv (AlgHom.id R K)) n)

end Bialgebra

section FixedPoints

variable [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A]
variable {B : Type*} [CommSemiring B] [Algebra R B] {φ : A →ₐ[R] B} {σ : B →ₐ[R] B}

/-- **Points of the fixed ring.** If an injective `φ : A → B` maps onto the elements of `B` fixed by
an endomorphism `σ`, then extension of scalars along `φ` is an isomorphism from the group of points
valued in `A` to the group of points valued in `B` that are fixed by `σ`. -/
noncomputable def pointsEquivFixedSubgroup (hφ : Function.Injective φ)
    (hσ : {x | σ x = x} = Set.range φ) :
    WithConv (H →ₐ[R] A) ≃* TauCeti.fixedSubgroup (G := WithConv (H →ₐ[R] B)) (mapValue σ) :=
  (MonoidHom.ofInjective (mapValue_injective hφ)).trans <| MulEquiv.subgroupCongr <|
    SetLike.ext fun _ ↦ mem_mrange_mapValue_iff_mapValue_eq hφ hσ

/-- The fixed point corresponding to a point valued in `A` is its extension of scalars. -/
@[simp]
theorem coe_pointsEquivFixedSubgroup_apply (hφ : Function.Injective φ)
    (hσ : {x | σ x = x} = Set.range φ) (x : WithConv (H →ₐ[R] A)) :
    (pointsEquivFixedSubgroup hφ hσ x : WithConv (H →ₐ[R] B)) = mapValue φ x := by
  rw [pointsEquivFixedSubgroup, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- The point valued in `A` corresponding to a fixed point extends to that fixed point. This is a
`simp↓` lemma so that it fires before `simp` unfolds `mapValue` with `mapValue_apply`. -/
@[simp↓]
theorem mapValue_pointsEquivFixedSubgroup_symm (hφ : Function.Injective φ)
    (hσ : {x | σ x = x} = Set.range φ)
    (x : TauCeti.fixedSubgroup (G := WithConv (H →ₐ[R] B)) (mapValue σ)) :
    mapValue φ ((pointsEquivFixedSubgroup hφ hσ).symm x) = x := by
  rw [← coe_pointsEquivFixedSubgroup_apply hφ hσ, MulEquiv.apply_symm_apply]

end FixedPoints

section Action

variable {B Γ : Type*} [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B] [Monoid Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B]
  [SMulDistribClass Γ A B] [SMulCommClass Γ R A] [SMulCommClass Γ R B]

/-- If `Γ` acts compatibly on `A` and on an `A`-algebra `B`, then the map from `A`-valued to
`B`-valued points commutes with the actions of `Γ` through the values. -/
lemma mapValue_toAlgHom_mapValue_eq [Semiring H] [_root_.Bialgebra R H] (σ : Γ)
    (f : WithConv (H →ₐ[R] A)) :
    mapValue (MulSemiringAction.toAlgHom R B σ) (mapValue (IsScalarTower.toAlgHom R A B) f) =
      mapValue (IsScalarTower.toAlgHom R A B) (mapValue (MulSemiringAction.toAlgHom R A σ) f) :=
  DFunLike.congr_fun
    (mapValue_comp_mapValue_eq (AlgHom.ext fun x ↦ (algebraMap.smul' σ x B).symm)) f

/-- If `Γ` acts compatibly on `A` and on an `A`-algebra `B`, then its action on `B`-valued points
through the values preserves the points that come from `A`. -/
lemma range_mapValue_le_comap_mapValue_toAlgHom [Semiring H] [_root_.HopfAlgebra R H] (σ : Γ) :
    (mapValue (H := H) (IsScalarTower.toAlgHom R A B)).range ≤
      (mapValue (H := H) (IsScalarTower.toAlgHom R A B)).range.comap
        (mapValue (MulSemiringAction.toAlgHom R B σ)) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, (mapValue_toAlgHom_mapValue_eq σ f).symm⟩

end Action

section Pi

variable [Semiring H] [_root_.Bialgebra R H] {ι : Type*} {B : ι → Type*}
  [∀ i, CommSemiring (B i)] [∀ i, Algebra R (B i)]

/-- **Points valued in a product.** A point valued in a product `∀ i, B i` of commutative
algebras is the family of its components, as an isomorphism of convolution monoids. Its inverse
is Mathlib's `AlgHom.pi`. -/
noncomputable def piValueMulEquiv :
    WithConv (H →ₐ[R] ∀ i, B i) ≃* ∀ i, WithConv (H →ₐ[R] B i) where
  toFun f i := mapValue (Pi.evalAlgHom R B i) f
  invFun g := toConv (AlgHom.pi fun i ↦ (g i).ofConv)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := funext fun i ↦ map_mul (mapValue (Pi.evalAlgHom R B i)) f g

@[simp]
lemma piValueMulEquiv_apply (f : WithConv (H →ₐ[R] ∀ i, B i)) (i : ι) (h : H) :
    (piValueMulEquiv f i).ofConv h = f.ofConv h i := (rfl)

@[simp]
lemma piValueMulEquiv_symm_apply (g : ∀ i, WithConv (H →ₐ[R] B i)) (h : H) (i : ι) :
    (piValueMulEquiv.symm g).ofConv h i = (g i).ofConv h := (rfl)

end Pi

section CommHopf

variable [Semiring H] [_root_.HopfAlgebra R H] [IsCocomm R H] [CommSemiring A] [Algebra R A]

/-- When `H` is moreover cocommutative, the convolution group of `R`-algebra homomorphisms
`H →ₐ[R] A` is abelian. -/
noncomputable instance convCommGroupOfSemiring : CommGroup (WithConv (H →ₐ[R] A)) where
  mul_comm := mul_comm

end CommHopf

end AlgHom

namespace Algebra.TensorProduct

variable {R H A S : Type*} [CommSemiring R] [Semiring H] [Semiring A] [Algebra R A]
  [CommSemiring S] [Algebra R S]

variable [Bialgebra R H]

/-- Evaluation at a point `p` of `A` after the counit of `H` is evaluation at `p` and at the unit of
the convolution monoid of points of `H`. -/
theorem lift_comp_lTensor_counit (p : A →ₐ[R] S) :
    (lift p (_root_.Algebra.ofId R S) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        (counit (R := R) (A := H)).lTensor A =
      (lift p (1 : WithConv (H →ₐ[R] S)).ofConv
        fun _ _ ↦ .all _ _).toLinearMap :=
  by
    rw [AlgHom.convOne_def]
    exact congrArg AlgHom.toLinearMap (AlgHom.productMap_comp_lTensor p
      (_root_.Algebra.ofId R S) (Bialgebra.counitAlgHom R H))

/-- Evaluation at `p`, `g` and `h` after the comultiplication of `H` is evaluation at `p` and at the
convolution product `g * h`. -/
theorem lift_comp_lTensor_comul (p : A →ₐ[R] S) (g h : WithConv (H →ₐ[R] S)) :
    (lift p (lift g.ofConv h.ofConv
        fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        (comul (R := R) (A := H)).lTensor A =
      (lift p (g * h).ofConv fun _ _ ↦ .all _ _).toLinearMap :=
  by
    have hm : (g * h).ofConv =
        (productMap g.ofConv h.ofConv).comp (Bialgebra.comulAlgHom R H) :=
      AlgHom.ext fun x ↦ AlgHom.convMul_apply g h x
    rw [hm]
    exact congrArg AlgHom.toLinearMap (AlgHom.productMap_comp_lTensor p
      (productMap g.ofConv h.ofConv) (Bialgebra.comulAlgHom R H))

end Algebra.TensorProduct
