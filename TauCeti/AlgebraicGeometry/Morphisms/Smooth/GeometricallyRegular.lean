/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Smoothness over a field is geometric regularity

A scheme `X` locally of finite type over a field `k` is smooth over `k` exactly when it is
*geometrically regular*: for every field extension `K / k`, the base change
`X_K = X ×_k Spec K` is a regular scheme. Over an imperfect field regularity of `X` itself does not
suffice: the curve `y ^ 2 = x ^ p - t` over `𝔽_p(t)`, for an odd prime `p`, is regular but not
smooth.

One extension suffices. If `K` is perfect and `X_K` is regular, then `X_K` is smooth over `K`
(`AlgebraicGeometry.Scheme.Hom.regularLocus_eq_smoothLocus`), and smoothness descends along the
faithfully flat quasi-compact morphism `Spec K ⟶ Spec k`. Conversely a smooth `X` has smooth,
hence regular, base changes.

The smooth locus is detected in the same way, one point at a time. For any surjective, flat,
quasi-compact and universally closed `g : T ⟶ S`, a morphism `f : X ⟶ S` locally of finite
presentation is smooth at `x` exactly when its base change `X ×_S T ⟶ T` is smooth at every point
over `x`. Indeed the image in `X` of the closed nonsmooth locus of the base change is closed, and
`f` is smooth on its open complement by descent. For an algebraic extension `K / k` with `K`
perfect, for instance an algebraic closure or the perfect closure of `k`, this says that `X` is
smooth at `x` exactly when every point of `X_K` over `x` has a regular local ring.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_forall_mem_smoothLocus_pullback_snd`:
  smoothness at a point can be tested after a surjective, flat, quasi-compact, universally closed
  base change, at all points over it.
* `AlgebraicGeometry.Scheme.Hom.smooth_iff_isRegular_pullback_of_perfectField`: over a field `k`,
  `X` is smooth exactly when its base change to one perfect extension field is regular.
* `AlgebraicGeometry.Scheme.Hom.smooth_iff_forall_isRegular_pullback`: **`X` is smooth over `k`
  exactly when it is geometrically regular**, that is, when every base change to an extension field
  is regular.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_forall_mem_regularLocus`: `X` is smooth at `x`
  exactly when every point over `x` of the base change to an algebraic perfect extension is
  regular.

## References

* The Stacks Project, Chapter *Varieties*, Section *Geometrically regular schemes*, for
  geometric regularity of schemes over a field and its relation to smoothness.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S T : Scheme.{u}}

/-- **The smooth locus descends along universally closed fpqc base change.** Let `f : X ⟶ S` be
locally of finite presentation and let `g : T ⟶ S` be surjective, flat, quasi-compact and
universally closed, for instance `Spec K ⟶ Spec k` for an algebraic field extension `K / k`. Then
`f` is smooth at `x` exactly when the base change `X ×_S T ⟶ T` is smooth at every point lying
over `x`. -/
theorem mem_smoothLocus_iff_forall_mem_smoothLocus_pullback_snd (f : X ⟶ S) (g : T ⟶ S)
    [LocallyOfFinitePresentation f] [Surjective g] [Flat g] [QuasiCompact g]
    [UniversallyClosed g] {x : X} :
    x ∈ f.smoothLocus ↔
      ∀ y, pullback.fst f g y = x → y ∈ (pullback.snd f g).smoothLocus := by
  refine ⟨fun hx y hy ↦ preimage_smoothLocus_le_smoothLocus_pullback_snd f g
    (show pullback.fst f g y ∈ f.smoothLocus from hy ▸ hx), fun h ↦ ?_⟩
  -- The image `fst '' Z` of the nonsmooth locus `Z` of the base change is closed, and `x` avoids
  -- it. On the open complement `W` the base change of `f` is smooth, so `f` is smooth by descent.
  let Z := (SetLike.coe (pullback.snd f g).smoothLocus)ᶜ
  have hZ : IsClosed (pullback.fst f g '' Z) :=
    (pullback.fst f g).isClosedMap _ (pullback.snd f g).smoothLocus.isOpen.isClosed_compl
  let W : X.Opens := ⟨(pullback.fst f g '' Z)ᶜ, hZ.isOpen_compl⟩
  let V := pullback.fst f g ⁻¹ᵁ W
  have hV : V ≤ (pullback.snd f g).smoothLocus := fun y hy ↦ by
    by_contra hyZ
    exact hy ⟨y, hyZ, rfl⟩
  have hsq : IsPullback (pullback.fst f g ∣_ W) (V.ι ≫ pullback.snd f g) (W.ι ≫ f) g :=
    (isPullback_morphismRestrict _ _).paste_vert (IsPullback.of_hasPullback f g)
  have : Smooth (V.ι ≫ pullback.snd f g) := (smooth_ι_comp_iff_le_smoothLocus _ V).mpr hV
  have : Smooth (W.ι ≫ f) := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ this
  refine (smooth_ι_comp_iff_le_smoothLocus f W).mp this ?_
  rintro ⟨y, hyZ, rfl⟩
  exact hyZ (h y rfl)

variable {k : Type u} [Field k]

/-- **Smoothness over a field is regularity over a perfect extension.** Let `X` be locally of finite
type over a field `k` and let `K / k` be a field extension with `K` perfect, for instance an
algebraic closure of `k`. Then `X` is smooth over `k` exactly when its base change
`X ×_k Spec K` is a regular scheme. -/
theorem smooth_iff_isRegular_pullback_of_perfectField (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (K : Type u) [Field K] [Algebra k K] [PerfectField K] :
    Smooth f ↔ IsRegular (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  set g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  refine ⟨fun _ ↦ IsRegular.of_smooth (pullback.snd f g), fun _ ↦ ?_⟩
  have : Smooth (pullback.snd f g) := by
    rw [← smoothLocus_eq_top_iff, ← SetLike.coe_set_eq,
      ← (pullback.snd f g).regularLocus_eq_smoothLocus]
    exact Scheme.regularLocus_eq_univ
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (IsPullback.of_hasPullback f g).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ this

/-- **Smoothness over a field is geometric regularity.** A scheme `X` locally of finite type over
a field `k` is smooth over `k` exactly when its base change `X ×_k Spec K` to every field extension
`K / k`, with `K` in the universe of `k`, is a regular scheme. -/
theorem smooth_iff_forall_isRegular_pullback (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ ∀ (K : Type u) [Field K] [Algebra k K],
      IsRegular (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  ⟨fun _ _ _ _ ↦ IsRegular.of_smooth (pullback.snd _ _),
    fun h ↦ (f.smooth_iff_isRegular_pullback_of_perfectField (AlgebraicClosure k)).mpr (h _)⟩

/-- **The smooth locus over a field is detected by regularity over a perfect closure.** Let `X` be
locally of finite type over a field `k` and let `K / k` be an algebraic extension with `K` perfect,
for instance an algebraic closure or the perfect closure of `k`. Then `X` is smooth over `k` at `x`
exactly when every point of `X ×_k Spec K` lying over `x` has a regular local ring. -/
theorem mem_smoothLocus_iff_forall_mem_regularLocus (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (K : Type u) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [PerfectField K] {x : X} :
    x ∈ f.smoothLocus ↔
      ∀ y, pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) y = x →
        y ∈ (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).regularLocus := by
  set g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  -- `Spec K ⟶ Spec k` is integral, hence universally closed.
  have : IsIntegralHom g := IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R := k))
  rw [f.mem_smoothLocus_iff_forall_mem_smoothLocus_pullback_snd g]
  refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  exact (pullback.snd f g).mem_regularLocus_iff_mem_smoothLocus.symm

end AlgebraicGeometry.Scheme.Hom
