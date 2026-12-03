/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Hom
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Section
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# The relative dimension of an abelian scheme

The **relative dimension** of an abelian scheme `A` over `S` is the function `S → ℕ` sending a
point `s` to the dimension of the fibre `A_s`. It is a locally constant function, not a number:
on a disconnected base the fibres over different components may have different dimensions. An
abelian scheme is smooth of relative dimension `g` in Mathlib's sense
(`SmoothOfRelativeDimension g`) exactly when this function is constantly `g`.

Local constancy needs neither properness nor the group law. The structure morphism is smooth with
geometrically connected fibres, so its fibres are smooth and connected, hence irreducible, schemes
over the residue fields. Near each point of `A` the structure morphism is smooth of some relative
dimension `n`; every fibre meeting that open neighbourhood is irreducible with a nonempty open
part of pure dimension `n`, hence has dimension `n`. Since smooth morphisms are open, the fibres
over an open neighbourhood of each point of `S` all have the same dimension
(`TauCeti.AlgebraicGeometry.isLocallyConstant_topologicalKrullDim_fiber`).

The relative dimension is pulled back by base change, since the fibre of `A_T` over `t` is the
base change of the fibre of `A` over the image of `t` along an extension of residue fields. It is
zero for the identity abelian scheme, and it only depends on the underlying scheme over `S`.

Conversely, an abelian scheme of relative dimension zero is canonically the identity abelian scheme:
its zero section is an isomorphism. Its structure morphism is smooth of relative dimension zero,
that is étale, with connected fibres, and a section of such a morphism (indeed of any unramified
one) is an isomorphism (`AlgebraicGeometry.Scheme.Hom.isIso_of_comp_eq_id_of_unramified`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianScheme.relativeDimension`: the function `s ↦ dim A_s`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.topologicalKrullDim_fiber`: the fibre over `s` has
  Krull dimension `A.relativeDimension s`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isLocallyConstant_relativeDimension`: the relative
  dimension is locally constant.
* `TauCeti.AlgebraicGeometry.AbelianScheme.smoothOfRelativeDimension_iff`: `A` is smooth of
  relative dimension `n` over `S` exactly when its relative dimension is constantly `n`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.relativeDimension_baseChange`: for `f : T ⟶ S`, the
  relative dimension of `A_T` at `t` is that of `A` at `f t`.
* `AbelianScheme.smoothOfRelativeDimension_baseChange_fromSpecResidueField`: the fibre of `A` over
  `s`, its base change to `Spec κ(s)`, is smooth of relative dimension `A.relativeDimension s`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.relativeDimension_identity`: the identity abelian
  scheme has relative dimension zero.
* `TauCeti.AlgebraicGeometry.AbelianScheme.relativeDimension_eq_of_iso`: abelian schemes with
  isomorphic underlying schemes over `S` have the same relative dimension.
* `TauCeti.AlgebraicGeometry.AbelianScheme.inv_toOver_hom_eq_zeroSection`: the inverse of an
  invertible structure morphism is the zero section.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIso_zeroSection_iff_isIso_hom`: the zero section is
  an isomorphism exactly when the structure morphism is one.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIso_zeroSection_iff` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.isIso_toOver_hom_iff`: the zero section and structure
  morphism are isomorphisms exactly when the relative dimension is zero everywhere.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isoIdentity`: an abelian scheme of relative dimension
  zero is isomorphic to the identity abelian scheme through its structure morphism.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isZero_iff_forall_relativeDimension_eq_zero`: an abelian
  scheme is a zero object iff its relative dimension is identically zero.
* `TauCeti.AlgebraicGeometry.AbelianScheme.mulBy_eq_id_of_forall_relativeDimension_eq_zero` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.isIso_mulBy_of_forall_relativeDimension_eq_zero`: on a
  relative-dimension-zero abelian scheme, multiplication by any integer is the identity.

## References

* G. Faltings and C.-L. Chai, *Degeneration of abelian varieties*, Chapter I, §1.
* J. S. Milne, *Abelian varieties* (2022 revision), §20.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti

namespace AlgebraicGeometry

namespace AbelianScheme

universe u

variable {S T : Scheme.{u}}

/-- The **relative dimension** of an abelian scheme `A` over `S` at a point `s : S`: the Krull
dimension of the fibre `A_s` (`topologicalKrullDim_fiber`). It is a locally constant function of
`s` (`isLocallyConstant_relativeDimension`). -/
noncomputable def relativeDimension (A : AbelianScheme S) (s : S) : ℕ :=
  ((topologicalKrullDim (A.toOver.hom.fiber s)).unbotD 0).toNat

/-- The fibre of an abelian scheme `A` over `s` has Krull dimension `A.relativeDimension s`. -/
@[simp]
theorem topologicalKrullDim_fiber (A : AbelianScheme S) (s : S) :
    topologicalKrullDim (A.toOver.hom.fiber s) = A.relativeDimension s := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_fiber_eq_natCast A.toOver.hom s
  simp [relativeDimension, hn]

/-- The relative dimension of an abelian scheme is a locally constant function on the base. -/
theorem isLocallyConstant_relativeDimension (A : AbelianScheme S) :
    IsLocallyConstant A.relativeDimension :=
  (isLocallyConstant_topologicalKrullDim_fiber A.toOver.hom).comp fun d ↦ (d.unbotD 0).toNat

/-- An abelian scheme is smooth of relative dimension `n` over its base exactly when its relative
dimension is constantly `n`. -/
theorem smoothOfRelativeDimension_iff (A : AbelianScheme S) (n : ℕ) :
    SmoothOfRelativeDimension n A.toOver.hom ↔ ∀ s, A.relativeDimension s = n := by
  simp only [smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq,
    topologicalKrullDim_fiber, Nat.cast_inj]

/-- The relative dimension of the base change of `A` along `f : T ⟶ S` at `t` is the relative
dimension of `A` at `f t`. -/
@[simp]
theorem relativeDimension_baseChange (A : AbelianScheme S) (f : T ⟶ S) (t : T) :
    (A.baseChange f).relativeDimension t = A.relativeDimension (f t) := by
  -- The structure morphism of `A_T` is the base change `pullback.snd` of that of `A`.
  have h : topologicalKrullDim ((A.baseChange f).toOver.hom.fiber t) =
      topologicalKrullDim (A.toOver.hom.fiber (f t)) :=
    topologicalKrullDim_fiber_of_isPullback (IsPullback.of_hasPullback A.toOver.hom f) t
  rw [topologicalKrullDim_fiber, topologicalKrullDim_fiber] at h
  exact_mod_cast h

/-- The fibre of `A` over `s`, its base change along `Spec κ(s) ⟶ S`, is smooth of relative
dimension `A.relativeDimension s`. -/
theorem smoothOfRelativeDimension_baseChange_fromSpecResidueField (A : AbelianScheme S) (s : S) :
    SmoothOfRelativeDimension (A.relativeDimension s)
      (A.baseChange (S.fromSpecResidueField s)).toOver.hom := by
  rw [smoothOfRelativeDimension_iff]
  intro q
  rw [relativeDimension_baseChange, S.fromSpecResidueField_apply]

/-- The identity abelian scheme has relative dimension zero. -/
@[simp]
theorem relativeDimension_identity (s : S) : (identity S).relativeDimension s = 0 := by
  -- The structure morphism of the identity abelian scheme is `𝟙 S`, an open immersion.
  have : SmoothOfRelativeDimension 0 (identity S).toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 S))
  exact ((identity S).smoothOfRelativeDimension_iff 0).mp this s

/-- Abelian schemes whose underlying schemes over `S` are isomorphic have the same relative
dimension. The isomorphism need not respect the group laws; an isomorphism `e : A ≅ B` of abelian
schemes supplies one as `toOverFunctor.mapIso e`. -/
theorem relativeDimension_eq_of_iso {A B : AbelianScheme S} (e : A.toOver ≅ B.toOver) :
    A.relativeDimension = B.relativeDimension := by
  funext s
  -- An isomorphism over `S` is a cartesian square along `𝟙 S`.
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  have h : topologicalKrullDim (A.toOver.hom.fiber s) =
      topologicalKrullDim (B.toOver.hom.fiber s) :=
    topologicalKrullDim_fiber_of_isPullback
      (IsPullback.of_horiz_isIso (fst := e.hom.left) (g := 𝟙 S) ⟨by simp⟩) s
  rw [topologicalKrullDim_fiber, topologicalKrullDim_fiber] at h
  exact_mod_cast h

/-- The inverse of the structure morphism of an abelian scheme `A`, when it is invertible, is
the zero section. -/
@[simp]
lemma inv_toOver_hom_eq_zeroSection (A : AbelianScheme S) [IsIso A.toOver.hom] :
    inv A.toOver.hom = A.zeroSection :=
  IsIso.inv_eq_of_inv_hom_id A.zeroSection_comp_toOver_hom

/-- The zero section of an abelian scheme is an isomorphism exactly when its structure morphism
is one. -/
lemma isIso_zeroSection_iff_isIso_hom (A : AbelianScheme S) :
    IsIso A.zeroSection ↔ IsIso A.toOver.hom :=
  ⟨fun _ ↦ IsIso.eq_inv_of_hom_inv_id A.zeroSection_comp_toOver_hom ▸ inferInstance,
    fun _ ↦ A.inv_toOver_hom_eq_zeroSection ▸ inferInstance⟩

/-- **Abelian schemes of relative dimension zero.** The zero section of an abelian scheme `A`
over `S` is an isomorphism exactly when the relative dimension of `A` is zero at every point
of `S`. -/
theorem isIso_zeroSection_iff (A : AbelianScheme S) :
    IsIso A.zeroSection ↔ ∀ s, A.relativeDimension s = 0 := by
  rw [← smoothOfRelativeDimension_iff, isIso_zeroSection_iff_isIso_hom]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  rw [← isIso_zeroSection_iff_isIso_hom]
  -- The structure morphism is étale, with connected fibres.
  have : Etale A.toOver.hom := (Etale.iff_smoothOfRelativeDimension_zero _).mpr ‹_›
  exact A.toOver.hom.isIso_of_comp_eq_id_of_unramified
    (fun s ↦ (A.toOver.hom.isConnected_preimage_singleton s).isPreconnected)
    _ A.zeroSection_comp_toOver_hom

/-- An abelian scheme `A` of relative dimension zero is canonically isomorphic to the identity
abelian scheme `S`: the isomorphism is the structure morphism of `A`, with inverse the zero
section (`isIso_zeroSection_iff`). -/
noncomputable def isoIdentity (A : AbelianScheme S) (h : ∀ s, A.relativeDimension s = 0) :
    A ≅ identity S :=
  have : IsIso (toUnit A.toOver) :=
    have : IsIso A.toOver.hom :=
      (isIso_zeroSection_iff_isIso_hom A).mp ((isIso_zeroSection_iff A).mpr h)
    have : IsIso ((Over.forget S).map (toUnit A.toOver)) := by
      rwa [Over.forget_map, Over.toUnit_left]
    isIso_of_reflects_iso _ (Over.forget S)
  -- `toUnit` preserves the group laws because morphisms into the unit
  -- `(identity S).toOver = 𝟙_ (Over S)` (`identity_toOver`) are unique.
  @isoMk _ _ _ (@asIso _ _ _ _ (toUnit A.toOver) this) ⟨toUnit_unique _ _, toUnit_unique _ _⟩

@[simp]
lemma toOverHom_isoIdentity_hom (A : AbelianScheme S) (h : ∀ s, A.relativeDimension s = 0) :
    toOverHom (A.isoIdentity h).hom = toUnit A.toOver :=
  toUnit_unique _ _

/-- The inverse of `isoIdentity` is the zero section. -/
@[simp]
lemma toOverHom_isoIdentity_inv (A : AbelianScheme S) (h : ∀ s, A.relativeDimension s = 0) :
    toOverHom (A.isoIdentity h).inv = η[A.toOver] := by
  -- The unit of the identity abelian scheme is the identity of `S`, and `isoIdentity` preserves
  -- units.
  have h₁ : η[(identity S).toOver] = 𝟙 _ := toUnit_unique _ _
  rw [← one_hom (A.isoIdentity h).inv, h₁]
  exact (Category.id_comp _).symm

/-- The structure morphism of an abelian scheme is an isomorphism if and only if its relative
dimension is identically `0`. -/
theorem isIso_toOver_hom_iff (A : AbelianScheme S) :
    IsIso A.toOver.hom ↔ ∀ s : S, A.relativeDimension s = 0 :=
  (isIso_zeroSection_iff_isIso_hom A).symm.trans (isIso_zeroSection_iff A)

/-- An abelian scheme over `S` is a zero object in `AbelianScheme S` if and only if its relative
dimension is identically `0`. -/
theorem isZero_iff_forall_relativeDimension_eq_zero (A : AbelianScheme S) :
    IsZero A ↔ ∀ s : S, A.relativeDimension s = 0 := by
  constructor
  · intro hA s
    have h := congrFun
      (relativeDimension_eq_of_iso (toOverFunctor.mapIso (hA.iso (isZero_identity S)))) s
    simpa using h
  · intro h
    exact (isZero_identity S).of_iso (isoIdentity A h)

/-- On an abelian scheme of relative dimension `0` everywhere, multiplication by any integer `n` is
the identity morphism. -/
theorem mulBy_eq_id_of_forall_relativeDimension_eq_zero {A : AbelianScheme S}
    (h : ∀ s : S, A.relativeDimension s = 0) (n : ℤ) :
    A.mulBy n = 𝟙 A.toOver := by
  have : IsIso A.toOver.hom := (isIso_toOver_hom_iff A).mpr h
  apply Over.OverMorphism.ext
  rw [← cancel_mono A.toOver.hom, Over.w, Over.id_left, Category.id_comp]

/-- On an abelian scheme of relative dimension `0` everywhere, multiplication by any integer `n` is
an isomorphism. -/
theorem isIso_mulBy_of_forall_relativeDimension_eq_zero {A : AbelianScheme S}
    (h : ∀ s : S, A.relativeDimension s = 0) (n : ℤ) :
    IsIso (A.mulBy n) := by
  rw [mulBy_eq_id_of_forall_relativeDimension_eq_zero h n]
  infer_instance

end AbelianScheme

end AlgebraicGeometry

end TauCeti
