/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.RingTheory.Perfect.IsPRadical.Basic

/-!
# Connected fibres over a perfect scheme

Let `f : X ⟶ Y` be a universally closed morphism with geometrically connected fibres, for example
the resolution of a Schubert variety by an iterated bundle of projective spaces. In general this
does not give `f_* 𝒪_X = 𝒪_Y`, even for varieties: the normalization of a cuspidal curve is a
homeomorphism, also after every base change, but not an isomorphism. Over a perfect base in
characteristic `p` the problem disappears: if `X` is reduced and `Y` is perfect, then
`f_* 𝒪_X = 𝒪_Y`
(`AlgebraicGeometry.Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyConnected`).

The reason is that the only obstruction is a universal homeomorphism. Over an affine open
`Spec A` of `Y`, let `B` be the ring of functions on `f⁻¹(Spec A)`. It is integral over `A` because
`f` is universally closed, and `f⁻¹(Spec A) ⟶ Spec B` is closed and dominant, hence surjective. So
`Spec B ⟶ Spec A` again has geometrically connected fibres, and being integral it is a universal
homeomorphism. In characteristic `p` this means that every element of `B` has a `p ^ n`-th power
coming from `A`. As `A` is perfect and `B` is reduced, `A ⟶ B` is bijective.

No finiteness of `f` is used, so the result applies to perfections of proper morphisms, which are
usually not of finite type: if `f` is universally closed with geometrically connected fibres,
then `f^perf_* 𝒪 = 𝒪` for *any* `X` and `Y` over `𝔽_p`
(`AlgebraicGeometry.Scheme.Hom.isIso_app_perfection_of_geometricallyConnected`).

Every base change along a morphism of perfect schemes satisfies the same hypotheses. Consequently a
universally closed morphism of perfect schemes has geometrically connected fibres if and only if
the functions on each of its geometric fibres are the constants
(`Scheme.Hom.geometricallyConnected_iff_forall_isIso_appTop_pullback_snd_of_isPerfect`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 6, where these are the degree zero statements behind descent of vector
  bundles along perfectly proper morphisms with geometrically connected fibres; and Lemma 3.8 for
  universal homeomorphisms of perfect schemes. The argument here is elementary and does not use
  their descent results for the v-topology.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable (p : ℕ) [hp : Fact p.Prime] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The case of global sections over an affine base of
`isIso_app_of_universallyClosed_of_geometricallyConnected`. -/
private theorem isIso_appTop_of_isAffine [IsReduced X] [hY : Y.IsPerfect p] [IsAffine Y]
    [UniversallyClosed f] [GeometricallyConnected f] : IsIso f.appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have h : X.toSpecΓ ≫ Spec.map f.appTop = f ≫ Y.toSpecΓ := (toSpecΓ_naturality f).symm
  -- `X ⟶ Spec Γ(X, ⊤)` is surjective, being closed and dominant.
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := h ▸ inferInstance
  have : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have : Surjective X.toSpecΓ := inferInstance
  -- So `Spec Γ(X, ⊤) ⟶ Spec Γ(Y, ⊤)` is a universal homeomorphism.
  have : GeometricallyConnected (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [h]
    exact (MorphismProperty.cancel_right_of_respectsIso _ f Y.toSpecΓ).mpr ‹_›
  have : IsUniversalHomeomorphism (Spec.map f.appTop) :=
    (isUniversalHomeomorphism_iff_isIntegralHom_geometricallyConnected _).mpr
      ⟨IsIntegralHom.SpecMap_iff.mpr (isIntegral_appTop_of_universallyClosed f),
        .of_comp_surjective X.toSpecΓ _⟩
  -- In characteristic `p` it is therefore `p`-radical, from a perfect ring to a reduced one.
  have := IsUniversalHomeomorphism.isPRadical p f.appTop hY.natCast_eq_zero
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (IsPRadical.bijective_of_perfectRing f.appTop.hom p hY.natCast_eq_zero)

/-- **`f_* 𝒪_X = 𝒪_Y` for connected fibres over a perfect base.** Let `f : X ⟶ Y` be a universally
closed morphism with geometrically connected fibres. If `X` is reduced and `Y` is perfect, then
`Γ(Y, U) ⟶ Γ(X, f⁻¹ U)` is an isomorphism for every open `U` of `Y`. Neither normality of `Y` nor
any finiteness of `f` is needed. -/
theorem isIso_app_of_universallyClosed_of_geometricallyConnected [IsReduced X] [Y.IsPerfect p]
    [UniversallyClosed f] [GeometricallyConnected f] (U : Y.Opens) : IsIso (f.app U) := by
  refine f.isIso_app_of_isBasis Y.isBasis_range_affineOpens (fun U ↦ ?_) U
  have : IsAffine U.val := U.property
  have h := isIso_appTop_of_isAffine p (f ∣_ U)
  rw [morphismRestrict_appTop] at h
  have h' := (isIso_comp_right_iff _
    (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U.val ⊤)).op)).mp h
  -- Transport along `U.ι ''ᵁ ⊤ = U`, which changes the type of `f.app`.
  have key : ∀ W, W = U.val → IsIso (f.app W) → IsIso (f.app U.val) := by
    rintro _ rfl h
    exact h
  exact key _ U.val.ι_image_top h'

/-- **Perfections of morphisms with connected fibres.** If `f : X ⟶ Y` is a universally closed
morphism of schemes over `𝔽_p` with geometrically connected fibres, then its perfection satisfies
`f^perf_* 𝒪 = 𝒪`, without any hypothesis on the singularities of `X` and `Y`. -/
theorem isIso_app_perfection_of_geometricallyConnected (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) [UniversallyClosed f] [GeometricallyConnected f]
    (U : (Y.perfection p hY).Opens) : IsIso ((f.perfection p hX hY).app U) :=
  have : IsReduced (X.perfection p hX) := IsPerfect.isReduced (p := p)
  isIso_app_of_universallyClosed_of_geometricallyConnected p _ U

/-- A universally closed morphism `f : X ⟶ Y` of perfect schemes has geometrically connected fibres
if and only if the functions on each of its geometric fibres are the constants: for every
algebraically closed field `K` and every point `y : Spec K ⟶ Y`, the map
`K ⟶ Γ(X ×_Y Spec K, 𝒪)` is an isomorphism. -/
theorem geometricallyConnected_iff_forall_isIso_appTop_pullback_snd_of_isPerfect [X.IsPerfect p]
    [hY : Y.IsPerfect p] [UniversallyClosed f] :
    GeometricallyConnected f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ Y),
      IsIso (pullback.snd f y).appTop := by
  refine ⟨fun _ K _ _ y ↦ ?_, .of_forall_isIso_appTop_pullback_snd⟩
  have hK : (p : K) = 0 := by
    simpa using congr((ΓSpecIso (.of K)).hom $(natCast_eq_zero_of_hom y hY.natCast_eq_zero))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hK
  have : (Spec (.of K)).IsPerfect p := (isPerfect_Spec_iff K).mpr ⟨hK, inferInstance⟩
  have : IsReduced (pullback f y) := IsPerfect.isReduced (p := p)
  exact isIso_app_of_universallyClosed_of_geometricallyConnected p (pullback.snd f y) ⊤

end AlgebraicGeometry.Scheme.Hom
