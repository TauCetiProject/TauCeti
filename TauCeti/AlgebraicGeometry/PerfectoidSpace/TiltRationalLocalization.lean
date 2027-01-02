/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PerfectoidSpace.SpaTilt
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.RationalSubset
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.PresentationIndependence
import TauCeti.RingTheory.Perfectoid.RationalLocalization.Basic
import TauCeti.RingTheory.Perfectoid.UniformTilt.Equiv

/-!
# The tilt of a rational localization

Let `B` be a perfectoid Tate ring and `(B, B⁺)` a Huber pair with tilt `(B♭, B♭⁺)`. Let `R(T / s)`
be a rational subset of `Spa(B, B⁺)` which corresponds to the rational subset `R(T' / s')` of
`Spa(B♭, B♭⁺)` under the tilting map. Then the tilt of `B⟨T / s⟩` is `B♭⟨T' / s'⟩`, by a unique
topological ring isomorphism over `B♭`. The two presentations are arbitrary: `T` and `s` need not be
the sharps of `T'` and `s'`.

The isomorphism comes from the case of a presentation by sharps, which is
`TauCeti.Huber.PairOfDefinition.existsUnique_ringEquiv_uniformTilt_completion_locTopology`, and the
independence of the presentation.

## Main definitions

* `TauCeti.PerfectoidSpace.ratLocTiltEquiv`: the ring isomorphism from the tilt of `B⟨T / s⟩` to
  `B♭⟨T' / s'⟩`, if `R(T / s)` is the preimage of `R(T' / s')` under the tilting map.

## Main results

Under the hypotheses of `ratLocTiltEquiv`:

* `TauCeti.PerfectoidSpace.isHomeomorph_ratLocTiltEquiv`: it is a homeomorphism.
* `TauCeti.PerfectoidSpace.ratLocTiltEquiv_map_algebraMap`,
  `TauCeti.PerfectoidSpace.ratLocTiltEquiv_symm_algebraMap`: it and its inverse are compatible with
  the maps from `B♭`.
* `TauCeti.PerfectoidSpace.eq_ratLocTiltEquiv`: it is the only ring isomorphism with these two
  properties.

## References

* P. Scholze, *Étale cohomology of diamonds*, Theorem 3.18.
* P. Scholze, *Perfectoid spaces*, Theorem 6.3.
* D. Hansen, K. S. Kedlaya, *Sheafiness criteria for Huber rings*, Proposition 3.8.
-/

public section

open TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization TauCeti.Perfectoid
  TauCeti.ValuationSpectrum

namespace TauCeti.PerfectoidSpace

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]

open scoped Classical in
/-- If `R(T / s)` is the preimage of `R(T' / s')` under the tilting map, then a unit can be
adjoined to `T'` such that `R(T' / s')` does not change and the sharps present `R(T / s)`. -/
private theorem exists_rationalSubset_image_coeff_zero_eq (P : Pair B) {T : Finset B} {s : B}
    {P₁ : PairOfDefinition (uniformTilt p B)} {T' : Finset (uniformTilt p B)}
    {s' : uniformTilt p B} (hden' : P₁.HasDenominatorPower T' s' (Localization.Away s'))
    (h : spaTilt (p := p) P ⁻¹' (Subtype.val ⁻¹' rationalSubset (P.tilt (p := p)).plus T' s') =
      Subtype.val ⁻¹' rationalSubset P.plus T s) :
    ∃ U : Finset (uniformTilt p B), T' ⊆ U ∧ (∃ u ∈ U, IsUnit u) ∧
      rationalSubset (P.tilt (p := p)).plus U s' = rationalSubset (P.tilt (p := p)).plus T' s' ∧
      rationalSubset P.plus T s = rationalSubset P.plus (U.image (uniformTilt.coeff p B 0))
        (uniformTilt.coeff p B 0 s') := by
  obtain ⟨m, hm⟩ := P₁.exists_forall_mem_idealImage_vle
    (P.tilt (p := p)).isRingOfIntegralElements.isOpen T' s' _ hden'
  -- a power of a pseudouniformizer is a unit in `Iᵐ`
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  obtain ⟨k, hk⟩ := (hϖ.isTopologicallyNilpotent.eventually_mem
    (P₁.hasBasis_nhds_zero.mem_of_mem (i := m) trivial)).exists
  let u := (hϖ.isUnit.pow k).unit
  have hU := rationalSubset_insert_of_forall_vle (P.tilt (p := p)).plus T' s' u (hm _ hk)
  refine ⟨insert (u : uniformTilt p B) T', Finset.subset_insert _ _,
    ⟨u, Finset.mem_insert_self _ _, u.isUnit⟩, hU, ?_⟩
  rw [← hU, spaTilt_preimage_rationalSubset] at h
  have h' := Subtype.preimage_coe_eq_preimage_coe_iff.mp h
  rwa [Set.inter_eq_right.mpr (rationalSubset_subset_spa _ _ _),
    Set.inter_eq_right.mpr (rationalSubset_subset_spa _ _ _), eq_comm] at h'

variable (P : Pair B) (P₀ : PairOfDefinition B) (T : Finset B) (s : B)
  (hden : P₀.HasDenominatorPower T s (Localization.Away s))
  [IsUniform (ratLoc P₀ T s hden)]
  [Fact (IsTopologicallyNilpotent (p : ratLoc P₀ T s hden))]
  (P₁ : PairOfDefinition (uniformTilt p B)) (T' : Finset (uniformTilt p B)) (s' : uniformTilt p B)
  (hden' : P₁.HasDenominatorPower T' s' (Localization.Away s'))

omit [IsTateRing (uniformTilt p B)] in
/-- Two topological ring isomorphisms from the tilt of `B⟨T / s⟩` to `B♭⟨T' / s'⟩` over `B♭` are
equal. -/
private theorem ringEquiv_uniformTilt_ratLoc_ext
    {e e' : uniformTilt p (ratLoc P₀ T s hden) ≃+* ratLoc P₁ T' s' hden'} (he : IsHomeomorph e)
    (he' : IsHomeomorph e')
    (hc : ∀ x, e (uniformTilt.map (algebraMap B _)
      (continuous_algebraMap_ratLoc P₀ T s hden) x) = algebraMap _ _ x)
    (hc' : ∀ x, e' (uniformTilt.map (algebraMap B _)
      (continuous_algebraMap_ratLoc P₀ T s hden) x) = algebraMap _ _ x) : e = e' := by
  -- the inverse maps are continuous and agree on `B♭`
  have ha (x : uniformTilt p B) : (P₁.toCompletionLoc T' s' _ hden' x : ratLoc P₁ T' s' hden') =
      algebraMap _ _ x := (DFunLike.congr_fun (algebraMap_ratLoc P₁ T' s' hden') x).symm
  have hsymm := P₁.completion_locTopology_ringHom_ext_of_continuous T' s' _ hden'
    (e.symm : ratLoc P₁ T' s' hden' →+* uniformTilt p (ratLoc P₀ T s hden)) e'.symm
    (e.toEquiv.continuous_symm_iff.mpr he.isOpenMap)
    (e'.toEquiv.continuous_symm_iff.mpr he'.isOpenMap) (RingHom.ext fun x ↦
      ((e.symm_apply_eq).mpr ((ha x).trans (hc x).symm)).trans
        ((e'.symm_apply_eq).mpr ((ha x).trans (hc' x).symm)).symm)
  exact RingEquiv.symm_bijective.injective (RingEquiv.ext fun y ↦ DFunLike.congr_fun hsymm y)

variable [IsPerfectoidTateRing p B]

-- The proof is long but is one chain: it composes three isomorphisms and follows `x ∈ B♭` through.
/-- There is a topological ring isomorphism from the tilt of `B⟨T / s⟩` to `B♭⟨T' / s'⟩` over
`B♭`. -/
private theorem exists_ringEquiv_uniformTilt_ratLoc
    (h : spaTilt (p := p) P ⁻¹' (Subtype.val ⁻¹' rationalSubset (P.tilt (p := p)).plus T' s') =
      Subtype.val ⁻¹' rationalSubset P.plus T s) :
    ∃ e : uniformTilt p (ratLoc P₀ T s hden) ≃+* ratLoc P₁ T' s' hden', IsHomeomorph e ∧
      ∀ x, e (uniformTilt.map (algebraMap B _) (continuous_algebraMap_ratLoc P₀ T s hden) x) =
        algebraMap _ _ x := by
  classical
  obtain ⟨U, hTU, hUu, hU, hV⟩ := exists_rationalSubset_image_coeff_zero_eq P hden' h
  have hdenU : P₁.HasDenominatorPower U s' (Localization.Away s') := hden'.mono hTU
  have hdenV := P₀.hasDenominatorPower_of_isOpen_span _ (uniformTilt.coeff p B 0 s')
    (Localization.Away (uniformTilt.coeff p B 0 s'))
    (U.isOpen_span_image_uniformTilt_coeff_zero_of_exists_isUnit hUu)
  have _ : IsPerfectoidTateRing p (ratLoc P₀ _ _ hdenV) :=
    P₀.isPerfectoidTateRing_completion_locTopology_image_coeff_zero _ hdenV
  have _ := IsPerfectoidTateRing.isUniform p (R := ratLoc P₀ _ _ hdenV)
  have _ : Fact (IsTopologicallyNilpotent (p : ratLoc P₀ _ _ hdenV)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  have hpl := P.isRingOfIntegralElements.isPowerBounded_of_mem
  have hpl' := (P.tilt (p := p)).isRingOfIntegralElements.isPowerBounded_of_mem
  -- change the presentation of `B⟨T / s⟩`, take the tilt, and change the presentation over `B♭`
  let e₁ : ratLoc P₀ T s hden ≃+* ratLoc P₀ _ _ hdenV :=
    presentationRingEquivOfEq P₀ P.plus hpl T s _ hden _ _ _ hdenV hV
  have he₁ : Continuous e₁ :=
    continuous_presentationRingEquivOfEq P₀ P.plus hpl T s _ hden _ _ _ hdenV hV
  have he₁' : Continuous e₁.symm :=
    continuous_presentationRingEquivOfEq_symm P₀ P.plus hpl T s _ hden _ _ _ hdenV hV
  obtain ⟨e₂, ⟨he₂, hc₂⟩, -⟩ :=
    P₀.existsUnique_ringEquiv_uniformTilt_completion_locTopology P₁ _ hdenV _ hdenU
  let e₃ : ratLoc P₁ U s' hdenU ≃+* ratLoc P₁ T' s' hden' :=
    presentationRingEquivOfEq P₁ _ hpl' U s' _ hdenU T' s' _ hden' hU
  have he₃ : IsHomeomorph e₃ := (Homeomorph.mk e₃.toEquiv
    (continuous_presentationRingEquivOfEq P₁ _ hpl' U s' _ hdenU T' s' _ hden' hU)
    (continuous_presentationRingEquivOfEq_symm P₁ _ hpl' U s' _ hdenU T' s' _ hden'
      hU)).isHomeomorph
  refine ⟨((e₁.uniformTilt (p := p) he₁ he₁').trans e₂).trans e₃,
    he₃.comp (he₂.comp (e₁.isHomeomorph_uniformTilt he₁ he₁')), fun x ↦ ?_⟩
  have h₁ : e₁.uniformTilt (p := p) he₁ he₁'
      (uniformTilt.map (algebraMap B _) (continuous_algebraMap_ratLoc P₀ T s hden) x) =
      uniformTilt.map (P₀.toCompletionLoc _ _ _ hdenV)
        (P₀.continuous_toCompletionLoc _ _ _ hdenV) x := uniformTilt.ext fun n ↦ by
    rw [RingEquiv.coeff_uniformTilt, uniformTilt.coeff_map, uniformTilt.coeff_map,
      algebraMap_ratLoc]
    exact DFunLike.congr_fun (presentationRingEquivOfEq_coe_comp_toCompletionLoc
      P₀ P.plus hpl T s _ hden _ _ _ hdenV hV) _
  refine Eq.trans ?_ (DFunLike.congr_fun (algebraMap_ratLoc P₁ T' s' hden') x).symm
  exact (congrArg (fun y ↦ e₃ (e₂ y)) h₁).trans ((congrArg e₃ (hc₂ x)).trans
    (DFunLike.congr_fun (presentationRingEquivOfEq_coe_comp_toCompletionLoc
      P₁ _ hpl' U s' _ hdenU T' s' _ hden' hU) _))

variable (h : spaTilt (p := p) P ⁻¹' (Subtype.val ⁻¹' rationalSubset (P.tilt (p := p)).plus T' s') =
    Subtype.val ⁻¹' rationalSubset P.plus T s)

/-- **The tilt of a rational localization** of a perfectoid Tate ring `B` (Scholze, *Étale
cohomology of diamonds*, Theorem 3.18): if `R(T / s)` is the preimage of `R(T' / s')` under the
tilting map, then the tilt of `B⟨T / s⟩` is `B♭⟨T' / s'⟩`. The ring `B⟨T / s⟩` is perfectoid by
`TauCeti.Huber.PairOfDefinition.isPerfectoidTateRing_completion_locTopology`, so the instance
hypotheses on it hold for every presentation. -/
noncomputable def ratLocTiltEquiv :
    uniformTilt p (ratLoc P₀ T s hden) ≃+* ratLoc P₁ T' s' hden' :=
  (exists_ringEquiv_uniformTilt_ratLoc P P₀ T s hden P₁ T' s' hden' h).choose

/-- The isomorphism `ratLocTiltEquiv` is a homeomorphism. -/
theorem isHomeomorph_ratLocTiltEquiv :
    IsHomeomorph (ratLocTiltEquiv P P₀ T s hden P₁ T' s' hden' h) :=
  (exists_ringEquiv_uniformTilt_ratLoc P P₀ T s hden P₁ T' s' hden' h).choose_spec.1

/-- The isomorphism `ratLocTiltEquiv` is compatible with the maps from `B♭`. -/
@[simp]
theorem ratLocTiltEquiv_map_algebraMap (x : uniformTilt p B) :
    ratLocTiltEquiv P P₀ T s hden P₁ T' s' hden' h
      (uniformTilt.map (algebraMap B _) (continuous_algebraMap_ratLoc P₀ T s hden) x) =
        algebraMap _ _ x :=
  (exists_ringEquiv_uniformTilt_ratLoc P P₀ T s hden P₁ T' s' hden' h).choose_spec.2 x

/-- The inverse of `ratLocTiltEquiv` is compatible with the maps from `B♭`. -/
@[simp]
theorem ratLocTiltEquiv_symm_algebraMap (x : uniformTilt p B) :
    (ratLocTiltEquiv P P₀ T s hden P₁ T' s' hden' h).symm (algebraMap _ _ x) =
      uniformTilt.map (algebraMap B _) (continuous_algebraMap_ratLoc P₀ T s hden) x :=
  (RingEquiv.symm_apply_eq _).mpr
    (ratLocTiltEquiv_map_algebraMap P P₀ T s hden P₁ T' s' hden' h x).symm

/-- A ring isomorphism from the tilt of `B⟨T / s⟩` to `B♭⟨T' / s'⟩` which is a homeomorphism and is
compatible with the maps from `B♭` is `ratLocTiltEquiv`. -/
theorem eq_ratLocTiltEquiv {e : uniformTilt p (ratLoc P₀ T s hden) ≃+* ratLoc P₁ T' s' hden'}
    (he : IsHomeomorph e)
    (hc : ∀ x, e (uniformTilt.map (algebraMap B _)
      (continuous_algebraMap_ratLoc P₀ T s hden) x) = algebraMap _ _ x) :
    e = ratLocTiltEquiv P P₀ T s hden P₁ T' s' hden' h :=
  ringEquiv_uniformTilt_ratLoc_ext P₀ T s hden P₁ T' s' hden' he
    (isHomeomorph_ratLocTiltEquiv P P₀ T s hden P₁ T' s' hden' h) hc
    (ratLocTiltEquiv_map_algebraMap P P₀ T s hden P₁ T' s' hden' h)

end TauCeti.PerfectoidSpace
