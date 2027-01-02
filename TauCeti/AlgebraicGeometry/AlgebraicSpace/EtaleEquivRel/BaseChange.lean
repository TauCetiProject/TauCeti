/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Base change and open restriction of étale equivalence relations

Let `s, t : R ⟶ U` be an étale equivalence relation on a scheme `U` over `T`, so that
`s ≫ h = t ≫ h` for the structure morphism `h : U ⟶ T`.

* For `φ : T' ⟶ T` the base change `R ×[T] T' ⇉ U ×[T] T'` is an étale equivalence relation
  (`TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.baseChange`), and the morphism to the fibre
  product given by its two projections is the base change of `(t, s) : R ⟶ U ×[T] U`
  (`TauCeti.AlgebraicGeometry.Spaces.isPullback_lift_baseChange`).
* For an open subscheme `V` of `U`, the restriction `R ×_{U × U} (V × V)` of `R` to `V` is the open
  subscheme `s⁻¹ V ⊓ t⁻¹ V` of `R` (`TauCeti.AlgebraicGeometry.Spaces.opensIsoRestrictRel`). With
  the restrictions of `s` and `t` it is an étale equivalence relation on `V`
  (`TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.resLE`).
* If `(t, s) : R ⟶ U ×[T] U` is universally closed, then it is a closed immersion
  (`TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.isClosedImmersion_lift`), and if moreover `V` is
  finite over `T`, then the projections of the restriction of `R` to `V` are finite
  (`TauCeti.AlgebraicGeometry.Spaces.isFinite_resLE`).

## References

* [Stacks Project, Definition 39.3.3](https://stacks.math.columbia.edu/tag/02V9)
* [Stacks Project, Lemma 40.13.2](https://stacks.math.columbia.edu/tag/03X5), whose proof uses the
  last point.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry TauCeti.CategoryTheory

universe u

variable {R U T T' : Scheme.{u}} {s t : R ⟶ U}

/-! ### Base change -/

section BaseChange

variable (h : U ⟶ T) (w : s ≫ h = t ≫ h) (φ : T' ⟶ T)

/-- Let `s, t : R ⟶ U` be morphisms of schemes over `T`. For `φ : T' ⟶ T`, the morphism
`(t', s') : R ×[T] T' ⟶ (U ×[T] T') ×[T'] (U ×[T] T')` given by the base changes of `t` and `s` is
the base change of `(t, s) : R ⟶ U ×[T] U`. -/
theorem isPullback_lift_baseChange :
    IsPullback (pullback.fst (s ≫ h) φ)
      (pullback.lift (pullback.map (s ≫ h) φ h φ t (𝟙 T') (𝟙 T) (by simp [w]) (by simp))
        (pullback.map (s ≫ h) φ h φ s (𝟙 T') (𝟙 T) (by simp) (by simp)) (by simp))
      (pullback.lift t s w.symm)
      (pullback.map (pullback.snd h φ) (pullback.snd h φ) h h (pullback.fst h φ) (pullback.fst h φ)
        φ pullback.condition.symm pullback.condition.symm) := by
  have H := IsPullback.of_hasPullback h φ
  -- `(U ×[T] T') ×[T'] (U ×[T] T')` is the base change of `U ×[T] U`, over `U` and over `T`.
  have h₁ : IsPullback (pullback.map (pullback.snd h φ) (pullback.snd h φ) h h (pullback.fst h φ)
      (pullback.fst h φ) φ pullback.condition.symm pullback.condition.symm)
      (pullback.fst _ _) (pullback.fst h h) (pullback.fst h φ) :=
    .of_right (by simpa [pullback.condition] using
      (IsPullback.of_hasPullback (pullback.snd h φ) (pullback.snd h φ)).flip.paste_horiz H)
      (by simp) (IsPullback.of_hasPullback h h).flip
  refine IsPullback.of_bot ?_ ?_ (h₁.paste_vert H)
  · simpa [w] using IsPullback.of_hasPullback (s ≫ h) φ
  · ext <;> simp

namespace EtaleEquivRel

/-- The base change `R ×[T] T' ⇉ U ×[T] T'` of an étale equivalence relation `s, t : R ⟶ U` of
schemes over `T` along any `φ : T' ⟶ T` is an étale equivalence relation. -/
theorem baseChange (hR : EtaleEquivRel s t) :
    EtaleEquivRel (pullback.map (s ≫ h) φ h φ s (𝟙 T') (𝟙 T) (by simp) (by simp))
      (pullback.map (s ≫ h) φ h φ t (𝟙 T') (𝟙 T) (by simp [w]) (by simp)) := by
  have := hR.isEquivalenceRelation
  have H := IsPullback.of_hasPullback h φ
  have hs : IsPullback (pullback.fst (s ≫ h) φ)
      (pullback.map (s ≫ h) φ h φ s (𝟙 T') (𝟙 T) (by simp) (by simp)) s (pullback.fst h φ) :=
    .of_bot (by simpa using IsPullback.of_hasPullback (s ≫ h) φ) (by simp) H
  have ht : IsPullback (pullback.fst (s ≫ h) φ)
      (pullback.map (s ≫ h) φ h φ t (𝟙 T') (𝟙 T) (by simp [w]) (by simp)) t (pullback.fst h φ) :=
    .of_bot (by simpa [← w] using IsPullback.of_hasPullback (s ≫ h) φ) (by simp) H
  have : JointlyMono₂ (pullback.fst h φ) (pullback.snd h φ) :=
    ⟨fun _ _ _ h₁ h₂ ↦ pullback.hom_ext h₁ h₂⟩
  exact ⟨.of_isPullback_of_jointlyMono₂ (p := pullback.snd h φ) ht hs.w (by simp),
    MorphismProperty.of_isPullback hs hR.etale_s, MorphismProperty.of_isPullback ht hR.etale_t⟩

end EtaleEquivRel

end BaseChange

/-! ### Restriction to an open subscheme -/

section Opens

variable (s t) (V : U.Opens)

/-- The restriction `R ×_{U × U} (V × V)` of `s, t : R ⟶ U` to an open subscheme `V` of `U` is the
open subscheme `s⁻¹ V ⊓ t⁻¹ V` of `R`. -/
noncomputable def opensIsoRestrictRel :
    (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V).toScheme ≅ restrictRel V.ι t s where
  hom := restrictRel.lift (t.resLE V _ inf_le_right) (s.resLE V _ inf_le_left)
    (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V).ι (by simp) (by simp)
  inv := IsOpenImmersion.lift (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V).ι (restrictRel.proj V.ι t s) <| by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · have hz := congr($(restrictRel.proj_p₂ V.ι t s) z)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hz
      exact Set.mem_preimage.mpr (hz ▸ Subtype.property _)
    · have hz := congr($(restrictRel.proj_p₁ V.ι t s) z)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hz
      exact Set.mem_preimage.mpr (hz ▸ Subtype.property _)
  hom_inv_id := by simp [← cancel_mono (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V).ι]
  inv_hom_id := by
    refine restrictRel.hom_ext ?_ ?_ ?_
    · simp [← cancel_mono V.ι]
    · simp [← cancel_mono V.ι]
    · simp

@[reassoc (attr := simp)]
theorem opensIsoRestrictRel_hom_fst :
    (opensIsoRestrictRel s t V).hom ≫ restrictRel.fst V.ι t s = t.resLE V _ inf_le_right := by
  simp [opensIsoRestrictRel]

@[reassoc (attr := simp)]
theorem opensIsoRestrictRel_hom_snd :
    (opensIsoRestrictRel s t V).hom ≫ restrictRel.snd V.ι t s = s.resLE V _ inf_le_left := by
  simp [opensIsoRestrictRel]

@[reassoc (attr := simp)]
theorem opensIsoRestrictRel_hom_proj :
    (opensIsoRestrictRel s t V).hom ≫ restrictRel.proj V.ι t s = (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V).ι := by
  simp [opensIsoRestrictRel]

variable {s t}

/-- The restriction of an étale equivalence relation `s, t : R ⟶ U` to an open subscheme `V` of `U`,
with total space the open subscheme `s⁻¹ V ⊓ t⁻¹ V` of `R`, is an étale equivalence relation. -/
theorem EtaleEquivRel.resLE (hR : EtaleEquivRel s t) :
    EtaleEquivRel (s.resLE V (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V) inf_le_left)
      (t.resLE V (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V) inf_le_right) := by
  have h := hR.restrict V.ι
  have := h.isEquivalenceRelation
  have := h.etale_s
  have := h.etale_t
  have hw₁ := opensIsoRestrictRel_hom_fst s t V
  have hw₂ := opensIsoRestrictRel_hom_snd s t V
  refine ⟨.of_isPullback_of_mono (s := restrictRel.fst V.ι t s) (t := restrictRel.snd V.ι t s)
    (i := 𝟙 _) (j := (opensIsoRestrictRel s t V).hom) (.of_horiz_isIso ⟨by simp⟩) (by simp), ?_, ?_⟩
  · rw [← hw₂]
    infer_instance
  · rw [← hw₁]
    infer_instance

/-- Let `s, t : R ⟶ U` be an étale equivalence relation over `T`, that is, `s ≫ h = t ≫ h` for
`h : U ⟶ T`. If `(t, s) : R ⟶ U ×[T] U` is universally closed, then it is a closed immersion, being
a proper monomorphism. -/
theorem EtaleEquivRel.isClosedImmersion_lift (hR : EtaleEquivRel s t) (h : U ⟶ T)
    (w : s ≫ h = t ≫ h) [UniversallyClosed (pullback.lift t s w.symm)] :
    IsClosedImmersion (pullback.lift t s w.symm) := by
  have := hR.etale_t
  have : Mono (pullback.lift t s w.symm) :=
    ⟨fun a b hab ↦ hR.hom_ext (by simpa using hab =≫ pullback.fst h h)
      (by simpa using hab =≫ pullback.snd h h)⟩
  have : LocallyOfFiniteType (pullback.lift t s w.symm ≫ pullback.fst h h) := by
    rw [pullback.lift_fst]
    infer_instance
  have := locallyOfFiniteType_of_comp (pullback.lift t s w.symm) (pullback.fst h h)
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨{}, inferInstance⟩

/-- Let `s, t : R ⟶ U` be morphisms of schemes over `T` such that `(t, s) : R ⟶ U ×[T] U` is finite,
and let `V` be an open subscheme of `U` which is finite over `T`. Then the restrictions
`s⁻¹ V ⊓ t⁻¹ V ⟶ V` of `s` and `t` are finite. -/
theorem isFinite_resLE (h : U ⟶ T) (w : s ≫ h = t ≫ h) [IsFinite (pullback.lift t s w.symm)]
    [IsFinite (V.ι ≫ h)] :
    IsFinite (s.resLE V (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V) inf_le_left) ∧
      IsFinite (t.resLE V (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V) inf_le_right) := by
  -- `(t, s)` restricts to a finite morphism from `s⁻¹ V ⊓ t⁻¹ V` to the open subscheme `O` of pairs
  -- of points of `V`, which is `V ×[T] V` and hence finite over `V`.
  let j := pullback.lift t s w.symm
  let O : (pullback h h).Opens := pullback.fst h h ⁻¹ᵁ V ⊓ pullback.snd h h ⁻¹ᵁ V
  have hO : s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V = j ⁻¹ᵁ O := by
    simp only [O, j, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, pullback.lift_fst,
      pullback.lift_snd, inf_comm]
  have hj : IsFinite (j.resLE O (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V) hO.le) := by
    rw [Scheme.Hom.resLE_congr j hO.le rfl hO @IsFinite, Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have hT : V ≤ h ⁻¹ᵁ ⊤ := h.preimage_top.symm ▸ le_top
  have hV : IsFinite (h.resLE ⊤ V hT) := by
    have : IsFinite (h.resLE ⊤ V hT ≫ (⊤ : T.Opens).ι) := by
      rwa [Scheme.Hom.resLE_comp_ι]
    exact .of_comp _ (⊤ : T.Opens).ι
  have H := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback h h) (US := ⊤) (UT := V)
    (UX := V) hT hT (UY := O) rfl
  have h₁ : IsFinite ((pullback.fst h h).resLE V O inf_le_left) :=
    MorphismProperty.of_isPullback H.flip hV
  have h₂ : IsFinite ((pullback.snd h h).resLE V O inf_le_right) :=
    MorphismProperty.of_isPullback H hV
  constructor
  · have hs : s.resLE V (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V) inf_le_left =
        j.resLE O _ hO.le ≫ (pullback.snd h h).resLE V O inf_le_right := by
      simp [← cancel_mono V.ι, j]
    rw [hs]
    infer_instance
  · have ht : t.resLE V (s ⁻¹ᵁ V ⊓ t ⁻¹ᵁ V) inf_le_right =
        j.resLE O _ hO.le ≫ (pullback.fst h h).resLE V O inf_le_left := by
      simp [← cancel_mono V.ι, j]
    rw [ht]
    infer_instance

end Opens

end TauCeti.AlgebraicGeometry.Spaces
