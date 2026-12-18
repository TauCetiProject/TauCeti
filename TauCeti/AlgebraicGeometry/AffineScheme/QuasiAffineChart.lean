/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.SubalgebraOpenImmersion
import TauCeti.RingTheory.Localization.Tower

/-!
# Affine charts through quasi-affine opens of finite type

Let `ι : W ⟶ U` be an open of an affine scheme `U` and `p : W ⟶ W'` a morphism to a
quasi-affine scheme of finite type over `ℤ`, such that `W'` is covered by basic opens whose
pullbacks to `W` are basic opens of `U` contained in `W`. Then `W'` is an open subscheme of
`Spec A` for a ring `A` of finite type over `ℤ`, and `U` maps to `Spec A` with `W` the inverse
image of `W'` (`AlgebraicGeometry.Scheme.Hom.exists_isPullback_isOpenImmersion_of_isQuasiAffine`).

The ring is a finitely generated subring of the fibre product `Γ(U) ×_{Γ(W)} Γ(W')`: `W'` is open
in the spectrum of this fibre product by the cartesian-square criterion
`CategoryTheory.IsPullback.isOpenImmersion_ι_comp_SpecMap` (Stacks, Lemma 32.5.2 (01Z9)), and
it stays open in the spectrum of a finitely generated subring by
`AlgebraicGeometry.Scheme.Opens.exists_finset_isOpenImmersion_ι_comp_SpecMap_val` (Stacks,
Lemma 32.5.1 (01Z7)). Gluing `Spec A` to a scheme containing `W'` as an open along `W'` is how an
affine open is added in absolute Noetherian approximation.

## Main results

* `AlgebraicGeometry.Scheme.Hom.bijective_awayMap_appTop_of_basicOpen_le`: for an open `W` of an
  affine scheme `U` and a basic open `D(b) ⊆ W`, restriction `Γ(U) → Γ(W)` becomes bijective after
  inverting `b`.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_isOpenImmersion_of_isQuasiAffine`: the affine
  chart `Spec A` of finite type over `ℤ` containing `W'` as an open, with `W = U ×_{Spec A} W'`.

## References

* The Stacks Project, proof of Lemma 32.5.3 (Tag 07RN).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {W U : Scheme.{u}} [IsAffine U] (ι : W ⟶ U) [IsOpenImmersion ι]

/-- Let `ι : W ⟶ U` be a quasi-compact open of an affine scheme and `D(b) ⊆ U` a basic open
contained in `W`. Then restriction of functions `Γ(U) → Γ(W)` becomes bijective after inverting
`b`: both sides are the functions on `D(b)`. -/
lemma Scheme.Hom.bijective_awayMap_appTop_of_basicOpen_le [CompactSpace W] (b : Γ(U, ⊤))
    (hb : U.basicOpen b ≤ ι.opensRange) :
    Function.Bijective (Localization.awayMap ι.appTop.hom b) := by
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated ι
  let L := Γ(W, W.basicOpen (ι.appTop b))
  let : Algebra Γ(W, ⊤) L := (W.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away (ι.appTop b) L :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ _
  let : Algebra Γ(U, ⊤) L := ((algebraMap Γ(W, ⊤) L).comp ι.appTop.hom).toAlgebra
  refine (IsLocalization.Away.bijective_awayMap_iff (L := L) ι.appTop.hom b rfl).mpr ?_
  have hpre : ι ⁻¹ᵁ U.basicOpen b = W.basicOpen (ι.appTop b) := Scheme.preimage_basicOpen_top ι b
  have : IsIso (ι.app (U.basicOpen b)) := ι.isIso_app _ hb
  let e : Γ(U, U.basicOpen b) ≅ L :=
    asIso (ι.app (U.basicOpen b)) ≪≫ W.presheaf.mapIso (eqToIso hpre.symm).op
  let : Algebra Γ(U, ⊤) Γ(U, U.basicOpen b) :=
    (U.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away b Γ(U, U.basicOpen b) :=
    (isAffineOpen_top U).isLocalization_basicOpen b
  refine IsLocalization.isLocalization_of_algEquiv (.powers b)
    (AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv fun x ↦ ?_)
  change (W.presheaf.map (eqToHom hpre.symm).op) (ι.app (U.basicOpen b)
    (U.presheaf.map (homOfLE le_top).op x)) = W.presheaf.map (homOfLE le_top).op (ι.appTop x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ι.naturality_assoc, ← Functor.map_comp]
  rfl


variable {W' : Scheme.{u}}

/-- If the basic opens `D(c l)` of a quasi-compact `W'` cover it and pull back along `p` to the
basic opens `D(b l) ⊆ W` of `U`, then `W` is quasi-compact. -/
private theorem compactSpace_of_iSup_basicOpen_eq_top (p : W ⟶ W') [CompactSpace W']
    {κ : Type*} (b : κ → Γ(U, ⊤)) (c : κ → Γ(W', ⊤))
    (hbc : ∀ l, ι.appTop (b l) = p.appTop (c l))
    (hb : ∀ l, U.basicOpen (b l) ≤ ι.opensRange)
    (hc : ⨆ l, W'.basicOpen (c l) = ⊤) : CompactSpace W := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun l ↦ (W'.basicOpen (c l) : Set W'))
    (fun l ↦ (W'.basicOpen (c l)).isOpen) fun w _ ↦ by
      simpa using (TopologicalSpace.Opens.mem_iSup.mp (hc.ge (Set.mem_univ w) : w ∈ _))
  -- `W` is the union of the `ι⁻¹ D(b l) ≅ D(b l)` for `l ∈ t`, which are quasi-compact.
  refine ⟨?_⟩
  convert t.isCompact_biUnion (f := fun l ↦ ι ⁻¹' (U.basicOpen (b l) : Set U))
    fun l _ ↦ (ι.isOpenEmbedding.isInducing.isCompact_preimage_iff (hb l)).mpr
      ((isAffineOpen_top U).basicOpen (b l)).isCompact
  refine (Set.eq_univ_of_forall fun w ↦ ?_).symm
  obtain ⟨l, hl, hwl⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (p w)))
  refine Set.mem_iUnion₂.mpr ⟨l, hl, ?_⟩
  have : w ∈ W.basicOpen (p.appTop (c l)) := by rwa [← Scheme.preimage_basicOpen_top]
  rwa [← hbc, ← Scheme.preimage_basicOpen_top] at this

/-- Let `ι : W ⟶ U` be an open immersion into an affine scheme and `p : W ⟶ W'` a morphism to a
quasi-affine scheme, and let `B'` be the fibre product `Γ(U) ×_{Γ(W)} Γ(W')`. If `W'` is covered by
basic opens `D(c l)` whose pullbacks to `W` are the basic opens `D(b l) ⊆ W` of `U`, then
`W' ⟶ Spec Γ(W') ⟶ Spec B'` is an open immersion, and the inverse image of its image under
`U ⟶ Spec Γ(U) ⟶ Spec B'` is `W`. -/
private theorem isOpenImmersion_and_preimage_opensRange (p : W ⟶ W')
    [W'.IsQuasiAffine] {κ : Type*} (b : κ → Γ(U, ⊤)) (c : κ → Γ(W', ⊤))
    (hbc : ∀ l, ι.appTop (b l) = p.appTop (c l))
    (hb : ∀ l, U.basicOpen (b l) ≤ ι.opensRange)
    (hc : ⨆ l, W'.basicOpen (c l) = ⊤) :
    ∃ _ : IsOpenImmersion (W'.toSpecΓ ≫ Spec.map (pullback.snd ι.appTop p.appTop)),
      (U.toSpecΓ ≫ Spec.map (pullback.fst ι.appTop p.appTop)) ⁻¹ᵁ
        (W'.toSpecΓ ≫ Spec.map (pullback.snd ι.appTop p.appTop)).opensRange = ι.opensRange := by
  have := compactSpace_of_iSup_basicOpen_eq_top ι p b c hbc hb hc
  have hsq := IsPullback.of_hasPullback ι.appTop p.appTop
  choose a hafst hasnd using fun l ↦
    Types.exists_of_isPullback (hsq.map (CategoryTheory.forget CommRingCat)) (b l) (c l) (hbc l)
  have hW (w : W') : ∃ l, W'.toSpecΓ w ∈ PrimeSpectrum.basicOpen (c l) := by
    have hw : w ∈ ⨆ l, W'.basicOpen (c l) := by rw [hc]; trivial
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
    rw [← W'.toSpecΓ_preimage_basicOpen] at hl
    exact ⟨l, hl⟩
  -- `W'` is open in `Spec B'`, by the cartesian square of rings.
  have hO := hsq.isOpenImmersion_ι_comp_SpecMap b c hbc W'.toSpecΓ.opensRange
    (fun _ ⟨w, hw⟩ ↦ hw ▸ TopologicalSpace.Opens.mem_iSup.mpr (hW w)) fun l ↦
      (isIso_SpecMap_morphismRestrict_basicOpen_iff _ _).mpr
        (ι.bijective_awayMap_appTop_of_basicOpen_le (b l) (hb l))
  have : IsOpenImmersion (W'.toSpecΓ ≫ Spec.map (pullback.snd ι.appTop p.appTop)) := by
    rw [← W'.toSpecΓ.isoOpensRange_hom_ι, Category.assoc]
    infer_instance
  refine ⟨this, TopologicalSpace.Opens.ext (Set.ext fun x ↦ ⟨fun ⟨w', hw'⟩ ↦ ?_, ?_⟩)⟩
  · -- If `x` lands in the image of `w' ∈ D(c l)`, it lands in `D(a l)` for `a l ∈ B'` lifting
    -- `(b l, c l)`, so `x ∈ D(b l) ⊆ W`.
    obtain ⟨l, hl⟩ := hW w'
    have h₁ : (W'.toSpecΓ ≫ Spec.map (pullback.snd ι.appTop p.appTop)) w' ∈
        PrimeSpectrum.basicOpen (a l) := by
      rw [← hasnd l] at hl
      exact hl
    rw [hw'] at h₁
    have h₂ : x ∈ U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (pullback.fst ι.appTop p.appTop (a l)) :=
      h₁
    rw [show pullback.fst ι.appTop p.appTop (a l) = b l from hafst l,
      U.toSpecΓ_preimage_basicOpen] at h₂
    exact hb l h₂
  · rintro ⟨w, rfl⟩
    refine ⟨p w, ?_⟩
    simp only [← Scheme.Hom.comp_apply, ← Category.assoc]
    simp only [Category.assoc, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, hsq.w]

/-- **Attaching an affine chart to a quasi-affine scheme of finite type over `ℤ`.** Let
`ι : W ⟶ U` be an open of an affine scheme and `p : W ⟶ W'` a morphism to a
quasi-affine scheme of finite type over `ℤ`. Suppose `W'` is covered by basic opens `D(c l)` whose
pullbacks to `W` are basic opens `D(b l) ⊆ W` of `U`. Then there is a ring `A` of finite type over
`ℤ`, an open immersion `e : W' ⟶ Spec A` and a morphism `φ : U ⟶ Spec A` such that `W` is the
inverse image of `W'` under `φ`, the square being cartesian. Gluing `W'` along `e` therefore
extends any scheme containing `W'` as an open by `Spec A`, compatibly with `U`.
Stacks, proof of Lemma 32.5.3 (07RN). -/
@[stacks 07RN "The affine chart in the proof."]
theorem Scheme.Hom.exists_isPullback_isOpenImmersion_of_isQuasiAffine (p : W ⟶ W')
    [W'.IsQuasiAffine] [LocallyOfFiniteType (terminal.from W')]
    {κ : Type*} (b : κ → Γ(U, ⊤)) (c : κ → Γ(W', ⊤))
    (hbc : ∀ l, ι.appTop (b l) = p.appTop (c l))
    (hb : ∀ l, U.basicOpen (b l) ≤ ι.opensRange)
    (hc : ⨆ l, W'.basicOpen (c l) = ⊤) :
    ∃ (A : CommRingCat.{u}) (e : W' ⟶ Spec A) (φ : U ⟶ Spec A),
      LocallyOfFiniteType (terminal.from (Spec A)) ∧ IsOpenImmersion e ∧ IsPullback ι p φ e := by
  classical
  -- `W'` is an open `O'` of `Spec B'`, for `B' = Γ(U) ×_{Γ(W)} Γ(W')`.
  let B' : CommRingCat.{u} := pullback ι.appTop p.appTop
  obtain ⟨_, hpre⟩ := isOpenImmersion_and_preimage_opensRange ι p b c hbc hb hc
  let e₀ : W' ⟶ Spec B' := W'.toSpecΓ ≫ Spec.map (pullback.snd ι.appTop p.appTop)
  let O' : (Spec B').Opens := e₀.opensRange
  -- `O'` is quasi-compact and of finite type over `ℤ`, so it stays open in `Spec A` for a
  -- finitely generated subring `A ⊆ B'`.
  let : Algebra (ULift.{u} ℤ) B' := ULift.algebra' ℤ B'
  have : IsIso (terminal.from (Spec (.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have : LocallyOfFiniteType
      (O'.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) B'))) := by
    rw [specULiftZIsTerminal.hom_ext (O'.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap _ B')))
      (e₀.isoOpensRange.inv ≫ terminal.from W' ≫ inv (terminal.from _))]
    infer_instance
  obtain ⟨s, hs⟩ := Scheme.Opens.exists_finset_isOpenImmersion_ι_comp_SpecMap_val
    (k := ULift.{u} ℤ) (R := B') O' (isCompact_range e₀.continuous)
  let A : Subalgebra (ULift.{u} ℤ) B' := Algebra.adjoin (ULift.{u} ℤ) (s : Set B')
  obtain ⟨hAopen, hApre⟩ := hs A Algebra.subset_adjoin
  let incl : CommRingCat.of A ⟶ B' := CommRingCat.ofHom (A.val : A →+* B')
  let φ : U ⟶ Spec (.of A) :=
    U.toSpecΓ ≫ Spec.map (pullback.fst ι.appTop p.appTop) ≫ Spec.map incl
  have hcomm : ι ≫ φ = p ≫ e₀.isoOpensRange.hom ≫ O'.ι ≫ Spec.map incl := by
    simp only [φ, e₀, O', Scheme.Hom.isoOpensRange_hom_ι_assoc, Scheme.toSpecΓ_naturality_assoc,
      ← Spec.map_comp, pullback.condition, Category.assoc]
  refine ⟨.of A, _, φ, ?_, inferInstanceAs (IsOpenImmersion (_ ≫ O'.ι ≫ _)),
    (IsOpenImmersion.isPullback p ι _ φ hcomm ?_).flip⟩
  · have : Algebra.FiniteType (ULift.{u} ℤ) A :=
      (Subalgebra.fg_iff_finiteType A).mp (Subalgebra.fg_adjoin_finset s)
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) A))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr this)
    rw [terminal.hom_ext (terminal.from (Spec (.of A)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) A)) ≫ terminal.from _)]
    infer_instance
  · -- The inverse image of `W'` in `Spec B'` is `O'`, whose inverse image in `U` is `W`.
    rw [← hpre, Scheme.Hom.opensRange_comp_of_isIso]
    refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
    -- Both sides are membership of the image of `x` in `Spec B'`, in `Spec A` and in `B'`.
    change φ x ∈ Set.range (O'.ι ≫ Spec.map incl) ↔ _ ∈ (O' : Set (Spec B'))
    rw [← hApre]
    rfl

end AlgebraicGeometry
