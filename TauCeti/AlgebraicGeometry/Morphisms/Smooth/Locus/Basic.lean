/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The smooth locus of a morphism

For a morphism `f : X ⟶ S` locally of finite presentation, Mathlib's `Scheme.Hom.smoothLocus`
is the open subscheme of points of `X` at which `f` is smooth. This file records that `f` is
smooth on its smooth locus, and that the smooth locus is preserved by base change: for every
`g : T ⟶ S`, a point of `X ×_S T` lying over the smooth locus of `f` lies in the smooth locus of
the projection `X ×_S T ⟶ T`.

Over a perfect field, a reduced scheme locally of finite type is smooth if its
automorphisms over the field act transitively on closed points. This spreads the dense
smooth locus to the whole scheme, following Andrew Yang's proof underlying Mathlib's
`AlgebraicGeometry.smooth_of_grpObj`.

Over an affine base `Spec R`, the smooth locus can also be tested directly on the
localizations of affine source charts as `R`-algebras.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra`: a
  morphism is smooth at a point exactly when its stalk map there is formally smooth.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_isSmoothAt`: the affine-base chart criterion.
* `AlgebraicGeometry.formallySmooth_stalkMap_specMap_iff`: for an `R`-algebra `A`, the stalk map of
  `Spec A ⟶ Spec R` at a prime is formally smooth exactly when `A` is smooth over `R` at it.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_specMap_algebraMap_iff`: the criterion for the
  spectrum of an `R`-algebra.
* `AlgebraicGeometry.Scheme.Hom.smooth_smoothLocus_ι_comp`: the restriction of `f` to its smooth
  locus is smooth.
* `AlgebraicGeometry.Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus`: `f` is smooth on an open `U`
  exactly when `U` lies in the smooth locus of `f`.
* `TauCeti.AlgebraicGeometry.smooth_smoothLocus_over`: the same for the smooth locus of a
  scheme over `S`, regarded as a scheme over `S`.
* `AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd`: the preimage
  of the smooth locus of `f` in `X ×_S T` lies in the smooth locus of `X ×_S T ⟶ T`.
* `AlgebraicGeometry.Scheme.Hom.smoothLocus_inf_preimage_smoothLocus_le_smoothLocus_comp`: `p ≫ f`
  is smooth at the smooth points of `p` that map to smooth points of `f`.
* `AlgebraicGeometry.Scheme.Hom.smoothLocus_comp_le_smoothLocus_of_formallyUnramified`: for `b`
  formally unramified and `f ≫ b` locally of finite presentation, `f` is smooth at the smooth
  points of `f ≫ b`.
* `AlgebraicGeometry.Scheme.Hom.smoothLocus_comp_of_etale`: for `b` étale, `f ≫ b` and `f` have the
  same smooth locus.
* `AlgebraicGeometry.Scheme.Hom.smooth_of_closedPoints_subset_smoothLocus`: on a Jacobson scheme,
  a morphism locally of finite presentation that is smooth at every closed point is smooth.
* `AlgebraicGeometry.Scheme.Hom.smooth_of_transitive_on_closedPoints`: a reduced scheme
  locally of finite type over a perfect field is smooth if its automorphisms over the field
  act transitively on closed points.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S T : Scheme.{u}}

/-- A morphism locally of finite presentation is smooth on its smooth locus. -/
instance smooth_smoothLocus_ι_comp (f : X ⟶ S) [LocallyOfFinitePresentation f] :
    Smooth (f.smoothLocus.ι ≫ f) := by
  rw [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq, Scheme.Opens.ι_preimage_self]

/-- A morphism `f` locally of finite presentation is smooth on an open `U` exactly when `U` lies in
the smooth locus of `f`. -/
theorem smooth_ι_comp_iff_le_smoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (U : X.Opens) : Smooth (U.ι ≫ f) ↔ U ≤ f.smoothLocus := by
  rw [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq, ← top_le_iff]
  exact ⟨fun h x hx ↦ h (Set.mem_univ (⟨x, hx⟩ : U)), fun h x _ ↦ h x.property⟩

/-- **The smooth locus is stable under base change.** For `f : X ⟶ S` locally of finite
presentation and `g : T ⟶ S`, the preimage of the smooth locus of `f` under the projection
`X ×_S T ⟶ X` lies in the smooth locus of the projection `X ×_S T ⟶ T`. -/
theorem preimage_smoothLocus_le_smoothLocus_pullback_snd (f : X ⟶ S) (g : T ⟶ S)
    [LocallyOfFinitePresentation f] :
    pullback.fst f g ⁻¹ᵁ f.smoothLocus ≤ (pullback.snd f g).smoothLocus := by
  set V := pullback.fst f g ⁻¹ᵁ f.smoothLocus
  -- `V ⟶ T` is the base change of the restriction of `f` to its smooth locus, so it is smooth.
  have h : IsPullback (pullback.fst f g ∣_ f.smoothLocus) (V.ι ≫ pullback.snd f g)
      (f.smoothLocus.ι ≫ f) g :=
    (isPullback_morphismRestrict _ _).paste_vert (IsPullback.of_hasPullback f g)
  have : Smooth (V.ι ≫ pullback.snd f g) := MorphismProperty.of_isPullback h inferInstance
  intro x hx
  have : (⟨x, hx⟩ : V) ∈ (V.ι ≫ pullback.snd f g).smoothLocus :=
    (smoothLocus_eq_top (V.ι ≫ pullback.snd f g)).ge trivial
  rwa [← preimage_smoothLocus_eq] at this

/-- For `p` and `f` locally of finite presentation, the composite `p ≫ f` is smooth at every smooth
point of `p` whose image under `p` is a smooth point of `f`. -/
theorem smoothLocus_inf_preimage_smoothLocus_le_smoothLocus_comp (p : X ⟶ S) (f : S ⟶ T)
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation f] :
    p.smoothLocus ⊓ p ⁻¹ᵁ f.smoothLocus ≤ (p ≫ f).smoothLocus := by
  rintro x ⟨hp, hf⟩
  have h := (mem_smoothLocus.mp hf).comp (mem_smoothLocus.mp hp)
  rw [← CommRingCat.hom_comp, ← stalkMap_comp] at h
  -- the stalks of `T` at `(p ≫ f) x` and `f (p x)` agree definitionally, but not reducibly
  exact mem_smoothLocus.mpr h

/-- **Smoothness on a Jacobson scheme is tested at closed points.** If `X` is a Jacobson scheme
and `f : X ⟶ S` is locally of finite presentation and smooth at every closed point of `X`, then
`f` is smooth. -/
theorem smooth_of_closedPoints_subset_smoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [JacobsonSpace X] (h : closedPoints X ⊆ f.smoothLocus) : Smooth f := by
  rw [← smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro hne
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne
    f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  exact hx (h hxc)

/-- A reduced scheme locally of finite type over a perfect field is smooth if its
automorphisms over the field act transitively on closed points. Empty schemes are allowed. -/
theorem smooth_of_transitive_on_closedPoints {k : Type u} [Field k] [PerfectField k]
    (f : X ⟶ Spec (.of k)) [IsReduced X] [LocallyOfFiniteType f]
    (htrans : ∀ y ∈ closedPoints X, ∀ z ∈ closedPoints X,
      ∃ e : X ≅ X, e.hom ≫ f = f ∧ e.hom y = z) : Smooth f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine f.smooth_of_closedPoints_subset_smoothLocus fun y hyc ↦ ?_
  have : Nonempty X := ⟨y⟩
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    f.dense_smoothLocus_of_perfectField.nonempty f.smoothLocus.isOpen.isLocallyClosed
  obtain ⟨e, he, hyz⟩ := htrans y hyc z hzc
  have hz' : y ∈ e.hom ⁻¹ᵁ f.smoothLocus := by
    rw [mem_preimage, hyz]
    exact hz
  simpa only [preimage_smoothLocus_eq, he, SetLike.mem_coe] using hz'

/-- A morphism `f` locally of finite presentation is smooth at `x` exactly when the stalk map at
`x`, as an algebra, is formally smooth. -/
theorem mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {x : X} :
    letI := (f.stalkMap x).hom.toAlgebra
    x ∈ f.smoothLocus ↔ Algebra.FormallySmooth (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  rw [← RingHom.formallySmooth_algebraMap, RingHom.algebraMap_toAlgebra]
  exact f.mem_smoothLocus

/-- For `f` and `f ≫ b` locally of finite presentation and `b` formally unramified, `f` is smooth at
every smooth point of `f ≫ b`. -/
theorem smoothLocus_comp_le_smoothLocus_of_formallyUnramified (f : X ⟶ S) (b : S ⟶ T)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (f ≫ b)] [FormallyUnramified b] :
    (f ≫ b).smoothLocus ≤ f.smoothLocus := by
  intro x hx
  have h : ((f.stalkMap x).hom.comp (b.stalkMap (f x)).hom).FormallySmooth := by
    rw [← CommRingCat.hom_comp, ← stalkMap_comp]
    -- the stalks of `T` at `(f ≫ b) x` and `b (f x)` agree definitionally, but not reducibly
    exact mem_smoothLocus.mp hx
  have hb := FormallyUnramified.stalkMap b (f x)
  algebraize [(b.stalkMap (f x)).hom, (f.stalkMap x).hom,
    (f.stalkMap x).hom.comp (b.stalkMap (f x)).hom]
  apply f.mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra.mpr
  exact .of_restrictScalars (T.presheaf.stalk (b (f x))) _ _

/-- For `f` locally of finite presentation and `b` étale, the composite `f ≫ b` is smooth at the
same points as `f`. -/
theorem smoothLocus_comp_of_etale (f : X ⟶ S) (b : S ⟶ T) [LocallyOfFinitePresentation f]
    [Etale b] : (f ≫ b).smoothLocus = f.smoothLocus := by
  refine le_antisymm (f.smoothLocus_comp_le_smoothLocus_of_formallyUnramified b) ?_
  simpa only [b.smoothLocus_eq_top, preimage_top, inf_top_eq] using
    f.smoothLocus_inf_preimage_smoothLocus_le_smoothLocus_comp b

/-- Over an affine base, membership in the smooth locus is smoothness of the local algebra
of any affine source neighbourhood, with scalars restricted along `R ≅ Γ(Spec R, ⊤)`. -/
theorem mem_smoothLocus_iff_isSmoothAt {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation f]
    {U : X.affineOpens} {x : X} (hx : x ∈ U.val) :
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U.val le_top).hom.toAlgebra
    x ∈ f.smoothLocus ↔ Algebra.IsSmoothAt R (U.property.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let φ := f.appLE ⊤ U.val le_top
  let ψ := (Scheme.ΓSpecIso (.of R)).inv ≫ φ
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  let q := (U.property.primeIdealOf ⟨x, hx⟩).asIdeal
  let A := Localization.AtPrime q
  rw [mem_smoothLocus, formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) U.val U.property le_top
      hx]
  have h := RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (Scheme.ΓSpecIso (.of R)).inv (φ ≫ CommRingCat.ofHom (algebraMap Γ(X, U) A))
  simp only [Algebra.smoothLocus, Set.mem_ofPred_eq, Algebra.IsSmoothAt]
  rw [← RingHom.formallySmooth_algebraMap, ← RingHom.formallySmooth_algebraMap]
  have hφ : (algebraMap Γ(X, U) A).comp φ.hom =
      algebraMap Γ(Spec (.of R), ⊤) A :=
    (IsScalarTower.algebraMap_eq Γ(Spec (.of R), ⊤) Γ(X, U) A).symm
  have hψ : (algebraMap Γ(X, U) A).comp
      (φ.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) = algebraMap R A :=
    (IsScalarTower.algebraMap_eq R Γ(X, U) A).symm
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h
  rw [RingHom.comp_assoc, hψ, hφ] at h
  exact h.symm

/-- The stalk map of `Spec A ⟶ Spec R` at a prime of the `R`-algebra `A` is formally smooth exactly
when `A` is smooth over `R` at that prime. The proof follows Christian Merten's proof of Mathlib's
`AlgebraicGeometry.formallySmooth_stalkMap_iff`, the criterion for affine opens. -/
theorem _root_.AlgebraicGeometry.formallySmooth_stalkMap_specMap_iff {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (x : PrimeSpectrum A) :
    ((Spec.algebraMap R A).stalkMap x).hom.FormallySmooth ↔ Algebra.IsSmoothAt R x.asIdeal := by
  refine (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R A)) x)).trans ?_
  let p := (x.comap (algebraMap R A)).asIdeal
  have : x.asIdeal.LiesOver p := ⟨PrimeSpectrum.comap_asIdeal _ x⟩
  let := Localization.AtPrime.algebraOfLiesOver p x.asIdeal
  trans Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime x.asIdeal)
  · rw [← RingHom.formallySmooth_algebraMap, Localization.AtPrime.algebraMap_eq p x.asIdeal]
    simp only [CommRingCat.hom_ofHom, p]
  · have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime p) p.primeCompl
    exact (Algebra.FormallySmooth.iff_restrictScalars (R := R)).symm

/-- For an `R`-algebra `A` with `Spec A ⟶ Spec R` locally of finite presentation, a prime of `A`
belongs to the smooth locus of `Spec A ⟶ Spec R` exactly when `A` is smooth over `R` at it. -/
theorem mem_smoothLocus_specMap_algebraMap_iff (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [LocallyOfFinitePresentation (Spec.algebraMap R A)] (x : Spec (.of A)) :
    haveI := PrimeSpectrum.isPrime x
    x ∈ (Spec.algebraMap R A).smoothLocus ↔ Algebra.IsSmoothAt R x.asIdeal :=
  mem_smoothLocus.trans (formallySmooth_stalkMap_specMap_iff x)

/-- A base open supports a smooth restriction precisely when its full preimage
is contained in the smooth locus. -/
theorem smooth_restrict_iff_preimage_le_smoothLocus (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (U : S.Opens) :
    Smooth (f ∣_ U) ↔ f ⁻¹ᵁ U ≤ f.smoothLocus := by
  rw [← MorphismProperty.postcomp_iff (show MorphismProperty Scheme from @Smooth)
    (W' := @IsOpenImmersion) (f ∣_ U) U.ι
    inferInstance, morphismRestrict_ι, smooth_ι_comp_iff_le_smoothLocus]

end AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- A morphism locally of finite presentation over `S` is smooth over `S` on its smooth locus,
with the smooth locus regarded as a scheme over `S`. -/
instance smooth_smoothLocus_over {X S : Scheme.{u}} [X.Over S]
    [LocallyOfFinitePresentation (X ↘ S)] : Smooth ((X ↘ S).smoothLocus.toScheme ↘ S) :=
  (X ↘ S).smooth_smoothLocus_ι_comp

end TauCeti.AlgebraicGeometry
