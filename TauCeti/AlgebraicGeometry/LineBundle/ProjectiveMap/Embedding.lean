/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Immersion
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.AffineGenerators
public import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# Projective immersions from affine nonvanishing covers

On a scheme locally of finite type over a ring, a finite affine cover by nonvanishing loci of
sections of a line bundle gives a projective immersion after taking a common positive tensor power
and adding affine algebra generators.
For a proper scheme, an arbitrary affine nonvanishing cover proves projectivity.

## Main results

* `exists_isImmersion_of_isAffineOpen`: on a scheme locally of finite type over a ring, a finite
  affine nonvanishing cover produces an immersion into polynomial projective space using sections
  of one positive tensor power.
* `isProjectiveOver_of_isAffineOpen`: a proper scheme with an arbitrary affine nonvanishing cover
  is projective over its base ring.
* `AlgebraicGeometry.Scheme.isProjectiveOver_of_isAffine`: an affine scheme proper over a ring is
  projective over it, using the nowhere vanishing section of the trivial line bundle.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 7.2 and the proof of
  Proposition 7.6.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The powered original sections augmented by prescribed global extensions. -/
def augmentedTensorPowSections {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type u}
    (s : I → Γ(L.obj, ⊤)) {K : I → Type u} (N : ℕ)
    (t : ∀ i, K i → Γ(TauCeti.tensorPow L.obj N, ⊤)) :
    (I ⊕ Σ i, K i) → Γ((L.objTensorPow N).obj, ⊤) :=
  Sum.elim (fun i ↦ Scheme.Modules.tensorPowSection (s i) N) (fun p ↦ t p.1 p.2)

/-- An original coordinate is the prescribed section raised to the chosen tensor power. -/
@[simp]
theorem augmentedTensorPowSections_inl {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type u}
    (s : I → Γ(L.obj, ⊤)) {K : I → Type u} (N : ℕ)
    (t : ∀ i, K i → Γ(TauCeti.tensorPow L.obj N, ⊤)) (i : I) :
    L.augmentedTensorPowSections s N t (Sum.inl i) =
      Scheme.Modules.tensorPowSection (s i) N := (rfl)

/-- An added coordinate is its prescribed global extension. -/
@[simp]
theorem augmentedTensorPowSections_inr {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type u}
    (s : I → Γ(L.obj, ⊤)) {K : I → Type u} (N : ℕ)
    (t : ∀ i, K i → Γ(TauCeti.tensorPow L.obj N, ⊤)) (i : I) (k : K i) :
    L.augmentedTensorPowSections s N t (Sum.inr ⟨i, k⟩) = t i k := (rfl)

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I R : Type u} [CommRing R]
  [Finite I] (s : I → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))

omit [Finite I] in
/-- Let the nonvanishing loci of the original sections be affine and cover `X`. Extending algebra
generators of these loci in one positive tensor degree makes the map defined by the powered original
sections and those extensions an immersion over the coefficient ring. -/
theorem exists_isImmersion_of_tensorPow_extensions
    (ha : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    {K : I → Type u}
    (f : ∀ i, K i → Γ(X, L.obj.nonvanishingLocus (s i)))
    (hf : ∀ i, Function.Surjective (MvPolynomial.eval₂Hom
      ((X.presheaf.map (homOfLE le_top).op).hom.comp c) (f i)))
    {N : ℕ} (hN : 0 < N) (t : ∀ i, K i → Γ(TauCeti.tensorPow L.obj N, ⊤))
    (ht : L.IsTensorPowExtension s f N t) :
    ∃ (hu : ⨆ j, (L.objTensorPow N).obj.nonvanishingLocus
        (L.augmentedTensorPowSections s N t j) = ⊤),
      IsImmersion ((L.objTensorPow N).projectiveMap
        (L.augmentedTensorPowSections s N t) c hu) := by
  let M : InvertibleSheaf X := L.objTensorPow N
  let u : (I ⊕ Σ i, K i) → Γ(M.obj, ⊤) := L.augmentedTensorPowSections s N t
  let V (j : I ⊕ Σ i, K i) : X.Opens :=
    (L.objTensorPow N).obj.nonvanishingLocus (L.augmentedTensorPowSections s N t j)
  have hU (i : I) : V (Sum.inl i) = L.obj.nonvanishingLocus (s i) := by
    simpa only [V, augmentedTensorPowSections_inl] using
      Scheme.Modules.nonvanishingLocus_tensorPowSection (s i) hN
  have hu : ⨆ j, V j = ⊤ := by
    apply top_unique
    rw [← hcover]
    exact iSup_le fun i ↦ (hU i).symm.le.trans (le_iSup _ (Sum.inl i))
  have hratio (i : I) (k : K i) :
      X.presheaf.map (homOfLE (hU i).ge).op
          (M.sectionRatio u (Sum.inl i) (Sum.inr ⟨i, k⟩)) = f i k := by
    symm
    apply (M.eq_map_sectionRatio_iff u (Sum.inl i) (Sum.inr ⟨i, k⟩) (hU i).ge _).2
    simp only [u, augmentedTensorPowSections_inl, augmentedTensorPowSections_inr]
    dsimp only [M, objTensorPow]
    rw [Scheme.Modules.map_tensorPowSection]
    exact (IsTensorPowExtension.map_eq L ht i k).symm
  have hsurj (i : I) : Function.Surjective (M.coordinateRingHom u c (Sum.inl i)) :=
    M.surjective_coordinateRingHom_of_generators u c (Sum.inl i) (hU i).symm
      (f i) (hf i) (fun k ↦ Sum.inr ⟨i, k⟩) (hratio i)
  have : IsImmersion (M.projectiveMap u c hu) :=
    M.isImmersion_projectiveMap_of_surjective u c hu Sum.inl
      -- Unfolding M and u identifies the nonvanishing opens in the cover with V.
      (by change ⨆ i, V (Sum.inl i) = ⊤; simpa only [hU] using hcover)
      (fun i ↦ by
        -- Unfold M and u again to state affineness on the same open V (Sum.inl i).
        change IsAffineOpen (V (Sum.inl i))
        rw [hU]
        exact ha i) hsurj
  exact ⟨hu, inferInstance⟩

/-- On a scheme locally of finite type over a ring, a finite affine nonvanishing cover gives a
positive degree and global sections augmenting the powered original sections whose projective map is
an immersion. Its twisting-sheaf pullback recovers that tensor power by
`projectiveMapPullbackTwistingSheafIso`. The finiteness condition is needed, since a scheme with an
immersion into a finite-dimensional projective space is locally of finite type. -/
theorem exists_isImmersion_of_isAffineOpen
    [LocallyOfFiniteType (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))]
    (ha : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ∃ (N : ℕ) (_ : 0 < N) (K : I → Type u) (_ : ∀ i, Finite (K i))
      (t : ∀ i, K i → Γ(TauCeti.tensorPow L.obj N, ⊤)),
      ∃ (hu : ⨆ j, (L.objTensorPow N).obj.nonvanishingLocus
          (L.augmentedTensorPowSections s N t j) = ⊤),
        IsImmersion ((L.objTensorPow N).projectiveMap
          (L.augmentedTensorPowSections s N t) c hu) := by
  obtain ⟨K, hK, f, hf, N, hN, t, ht⟩ :=
    L.exists_affine_generators_common_tensorPow s c ha hcover
  exact ⟨N, hN, K, hK, t,
    L.exists_isImmersion_of_tensorPow_extensions s c ha hcover f hf hN t ht⟩

omit [Finite I] in
/-- A proper scheme over a ring is projective if one line bundle admits an affine
nonvanishing cover. -/
theorem isProjectiveOver_of_isAffineOpen [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))]
    (ha : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) : X.IsProjectiveOver R := by
  let f := X ↘ Spec (.of R)
  let c : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  have hc : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = f := by
    -- The coefficient ring map is the global-sections map of the structure morphism.
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) := hc ▸ inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.openCoverOfIsOpenCover (fun i ↦ L.obj.nonvanishingLocus (s i)) (.mk hcover)
  let 𝒱 := 𝒰.finiteSubcover
  let index (i : 𝒱.I₀) : I := 𝒰.idx i.val
  have hrange (i : 𝒱.I₀) : (𝒱.f i).opensRange = L.obj.nonvanishingLocus (s (index i)) := by
    apply TopologicalSpace.Opens.ext
    -- The underlying ranges can be compared before selecting the open-immersion instances.
    calc
      Set.range (𝒱.f i) = Set.range (𝒰.f (𝒰.idx i.val)) :=
        congrArg (fun f : 𝒱.X i ⟶ X ↦ Set.range f) (Scheme.OpenCover.finiteSubcover_f 𝒰 i)
      _ = _ := congrArg (fun U : X.Opens ↦ (U : Set X))
        (Scheme.Opens.opensRange_ι (L.obj.nonvanishingLocus (s (index i))))
  have hcov : ⨆ i : 𝒱.I₀, L.obj.nonvanishingLocus (s (index i)) = ⊤ := by
    simpa only [hrange] using 𝒱.iSup_opensRange
  obtain ⟨N, _, K, hK, t, hu, hg⟩ :=
    L.exists_isImmersion_of_isAffineOpen (s ∘ index) c (fun i ↦ ha (index i)) hcov
  have := (L.objTensorPow N).isClosedImmersion_projectiveMap
    (L.augmentedTensorPowSections (s ∘ index) N t) c hu
  have : ((L.objTensorPow N).projectiveMap
      (L.augmentedTensorPowSections (s ∘ index) N t) c hu).IsOver (Spec (.of R)) :=
    ⟨((L.objTensorPow N).projectiveMap_toSpecCoeff _ c hu).trans hc⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R
    ((L.objTensorPow N).projectiveMap _ c hu)

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry

/-- **Affine proper schemes are projective.** An affine scheme proper over a ring `R` is projective
over `R`: the trivial line bundle has a nowhere vanishing global section, whose nonvanishing locus
is the whole affine scheme. -/
theorem isProjectiveOver_of_isAffine {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [IsAffine X] [IsProper (X ↘ Spec (.of R))] : X.IsProjectiveOver R := by
  obtain ⟨s, hs⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).1
    (LineBundleClass.mk_trivial (X := X))
  exact (InvertibleSheaf.trivial X).isProjectiveOver_of_isAffineOpen (I := PUnit) (fun _ ↦ s)
    (fun _ ↦ by rw [hs]; exact isAffineOpen_top X) (by simp [hs])

end AlgebraicGeometry.Scheme
