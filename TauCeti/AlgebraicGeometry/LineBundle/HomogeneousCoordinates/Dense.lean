/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates

/-!
# Homogeneous coordinates at a dense family of points

A section of a line bundle whose homogeneous coordinate vanishes at every point of a family of
points with dense images vanishes everywhere, and two sections whose homogeneous coordinates agree
at every such point have the same nonvanishing locus. Applied to products of pulled back
sections, an identity between products of evaluations along a dense family of points gives an
identity between intersections of preimages of nonvanishing loci.

For a scheme over `Spec R` and a family of points over `Spec R` with values in `R`, a linear
relation with coefficients in `R` among the coordinates at the points of a dense subfamily says
that a combination of the sections vanishes at a dense family of points, so this combination has
empty nonvanishing locus, and for reduced `R` the relation holds at every point of the family. The
same holds for the proportionality of two vectors of coordinates, whose cross products are the
coordinates of sections of a tensor product. No reducedness of the scheme is needed.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_bot_of_isHomogeneousCoordinates`: a
  section whose coordinate vanishes at a family of points with dense images vanishes everywhere.
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_of_isHomogeneousCoordinates`: sections
  with equal homogeneous coordinates at a family of points with dense images have the same
  nonvanishing locus.
* `AlgebraicGeometry.Scheme.Modules.preimage_inf_preimage_nonvanishingLocus_eq`: for morphisms
  `a : Y ⟶ X₁` and `b : Y ⟶ X₂` and evaluations `ev₁`, `ev₂` of the sections of line bundles on
  `X₁` and `X₂` at the images of a dense family of points of `Y`, an identity
  `ev₁ x * ev₂ y = ev₁ x' * ev₂ y'` gives
  `a⁻¹ X_x ∩ b⁻¹ X_y = a⁻¹ X_x' ∩ b⁻¹ X_y'`.
* `TauCeti.AlgebraicGeometry.nonvanishingLocus_sum_smul_eq_bot_of_dense`,
  `TauCeti.AlgebraicGeometry.sum_mul_eq_zero_of_dense`: a linear relation among homogeneous
  coordinates at a dense family of points makes the combination of the sections have empty
  nonvanishing locus, and holds at every point of the family.
* `TauCeti.AlgebraicGeometry.iSup_nonvanishingLocus_sum_smul_eq_top`: if at a dense family the
  coordinates of the sections are combinations, with coefficients independent of the point, of the
  coordinates of the `∑ t, C a t • s t`, and the sections have no common zero, then the
  `∑ t, C a t • s t` have no common zero.
* `TauCeti.AlgebraicGeometry.sum_mul_mul_eq_of_dense`: proportionality of two coordinate vectors
  at a dense family, the second pulled back along an endomorphism, holds at every point.
* `TauCeti.AlgebraicGeometry.exists_matrix_of_dense`: over a field, if the coordinates
  `∑ t, C a t * θ (x j) t` are proportional, with nonzero factors, to the coordinates at a second
  family `y j` that is dense, then each `θ (x j) t` is a combination of them with coefficients
  independent of `j`.

## References

* Compare `New.IsSeparatingFamily.pointFn_ext` in `src/Lib/General/Geometry/DenseComplexPoints.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0), cited for the extension of identities from a dense family of complex points.
* The lemmas on linear relations and proportional coordinates are adapted from the proof of
  `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`
  in `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC). There the coordinates along the family are compared through a
  section of a quotient of line bundles; here through cross products of coordinates.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {V ι : Type*} {T : V → Scheme.{u}} {P : ∀ z, T z ⟶ Y}

/-- **Vanishing coordinates at a dense family of points.** Let `P z` be a family of points of `Y`,
with values in schemes `T z`, whose images together are dense, and let `v z` be homogeneous
coordinates of `P z` for sections `s` of a line bundle `M`. If the coordinate of `s i` vanishes at
every `P z`, then `s i` vanishes everywhere: its nonvanishing locus is open and misses the image of
every `P z`. -/
theorem nonvanishingLocus_eq_bot_of_isHomogeneousCoordinates {M : Y.Modules}
    [SheafOfModules.isInvertible Y M] (hP : Dense (⋃ z, Set.range (P z))) {s : ι → Γ(M, ⊤)}
    {v : ∀ z, ι → Γ(T z, ⊤)} (h : ∀ z, (P z).IsHomogeneousCoordinates M s (v z)) {i : ι}
    (hv : ∀ z, v z i = 0) : M.nonvanishingLocus (s i) = ⊥ := by
  by_contra hne
  obtain ⟨_, hx, hmem⟩ := hP.inter_open_nonempty _ (M.nonvanishingLocus (s i)).isOpen
    ((M.nonvanishingLocus (s i)).ne_bot_iff_nonempty.1 hne)
  obtain ⟨z, y, rfl⟩ := Set.mem_iUnion.1 hmem
  have hz := (h z).preimage_nonvanishingLocus i
  rw [hv z, Scheme.basicOpen_zero] at hz
  exact (congrArg (y ∈ ·) hz).mp hx

/-- **Equal coordinates at a dense family of points give equal nonvanishing loci.** Let `P z` be a
family of points of `Y`, with values in schemes `T z`, whose images together are dense, and let
`v z` be homogeneous coordinates of `P z` for sections `s` of a line bundle `M`. If the coordinates
of `s i` and `s j` agree at every `P z`, then `s i` and `s j` have the same nonvanishing locus:
their difference vanishes on the image of every `P z`, hence everywhere, as its nonvanishing locus
is open. -/
theorem nonvanishingLocus_eq_of_isHomogeneousCoordinates {M : Y.Modules}
    [SheafOfModules.isInvertible Y M] (hP : Dense (⋃ z, Set.range (P z))) {s : ι → Γ(M, ⊤)}
    {v : ∀ z, ι → Γ(T z, ⊤)} (h : ∀ z, (P z).IsHomogeneousCoordinates M s (v z))
    {i j : ι} (hv : ∀ z, v z i = v z j) :
    M.nonvanishingLocus (s i) = M.nonvanishingLocus (s j) := by
  -- the difference `s i - s j` vanishes on the image of every `P z`, hence everywhere
  have h0 (i j : ι) (hv : ∀ z, v z i = v z j) : M.nonvanishingLocus (s i - s j) = ⊥ :=
    nonvanishingLocus_eq_bot_of_isHomogeneousCoordinates hP
      (fun z ↦ (h z).isHomogeneousCoordinates_eval fun _ : Unit ↦ s i - s j) (i := ()) fun z ↦ by
        have hsub := (h z).eval_add (s j) (s i - s j)
        rwa [add_sub_cancel, Scheme.Hom.IsHomogeneousCoordinates.eval_section,
          Scheme.Hom.IsHomogeneousCoordinates.eval_section, hv z, left_eq_add] at hsub
  -- each locus lies in the other, up to the locus of the difference
  have key (i j : ι) (hv : ∀ z, v z i = v z j) :
      M.nonvanishingLocus (s i) ≤ M.nonvanishingLocus (s j) := by
    simpa [h0 i j hv] using M.nonvanishingLocus_add_le (s j) (s i - s j)
  exact (key i j hv).antisymm (key j i fun z ↦ (hv z).symm)

variable {X₁ X₂ : Scheme.{u}} {Q₁ : X₁.Modules} {Q₂ : X₂.Modules}
  [SheafOfModules.isInvertible X₁ Q₁] [SheafOfModules.isInvertible X₂ Q₂]

/-- **Products of evaluations along a dense family of points.** Let `P z` be a family of points of
`Y`, with values in schemes `T z`, whose images together are dense, let `a : Y ⟶ X₁` and
`b : Y ⟶ X₂` be morphisms, and `Q₁`, `Q₂` line bundles on `X₁` and `X₂`. Let `ev₁ z` and `ev₂ z`
be homogeneous coordinates of the points `P z ≫ a` and `P z ≫ b` for all global sections of `Q₁`
and `Q₂`. If `ev₁ z x * ev₂ z y = ev₁ z x' * ev₂ z y'` for every `z`, then the loci where `x ∘ a`
and `y ∘ b` both do not vanish and where `x' ∘ a` and `y' ∘ b` both do not vanish are the same. -/
theorem preimage_inf_preimage_nonvanishingLocus_eq (hP : Dense (⋃ z, Set.range (P z)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂) {ev₁ : ∀ z, Γ(Q₁, ⊤) → Γ(T z, ⊤)} {ev₂ : ∀ z, Γ(Q₂, ⊤) → Γ(T z, ⊤)}
    (h₁ : ∀ z, (P z ≫ a).IsHomogeneousCoordinates Q₁ id (ev₁ z))
    (h₂ : ∀ z, (P z ≫ b).IsHomogeneousCoordinates Q₂ id (ev₂ z))
    {x x' : Γ(Q₁, ⊤)} {y y' : Γ(Q₂, ⊤)} (h : ∀ z, ev₁ z x * ev₂ z y = ev₁ z x' * ev₂ z y') :
    a ⁻¹ᵁ Q₁.nonvanishingLocus x ⊓ b ⁻¹ᵁ Q₂.nonvanishingLocus y =
      a ⁻¹ᵁ Q₁.nonvanishingLocus x' ⊓ b ⁻¹ᵁ Q₂.nonvanishingLocus y' := by
  have ha := Scheme.Hom.isSectionLift_of_iso a (Iso.refl ((Scheme.Modules.pullback a).obj Q₁))
  have hb := Scheme.Hom.isSectionLift_of_iso b (Iso.refl ((Scheme.Modules.pullback b).obj Q₂))
  -- coordinates of the products of the pulled back sections at the points `P z`
  have hc (z : V) := ((h₁ z).comp_isSectionLift ha).tensorObj ((h₂ z).comp_isSectionLift hb)
  have := nonvanishingLocus_eq_of_isHomogeneousCoordinates hP hc (i := (x, y)) (j := (x', y')) h
  simpa only [Function.comp_apply, id, nonvanishingLocus_tmulRight, ha.nonvanishingLocus_apply,
    hb.nonvanishingLocus_apply, inf_comm] using this

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {I : Type*} [Fintype I] {P : Type*} {M : X.Modules}
  [SheafOfModules.isInvertible X M] {s : I → Γ(M, ⊤)}

section CommRing

variable {R : Type u} [CommRing R] {p : X ⟶ Spec (.of R)} {φ : P → (Spec (.of R) ⟶ X)}
  (hφ : ∀ w, φ w ≫ p = 𝟙 _) {θ : P → I → R}
  (hv : ∀ w, (φ w).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of R)).inv (θ w i))
include hφ hv

/-- **Combinations of sections that vanish on a dense family have empty nonvanishing locus.** If
the points `φ w` of a scheme over `Spec R` have homogeneous coordinates `θ w` for the
sections `s t`, and `∑ t, μ t * θ (x j) t = 0` at the points of a dense family, then the
nonvanishing locus of `∑ t, μ t • s t` is empty. -/
theorem nonvanishingLocus_sum_smul_eq_bot_of_dense {J : Type*} {x : J → P}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) (μ : I → R) (hμ : ∀ j, ∑ t, μ t * θ (x j) t = 0) :
    M.nonvanishingLocus (∑ t, ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom (μ t) • s t) = ⊥ :=
  Scheme.Modules.nonvanishingLocus_eq_bot_of_isHomogeneousCoordinates hd
    (fun j ↦ (hv (x j)).isHomogeneousCoordinates_eval fun _ : Unit ↦
      ∑ t, ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom (μ t) • s t) (i := ())
    fun j ↦ by rw [(hv (x j)).eval_sum_smul (hφ (x j)), hμ, map_zero]

/-- **Combinations that recover the sections have no common zero.** Let the points `φ w` of a
scheme over `Spec R` have homogeneous coordinates `θ w` for sections `s t` without common
zero. If at the points of a dense family each `θ (x j) t` is a combination, with coefficients
independent of `j`, of the `∑ t', C a t' * θ (x j) t'`, then the sections `∑ t', C a t' • s t'`
have no common zero. -/
theorem iSup_nonvanishingLocus_sum_smul_eq_top {κ : Type*} [Fintype κ]
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) {J : Type*} {x : J → P}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) {C : Matrix κ I R}
    (hC : ∃ C' : Matrix I κ R, ∀ j t, θ (x j) t = ∑ a, C' t a * ∑ t', C a t' * θ (x j) t') :
    ⨆ a, M.nonvanishingLocus
      (∑ t, ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom (C a t) • s t) = ⊤ := by
  classical
  set c := ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom
  obtain ⟨C', hC'⟩ := hC
  refine top_unique (hs.symm.le.trans (iSup_le fun t ↦ ?_))
  -- `μ` expresses `s t` minus its combination of the `∑ t', C a t' • s t'`
  set μ : I → R := Pi.single t 1 - ∑ a, C' t a • fun t' ↦ C a t'
  have h0 := nonvanishingLocus_sum_smul_eq_bot_of_dense hφ hv hd μ fun j ↦ by
    have key : Fintype.linearCombination R (θ (x j)) μ = 0 := by
      simp only [μ, map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single, one_smul,
        sub_eq_zero]
      simpa only [Fintype.linearCombination_apply, smul_eq_mul] using hC' j t
    simpa only [Fintype.linearCombination_apply, smul_eq_mul] using key
  have hμ : (fun t' ↦ c (μ t')) = Pi.single t 1 - ∑ a, c (C' t a) • fun t' ↦ c (C a t') := by
    ext t'
    simp [μ, Pi.single_apply, apply_ite c]
  have hs' : ∑ t', c (μ t') • s t' = s t - ∑ a, c (C' t a) • ∑ t', c (C a t') • s t' := by
    have := congrArg (Fintype.linearCombination Γ(X, ⊤) s) hμ
    simp only [map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single, one_smul] at this
    simpa only [Fintype.linearCombination_apply] using this
  rw [hs'] at h0
  calc M.nonvanishingLocus (s t)
      ≤ M.nonvanishingLocus (s t - ∑ a, c (C' t a) • ∑ t', c (C a t') • s t') ⊔
          M.nonvanishingLocus (∑ a, c (C' t a) • ∑ t', c (C a t') • s t') := by
        simpa using M.nonvanishingLocus_add_le (s t - ∑ a, c (C' t a) • ∑ t', c (C a t') • s t')
          (∑ a, c (C' t a) • ∑ t', c (C a t') • s t')
    _ ≤ ⨆ a, M.nonvanishingLocus (∑ t', c (C a t') • s t') := by
        rw [h0, bot_sup_eq]
        exact Scheme.Modules.nonvanishingLocus_le_iSup_of_mem_span _ _
          (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- **Relations among homogeneous coordinates on a dense family hold everywhere.** Let `R` be
reduced. If the points `φ w` of a scheme over `Spec R` have homogeneous coordinates `θ w` for the
sections `s t`, and `∑ t, μ t * θ (x j) t = 0` at the points of a dense family, then
`∑ t, μ t * θ w t = 0` for all `w`. -/
theorem sum_mul_eq_zero_of_dense [_root_.IsReduced R] {J : Type*} {x : J → P}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) (μ : I → R)
    (hμ : ∀ j, ∑ t, μ t * θ (x j) t = 0) (w : P) : ∑ t, μ t * θ w t = 0 := by
  have := (hv w).preimage_nonvanishingLocus_eval
    (∑ t, ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom (μ t) • s t)
  rw [nonvanishingLocus_sum_smul_eq_bot_of_dense hφ hv hd μ hμ, Scheme.Hom.preimage_bot,
    (hv w).eval_sum_smul (hφ w), eq_comm, basicOpen_eq_bot_iff] at this
  simpa using congrArg (Scheme.ΓSpecIso (.of R)).hom this

/-- **Proportional coordinates at a dense family are proportional everywhere.** Let `R` be
reduced, let the points `φ w` of a scheme over `Spec R` have homogeneous coordinates `θ w` for the
sections `s t`, and let `T` be an endomorphism of the scheme that moves `φ w` to `φ (τ w)`, for a
map `τ` of the parameters. If at the points of a dense family the coordinates
`∑ t, C a t * θ (x j) t` are proportional to `θ (τ (x j)) a`, then at every `w` the vectors
`∑ t, C a t * θ w t` and `θ (τ w) a` have vanishing cross products: these are the coordinates at
`φ w` of sections of `M ⊗ T^* M`, which vanish at the dense points. -/
theorem sum_mul_mul_eq_of_dense [_root_.IsReduced R] {τ : P → P} {T : X ⟶ X}
    (hT : ∀ w, φ w ≫ T = φ (τ w)) {C : Matrix I I R} {J : Type*} {x : J → P}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) {q : J → R}
    (hq : ∀ j a, ∑ t, C a t * θ (x j) t = q j * θ (τ (x j)) a) (w : P) (a a' : I) :
    (∑ t, C a t * θ w t) * θ (τ w) a' = (∑ t, C a' t * θ w t) * θ (τ w) a := by
  classical
  -- at `φ w`, the products `σ a ⊗ T^* s a'` have the coordinates `θ_σ w a * θ (τ w) a'`
  have hA (w : P) := (hv w).isHomogeneousCoordinates_eval
    fun a ↦ ∑ t, ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom (C a t) • s t
  simp only [(hv _).eval_sum_smul (hφ _)] at hA
  have hΨ := Scheme.Hom.isSectionLift_of_iso T (Iso.refl ((Scheme.Modules.pullback T).obj M))
  have := SheafOfModules.isInvertible_pullback T M
  have hP (w : P) := (hA w).tensorObj
    ((show (φ w ≫ T).IsHomogeneousCoordinates M s _ from hT w ▸ hv (τ w)).comp_isSectionLift hΨ)
  simp only [← map_mul] at hP
  -- their cross differences vanish at the dense points `φ (x j)`, hence at every `φ w`
  have hlin (f : I × I → R) :
      ∑ r, (Pi.single (a, a') 1 - Pi.single (a', a) 1 : I × I → R) r * f r =
        f (a, a') - f (a', a) := by
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have := sum_mul_eq_zero_of_dense hφ hP hd (Pi.single (a, a') 1 - Pi.single (a', a) 1)
    (fun j ↦ by rw [hlin, hq, hq]; ring) w
  rwa [hlin, sub_eq_zero] at this

end CommRing

/-- **Proportional coordinates at two families give a matrix of relations.** Let the points `φ w`
of a scheme over `Spec K`, for a field `K`, have homogeneous coordinates `θ w` for sections `s t`,
and let `x`, `y` be two families of parameters such that the points `φ (y j)` are dense. If
`∑ t, C a t * θ (x j) t = q j * θ (y j) a` with `q j ≠ 0`, then each `θ (x j) t` is a combination,
with coefficients independent of `j`, of the `∑ t', C a t' * θ (x j) t'`. -/
theorem exists_matrix_of_dense {K : Type u} [Field K] {p : X ⟶ Spec (.of K)}
    {φ : P → (Spec (.of K) ⟶ X)} (hφ : ∀ w, φ w ≫ p = 𝟙 _) {θ : P → I → K}
    (hv : ∀ w, (φ w).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (θ w i))
    {J : Type*} {x y : J → P} (hy : Dense (⋃ j, Set.range (φ (y j))))
    {C : Matrix I I K} {q : J → K} (hq0 : ∀ j, q j ≠ 0)
    (hq : ∀ j a, ∑ t, C a t * θ (x j) t = q j * θ (y j) a) :
    ∃ C' : Matrix I I K, ∀ j t, θ (x j) t = ∑ a, C' t a * ∑ t', C a t' * θ (x j) t' := by
  classical
  -- the relations of the `g a` are relations of the `f t`, as those of the sections
  let f : I → J → K := fun t j ↦ θ (x j) t
  let g : I → J → K := fun a ↦ ∑ t, C a t • f t
  have hker : LinearMap.ker (Fintype.linearCombination K g) ≤
      LinearMap.ker (Fintype.linearCombination K f) := by
    intro μ
    simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, f]
    intro hμ j
    refine sum_mul_eq_zero_of_dense hφ hv hy μ (fun j ↦ ?_) (x j)
    have : ∑ a, μ a * ∑ t, C a t * θ (x j) t = q j * ∑ a, μ a * θ (y j) a := by
      simp_rw [hq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hμ j, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (hq0 j)
  have hspan : Submodule.span K (Set.range g) = Submodule.span K (Set.range f) := by
    have := FiniteDimensional.span_of_finite K (Set.finite_range f)
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination]
      have h1 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination K g)
      have h2 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination K f)
      have := Submodule.finrank_mono hker
      omega
  choose C' hC' using fun t ↦ (Submodule.mem_span_range_iff_exists_fun K).1
    (hspan ▸ Submodule.subset_span ⟨t, rfl⟩ : f t ∈ Submodule.span K (Set.range g))
  refine ⟨Matrix.of C', fun j t ↦ ?_⟩
  have := congrFun (hC' t) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, f] at this
  simpa using this.symm

end TauCeti.AlgebraicGeometry
