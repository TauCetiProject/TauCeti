/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates

/-!
# Homogeneous coordinates along a dense family of points

Let `X` be a scheme over `Spec R`, `M` an invertible sheaf on `X` with global sections `s t`, and
`φ w` a family of points of `X` over `Spec R` with values in `R`, with homogeneous coordinates
`θ w` for the `s t`. A linear relation with coefficients in `R` among the coordinates at the points
of a dense subfamily says that a combination of the sections vanishes at a dense family of points,
so this combination has empty nonvanishing locus, and for reduced `R` the relation holds at every
point of the family. The same holds for the proportionality of two vectors of coordinates, whose
cross products are the coordinates of sections of a tensor product. No reducedness of `X` is
needed.

## Main results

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
  `∑ t, C a t * θ (x j) t` are proportional to the coordinates at a second family `y j` that is
  dense, then each `θ (x j) t` is a combination of them with coefficients independent of `j`.

## References

* Adapted from the proof of `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`
  in `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC). There the coordinates along the family are compared through a
  section of a quotient of line bundles; here through cross products of coordinates.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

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
  nonvanishingLocus_eq_bot_of_dense_of_isHomogeneousCoordinates_zero (x := fun j ↦ φ (x j))
    (t := fun _ : Unit ↦ ∑ t, ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom (μ t) • s t)
    (fun j ↦ by
      have := (hv (x j)).isHomogeneousCoordinates_eval
        (fun _ : Unit ↦ ∑ t, ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom (μ t) • s t)
      simpa only [(hv (x j)).eval_sum_smul (hφ (x j)), hμ, map_zero] using this)
    hd ()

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
  let _ : X.Over (Spec (.of R)) := ⟨p⟩
  have e (z : R) (u : Γ(M, ⊤)) : ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom z • u = z • u := by
    rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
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
  have hs' : Fintype.linearCombination R s μ =
      s t - ∑ a, C' t a • Fintype.linearCombination R s fun t' ↦ C a t' := by
    simp only [μ, map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single, one_smul]
  simp only [Fintype.linearCombination_apply] at hs'
  simp only [e] at h0 ⊢
  rw [hs'] at h0
  calc M.nonvanishingLocus (s t)
      ≤ M.nonvanishingLocus (s t - ∑ a, C' t a • ∑ t', C a t' • s t') ⊔
          M.nonvanishingLocus (∑ a, C' t a • ∑ t', C a t' • s t') := by
        simpa using M.nonvanishingLocus_add_le (s t - ∑ a, C' t a • ∑ t', C a t' • s t')
          (∑ a, C' t a • ∑ t', C a t' • s t')
    _ ≤ ⨆ a, M.nonvanishingLocus (∑ t', C a t' • s t') := by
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
