/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Bijective
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral

/-!
# Theta coordinates along a dense linear family of points

Let `X` be a scheme over `Spec ℂ` and `N` a line bundle on `X` with sections `s t` without common
zero. Let `u : W → X(ℂ)` be a family of complex points along which the `s t` have theta
coordinates `θ'` of type `D'` for a full lattice `L'`, and suppose that every translation of the
parameter is induced by an endomorphism of `X`. Let `F : V → W` be complex linear with `u ∘ F`
dense in `X`, along which the `s t` have theta coordinates `θ` of a type `D` for a full lattice
`L` with `F L ⊆ L'`, spanning the theta functions of type `D`.

If `b ∈ W` pairs integrally with `F L` for the Riemann form of `D'`, the translated coordinates
`θ' (F z + b)` are, after normalisation, theta functions of type `D`, hence combinations of the
`θ' (F z)`; the combinations `σ` of the sections with these coefficients have, at the dense
points `u (F z)`, coordinates proportional to those of the sections at `u (F z + b)`. Pulling the
sections back along the translation, the cross products of the two coordinate vectors are the
coordinates of sections of a tensor product, which vanish at the dense points and hence at every
point. So the `σ` have the translated coordinates along all of `u`, and comparing the two theta
coordinates of `σ` shows that `b` pairs integrally with all of `L'`, with no hypothesis on the
Riemann forms. As the Riemann forms of `D` and `D'` agree along `F`, it follows that `F` is
bijective when both Riemann forms are nondegenerate, and that `F⁻¹ L' = L` when the Riemann form
of `D` is nondegenerate.

## Main results

* `TauCeti.AlgebraicGeometry.eval_sum_smul_of_isHomogeneousCoordinates`: the evaluation of a
  complex combination of sections at a complex point with homogeneous coordinates `θ`.
* `TauCeti.AlgebraicGeometry.nonvanishingLocus_sum_smul_eq_bot_of_dense`,
  `TauCeti.AlgebraicGeometry.sum_mul_eq_zero_of_dense`: a linear relation among homogeneous
  coordinates at a dense family of points makes the combination of the sections have empty
  nonvanishing locus, and holds at every point of the family.
* `TauCeti.AlgebraicGeometry.exists_matrix_of_dense`: if the coordinates `∑ t, C a t * θ (x j) t`
  are proportional to the coordinates at a second family `y j` that is dense, then each
  `θ (x j) t` is a combination of them with coefficients independent of `j`.
* `TauCeti.AlgebraicGeometry.iSup_nonvanishingLocus_sum_smul_eq_top`: if at a dense family the
  coordinates of the sections are such combinations, and the sections have no common zero, then
  the combinations `∑ t, C a t • s t` have no common zero.
* `TauCeti.AlgebraicGeometry.sum_mul_mul_eq_of_dense`: proportionality of two coordinate vectors
  at a dense family, the second pulled back along an endomorphism, holds at every point.
* `TauCeti.AlgebraicGeometry.mem_dualSubmodule_of_forall_sum_mul_eq`: a translation that is linear
  in the theta coordinates pairs integrally with the lattice.
* `TauCeti.AlgebraicGeometry.dualSubmodule_map_le_of_hasThetaCoordinates`: `F` does not shrink
  the dual lattice.
* `TauCeti.AlgebraicGeometry.bijective_of_hasThetaCoordinates`: `F` is bijective when the Riemann
  forms of `D` and `D'` are nondegenerate.
* `TauCeti.AlgebraicGeometry.mem_of_apply_mem_of_hasThetaCoordinates`: `F⁻¹ L' = L` when the
  Riemann form of `D` is nondegenerate.

## References

* Adapted from `New.ThetaTori.PeriodMap.multiplier_eq_of_pullback` and the proof of
  `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily` in
  `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC). There the translate is compared with the line bundle through a
  section of their quotient; here the coordinates of the combinations along the whole family are
  read off from cross products of coordinates, for sections pulled back along the translation.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{0}} {I : Type} [Fintype I] {p : X ⟶ Spec (.of ℂ)}

section Dense

variable {P : Type*} {M : X.Modules} [SheafOfModules.isInvertible X M] {s : I → Γ(M, ⊤)}

omit [SheafOfModules.isInvertible X M] in
/-- **Evaluation of a complex combination of sections.** If a complex point `y` of a scheme over
`Spec ℂ` has homogeneous coordinates `θ` for the sections `s i`, the evaluation at `y` of
`∑ i, μ i • s i` is `∑ i, μ i * θ i`. -/
theorem eval_sum_smul_of_isHomogeneousCoordinates {y : Spec (.of ℂ) ⟶ X} (hy : y ≫ p = 𝟙 _)
    {θ : I → ℂ} (hv : y.IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ i))
    (μ : I → ℂ) :
    hv.eval (∑ i, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ i) • s i) =
      (Scheme.ΓSpecIso (.of ℂ)).inv (∑ i, μ i * θ i) := by
  have hc : y.appTop.hom.comp ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom =
      (Scheme.ΓSpecIso (.of ℂ)).inv.hom := by
    rw [← CommRingCat.hom_comp, Category.assoc, ← Scheme.Hom.comp_appTop, hy,
      Scheme.Hom.id_appTop, Category.comp_id]
  change AddMonoidHom.mk' hv.eval hv.eval_add _ = _
  simp only [map_sum, map_mul, AddMonoidHom.mk'_apply, hv.eval_smul, hv.eval_section]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· * _) (RingHom.congr_fun hc (μ i))

variable {φ : P → (Spec (.of ℂ) ⟶ X)} (hφ : ∀ w, φ w ≫ p = 𝟙 _) {θ : P → I → ℂ}
  (hv : ∀ w, (φ w).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ w i))
include hφ hv

/-- **Combinations of sections that vanish on a dense family have empty nonvanishing locus.** If
the complex points `φ w` of a scheme over `Spec ℂ` have homogeneous coordinates `θ w` for the
sections `s t`, and `∑ t, μ t * θ (x j) t = 0` at the points of a dense family, then the
nonvanishing locus of `∑ t, μ t • s t` is empty. -/
theorem nonvanishingLocus_sum_smul_eq_bot_of_dense {J : Type*} {x : J → P}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) (μ : I → ℂ) (hμ : ∀ j, ∑ t, μ t * θ (x j) t = 0) :
    M.nonvanishingLocus (∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t) = ⊥ :=
  nonvanishingLocus_eq_bot_of_dense_of_isHomogeneousCoordinates_zero (x := fun j ↦ φ (x j))
    (t := fun _ : Unit ↦ ∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t)
    (fun j ↦ by
      have := (hv (x j)).isHomogeneousCoordinates_eval
        (fun _ : Unit ↦ ∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t)
      simpa only [eval_sum_smul_of_isHomogeneousCoordinates (hφ (x j)) (hv (x j)), hμ,
        map_zero] using this)
    hd ()

/-- **Relations among homogeneous coordinates on a dense family hold everywhere.** If the complex
points `φ w` of a scheme over `Spec ℂ` have homogeneous coordinates `θ w` for the sections `s t`,
and `∑ t, μ t * θ (x j) t = 0` at the points of a dense family, then `∑ t, μ t * θ w t = 0` for
all `w`. -/
theorem sum_mul_eq_zero_of_dense {J : Type*} {x : J → P} (hd : Dense (⋃ j, Set.range (φ (x j))))
    (μ : I → ℂ) (hμ : ∀ j, ∑ t, μ t * θ (x j) t = 0) (w : P) : ∑ t, μ t * θ w t = 0 := by
  by_contra hne
  have hw := (hv w).isHomogeneousCoordinates_eval
    (fun _ : Unit ↦ ∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t)
  simp only [eval_sum_smul_of_isHomogeneousCoordinates (hφ w) (hv w)] at hw
  have := (hw.preimage_nonvanishingLocus_eq_top_iff (v := fun _ ↦ ∑ t, μ t * θ w t) ()).2 hne
  rw [nonvanishingLocus_sum_smul_eq_bot_of_dense hφ hv hd μ hμ, Scheme.Hom.preimage_bot] at this
  exact bot_ne_top this

/-- **Combinations that recover the sections have no common zero.** Let the complex points `φ w`
of a scheme over `Spec ℂ` have homogeneous coordinates `θ w` for sections `s t` without common
zero. If at the points of a dense family each `θ (x j) t` is a combination, with coefficients
independent of `j`, of the `∑ t', C a t' * θ (x j) t'`, then the sections `∑ t', C a t' • s t'`
have no common zero. -/
theorem iSup_nonvanishingLocus_sum_smul_eq_top {κ : Type*} [Fintype κ]
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) {J : Type*} {x : J → P}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) {C : Matrix κ I ℂ}
    (hC : ∃ C' : Matrix I κ ℂ, ∀ j t, θ (x j) t = ∑ a, C' t a * ∑ t', C a t' * θ (x j) t') :
    ⨆ a, M.nonvanishingLocus
      (∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (C a t) • s t) = ⊤ := by
  classical
  let _ : X.Over (Spec (.of ℂ)) := ⟨p⟩
  have e (z : ℂ) (u : Γ(M, ⊤)) : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom z • u = z • u := by
    rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  obtain ⟨C', hC'⟩ := hC
  refine top_unique (hs.symm.le.trans (iSup_le fun t ↦ ?_))
  -- `μ` expresses `s t` minus its combination of the `∑ t', C a t' • s t'`
  set μ : I → ℂ := Pi.single t 1 - ∑ a, C' t a • fun t' ↦ C a t'
  have h0 := nonvanishingLocus_sum_smul_eq_bot_of_dense hφ hv hd μ fun j ↦ by
    have key : Fintype.linearCombination ℂ (θ (x j)) μ = 0 := by
      simp only [μ, map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single, one_smul,
        sub_eq_zero]
      simpa only [Fintype.linearCombination_apply, smul_eq_mul] using hC' j t
    simpa only [Fintype.linearCombination_apply, smul_eq_mul] using key
  have hs' : Fintype.linearCombination ℂ s μ =
      s t - ∑ a, C' t a • Fintype.linearCombination ℂ s fun t' ↦ C a t' := by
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

/-- **Proportional coordinates at two families give a matrix of relations.** Let the complex
points `φ w` of a scheme over `Spec ℂ` have homogeneous coordinates `θ w` for sections `s t`, and
let `x`, `y` be two families of parameters such that the points `φ (y j)` are dense. If
`∑ t, C a t * θ (x j) t = q j * θ (y j) a` with `q j ≠ 0`, then each `θ (x j) t` is a combination,
with coefficients independent of `j`, of the `∑ t', C a t' * θ (x j) t'`. -/
theorem exists_matrix_of_dense {J : Type*} {x y : J → P} (hy : Dense (⋃ j, Set.range (φ (y j))))
    {C : Matrix I I ℂ} {q : J → ℂ} (hq0 : ∀ j, q j ≠ 0)
    (hq : ∀ j a, ∑ t, C a t * θ (x j) t = q j * θ (y j) a) :
    ∃ C' : Matrix I I ℂ, ∀ j t, θ (x j) t = ∑ a, C' t a * ∑ t', C a t' * θ (x j) t' := by
  classical
  -- the relations of the `g a` are relations of the `f t`, as those of the sections
  let f : I → J → ℂ := fun t j ↦ θ (x j) t
  let g : I → J → ℂ := fun a ↦ ∑ t, C a t • f t
  have hker : LinearMap.ker (Fintype.linearCombination ℂ g) ≤
      LinearMap.ker (Fintype.linearCombination ℂ f) := by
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
  have hspan : Submodule.span ℂ (Set.range g) = Submodule.span ℂ (Set.range f) := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination]
      have h1 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℂ g)
      have h2 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℂ f)
      have := Submodule.finrank_mono hker
      omega
  choose C' hC' using fun t ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (hspan ▸ Submodule.subset_span ⟨t, rfl⟩ : f t ∈ Submodule.span ℂ (Set.range g))
  refine ⟨Matrix.of C', fun j t ↦ ?_⟩
  have := congrFun (hC' t) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, f] at this
  simpa using this.symm

/-- **Proportional coordinates at a dense family are proportional everywhere.** Let the complex
points `φ w` of a scheme over `Spec ℂ` have homogeneous coordinates `θ w` for the sections `s t`,
and let `T` be an endomorphism of the scheme that moves `φ w` to `φ (w + b)`. If at the points of
a dense family the coordinates `∑ t, C a t * θ (x j) t` are proportional to `θ (x j + b) a`, then
at every `w` the vectors `∑ t, C a t * θ w t` and `θ (w + b) a` have vanishing cross products:
these are the coordinates at `φ w` of sections of `M ⊗ T^* M`, which vanish at the dense points. -/
theorem sum_mul_mul_eq_of_dense [Add P] {b : P} {T : X ⟶ X} (hT : ∀ w, φ w ≫ T = φ (w + b))
    {C : Matrix I I ℂ} {J : Type*} {x : J → P} (hd : Dense (⋃ j, Set.range (φ (x j))))
    {q : J → ℂ} (hq : ∀ j a, ∑ t, C a t * θ (x j) t = q j * θ (x j + b) a) (w : P) (a a' : I) :
    (∑ t, C a t * θ w t) * θ (w + b) a' = (∑ t, C a' t * θ w t) * θ (w + b) a := by
  classical
  -- at `φ w`, the products `σ a ⊗ T^* s a'` have the coordinates `θ_σ w a * θ (w + b) a'`
  have hA (w : P) := (hv w).isHomogeneousCoordinates_eval
    fun a ↦ ∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (C a t) • s t
  simp only [eval_sum_smul_of_isHomogeneousCoordinates (hφ _) (hv _)] at hA
  have hΨ := Scheme.Hom.isSectionLift_of_iso T (Iso.refl ((Scheme.Modules.pullback T).obj M))
  have := SheafOfModules.isInvertible_pullback T M
  have hP (w : P) := (hA w).tensorObj
    ((show (φ w ≫ T).IsHomogeneousCoordinates M s _ from hT w ▸ hv (w + b)).comp_isSectionLift hΨ)
  simp only [← map_mul] at hP
  -- their cross differences vanish at the dense points `φ (x j)`, hence at every `φ w`
  have hlin (f : I × I → ℂ) :
      ∑ r, (Pi.single (a, a') 1 - Pi.single (a', a) 1 : I × I → ℂ) r * f r =
        f (a, a') - f (a', a) := by
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have := sum_mul_eq_zero_of_dense hφ hP hd (Pi.single (a, a') 1 - Pi.single (a', a) 1)
    (fun j ↦ by rw [hlin, hq, hq]; ring) w
  rwa [hlin, sub_eq_zero] at this

end Dense

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-- **A translation that is linear in theta coordinates pairs integrally with the lattice.** Let
`X` be a scheme over `Spec ℂ`, `N` a line bundle on `X` with sections `s t` without common zero,
and `φ` a family of complex points of `X`, along which the `s t` have theta coordinates `θ` of
type `D`. Let `T` be an endomorphism of `X` that moves `φ w` to `φ (w + b)`, and `C` a complex
matrix such that, at the points `φ (x j)` of a dense family, the coordinates
`∑ t, C a t * θ (x j) t` are proportional to `θ (x j + b) a`. Then `b` lies in the dual of `L` for
the Riemann form of `D`. -/
theorem mem_dualSubmodule_of_forall_sum_mul_eq [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {N : InvertibleSheaf X} {s : I → Γ(N.obj, ⊤)}
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    {φ : V → (Spec (.of ℂ) ⟶ X)} (hφ : ∀ w, φ w ≫ p = 𝟙 _) {D : AppellHumbertData L}
    {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s φ D θ) {b : V}
    {T : X ⟶ X} (hT : ∀ w, φ w ≫ T = φ (w + b)) {C : Matrix I I ℂ}
    {J : Type*} {x : J → V} (hd : Dense (⋃ j, Set.range (φ (x j))))
    (hq : ∀ j, ∃ q : ℂ, q ≠ 0 ∧ ∀ a, ∑ t, C a t * θ (x j) t = q * θ (x j + b) a) :
    b ∈ D.riemannForm.dualSubmodule L := by
  classical
  set c := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom
  set σ : I → Γ(N.obj, ⊤) := fun a ↦ ∑ t, c (C a t) • s t
  choose q hq0 hq using hq
  -- `T` has dense range, as it contains every `φ w`, so the points `φ (x j + b)` are dense
  have hd' : Dense (⋃ j, Set.range (φ (x j + b))) := by
    have hT' : DenseRange T := hd.mono fun _ hy ↦ by
      obtain ⟨_, ⟨j, rfl⟩, z, rfl⟩ := hy
      exact ⟨φ (x j - b) z, by rw [← Scheme.Hom.comp_apply, hT, sub_add_cancel]⟩
    have e (j : J) : (fun z ↦ T z) ∘ φ (x j) = φ (x j + b) :=
      funext fun z ↦ by rw [Function.comp_apply, ← Scheme.Hom.comp_apply, hT]
    simpa [Set.image_iUnion, ← Set.range_comp, e] using hT'.dense_image T.continuous hd
  -- the `s t` are combinations of the `σ a`, so the `σ a` have no common zero either
  have hσ : ⨆ a, N.obj.nonvanishingLocus (σ a) = ⊤ :=
    iSup_nonvanishingLocus_sum_smul_eq_top hφ h.isHomogeneousCoordinates hs hd
      (exists_matrix_of_dense hφ h.isHomogeneousCoordinates hd' hq0 hq)
  have hA := h.matrix_sum hφ C
  -- so along `φ` the `σ a` have the translated theta coordinates, of the twisted type
  have h₂ : HasThetaCoordinates N.obj σ φ (D + AppellHumbertData.ofAddChar (D.riemannChar b))
      fun z i ↦ D.twistedTranslate b (fun w ↦ θ w i) z := by
    refine ⟨(h.twistedTranslate b).mem_thetaSpace, fun w ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := h.exists_ne_zero hs (w + b)
    obtain ⟨a₁, ha₁⟩ := hA.exists_ne_zero hσ w
    set k := (∑ t, C a₀ t * θ w t) / θ (w + b) a₀
    have hk (a : I) : ∑ t, C a t * θ w t = k * θ (w + b) a := by
      rw [div_mul_eq_mul_div, eq_div_iff ha₀,
        sum_mul_mul_eq_of_dense hφ h.isHomogeneousCoordinates hT hd hq w a a₀]
    have hk0 : k ≠ 0 := fun h0 ↦ ha₁ (by rw [hk, h0, zero_mul])
    have hE := Complex.exp_ne_zero (-(D.form b w + D.form b b / 2))
    convert hA.isHomogeneousCoordinates_mul w (div_ne_zero hE hk0) using 3 with a
    rw [AppellHumbertData.twistedTranslate_apply, hk]
    field_simp
  have hχ := h₂.semichar_eq hA (h₂.exists_ne_zero hσ)
  rw [← AppellHumbertData.riemannChar_eq_one_iff]
  simpa [AppellHumbertData.semichar_ofAddChar] using hχ

omit [Fintype I] in
/-- **Theta coordinates along a dense linear family give dual lattices.** In the situation of
`TauCeti.AlgebraicGeometry.bijective_of_hasThetaCoordinates`, but with no nondegeneracy assumption
on either Riemann form, a vector that pairs integrally with the image `F L` for the Riemann form of
`D'` pairs integrally with the whole lattice of `D'`. -/
theorem dualSubmodule_map_le_of_hasThetaCoordinates [Finite I]
    [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {L' : Submodule ℤ W}
    [DiscreteTopology L'] [IsZLattice ℝ L'] {p : X ⟶ Spec (.of ℂ)} {N : InvertibleSheaf X}
    {s : I → Γ(N.obj, ⊤)} (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    {u : W → (Spec (.of ℂ) ⟶ X)} (hu : ∀ w, u w ≫ p = 𝟙 _)
    (htrans : ∀ b, ∃ T : X ⟶ X, ∀ w, u w ≫ T = u (w + b))
    {D' : AppellHumbertData L'} {θ' : W → I → ℂ} (h' : HasThetaCoordinates N.obj s u D' θ')
    {F : V →L[ℂ] W}
    (hF : Set.MapsTo F L L') (hd : Dense (⋃ z, Set.range (u (F z))))
    {D : AppellHumbertData L} {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s (u ∘ F) D θ)
    (hspan : Submodule.span ℂ (Set.range fun t z ↦ θ z t) = D.thetaSpace) :
    D'.riemannForm.dualSubmodule (L.map (((F : V →ₗ[ℂ] W).restrictScalars ℝ).restrictScalars ℤ)) ≤
      D'.riemannForm.dualSubmodule L' := by
  classical
  have := Fintype.ofFinite I
  -- along `u ∘ F` the two systems of coordinates have the same Riemann form and semicharacter
  obtain ⟨hE, hχ, k, -, hk⟩ :=
    (h'.pullback F hF).exists_ne_zero_forall_eq_mul_exp_mul h fun z ↦ h'.exists_ne_zero hs (F z)
  intro b hb
  have hb' (l : L) : ∃ n : ℤ, D'.riemannForm b (F l) = n :=
    LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule hb ⟨l, l.property, rfl⟩
  obtain ⟨T, hT⟩ := htrans b
  -- the translated coordinates, normalised, are theta functions of type `D`: combinations of `θ`
  have hmem (a : I) : (fun z ↦ Complex.exp ((D.form z z - (D'.pullback F hF).form z z) / 2) *
      ((D'.twistedTranslate b fun w ↦ θ' w a) ∘ F) z) ∈ D.thetaSpace :=
    AppellHumbertData.exp_mul_mem_thetaSpace hE hχ
      (AppellHumbertData.comp_twistedTranslate_mem_thetaSpace_pullback (h'.mem_thetaSpace a) F hF
        b hb')
  choose C hC using fun a ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan ▸ hmem a)
  have hq (z : V) (a : I) : ∑ t, k * C a t * θ' (F z) t =
      Complex.exp (-(D'.form b (F z) + D'.form b b / 2)) * θ' (F z + b) a := by
    have := congrFun (hC a) z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hk, Function.comp_apply,
      AppellHumbertData.twistedTranslate_apply] at this
    have hexp := Complex.exp_ne_zero ((D.form z z - (D'.pullback F hF).form z z) / 2)
    rw [← mul_right_inj' hexp, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  exact mem_dualSubmodule_of_forall_sum_mul_eq hs hu h' hT (C := Matrix.of fun a t ↦ k * C a t)
    (x := F) hd fun z ↦ ⟨_, Complex.exp_ne_zero _, hq z⟩

omit [Fintype I] in
/-- **A linear map that carries theta coordinates along a dense family is bijective.** Let `X` be a
scheme over `Spec ℂ`, `N` a line bundle on `X` with sections `s t` without common zero, and `u` a
family of complex points of `X`, parametrized by `W`, along which the `s t` have theta coordinates
`θ'` of type `D'` with nondegenerate Riemann form, and such that each translation of the parameter
is induced by an endomorphism of `X`. Let `F : V → W` be complex linear, carrying `L` into the
lattice of `D'`, with `u ∘ F` dense, and suppose that along `u ∘ F` the `s t` have theta
coordinates `θ` of a type `D` with nondegenerate Riemann form, which span the theta functions of
type `D`. Then `F` is bijective. -/
theorem bijective_of_hasThetaCoordinates [Finite I]
    [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {L' : Submodule ℤ W}
    [DiscreteTopology L'] [IsZLattice ℝ L'] {p : X ⟶ Spec (.of ℂ)} {N : InvertibleSheaf X}
    {s : I → Γ(N.obj, ⊤)} (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    {u : W → (Spec (.of ℂ) ⟶ X)} (hu : ∀ w, u w ≫ p = 𝟙 _)
    (htrans : ∀ b, ∃ T : X ⟶ X, ∀ w, u w ≫ T = u (w + b))
    {D' : AppellHumbertData L'} {θ' : W → I → ℂ} (h' : HasThetaCoordinates N.obj s u D' θ')
    (hD' : D'.riemannForm.Nondegenerate) {F : V →L[ℂ] W}
    (hF : Set.MapsTo F L L') (hd : Dense (⋃ z, Set.range (u (F z))))
    {D : AppellHumbertData L} {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s (u ∘ F) D θ)
    (hspan : Submodule.span ℂ (Set.range fun t z ↦ θ z t) = D.thetaSpace)
    (hD : D.riemannForm.Nondegenerate) :
    Function.Bijective F := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨hE, -⟩ := (h'.pullback F hF).exists_ne_zero_forall_eq_mul_exp_mul h
    fun z ↦ h'.exists_ne_zero hs (F z)
  have hEF : D'.riemannForm.compl₁₂ (F.toLinearMap.restrictScalars ℝ)
      (F.toLinearMap.restrictScalars ℝ) = D.riemannForm := by
    ext x y
    simp [← hE]
  exact hD'.bijective_of_dualSubmodule_le
    (IsZLattice.span_top (K := ℝ) (L := L')) (hEF ▸ hD)
    (dualSubmodule_map_le_of_hasThetaCoordinates hs hu htrans h' hF hd h hspan)

omit [Fintype I] in
/-- **The preimage of `L'` under `F` is `L`.** In the situation of
`TauCeti.AlgebraicGeometry.bijective_of_hasThetaCoordinates`, but assuming only that the Riemann
form of `D` is nondegenerate, a vector `z` with `F z` in the lattice of `D'` lies in `L`. -/
theorem mem_of_apply_mem_of_hasThetaCoordinates [Finite I]
    [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {L' : Submodule ℤ W}
    [DiscreteTopology L'] [IsZLattice ℝ L'] {p : X ⟶ Spec (.of ℂ)} {N : InvertibleSheaf X}
    {s : I → Γ(N.obj, ⊤)} (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    {u : W → (Spec (.of ℂ) ⟶ X)} (hu : ∀ w, u w ≫ p = 𝟙 _)
    (htrans : ∀ b, ∃ T : X ⟶ X, ∀ w, u w ≫ T = u (w + b))
    {D' : AppellHumbertData L'} {θ' : W → I → ℂ} (h' : HasThetaCoordinates N.obj s u D' θ')
    {F : V →L[ℂ] W}
    (hF : Set.MapsTo F L L') (hd : Dense (⋃ z, Set.range (u (F z))))
    {D : AppellHumbertData L} {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s (u ∘ F) D θ)
    (hspan : Submodule.span ℂ (Set.range fun t z ↦ θ z t) = D.thetaSpace)
    (hD : D.riemannForm.Nondegenerate)
    {z : V} (hz : F z ∈ L') :
    z ∈ L := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨hE, -⟩ := (h'.pullback F hF).exists_ne_zero_forall_eq_mul_exp_mul h
    fun z ↦ h'.exists_ne_zero hs (F z)
  have key (x y : V) : D'.riemannForm (F x) (F y) = D.riemannForm x y := by
    rw [← hE]
    simp
  have := FiniteDimensional.complexToReal V
  rw [← D.riemannForm.dualSubmodule_flip_dualSubmodule_of_isZLattice hD L]
  intro y hy
  have hFy : F y ∈ D'.riemannForm.dualSubmodule L' :=
    dualSubmodule_map_le_of_hasThetaCoordinates hs hu htrans h' hF hd h hspan
      (by rintro _ ⟨l, hl, rfl⟩; simpa [key] using hy l hl)
  simpa [key] using hFy (F z) hz

end TauCeti.AlgebraicGeometry
