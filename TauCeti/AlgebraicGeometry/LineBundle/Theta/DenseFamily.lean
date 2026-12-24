/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Lift
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Bijective
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral

/-!
# Theta coordinates along a dense linear family of points

Let `X` be a reduced scheme over `Spec ℂ` and `N` a line bundle on `X` with sections `s t` without
common zero. Let `u : W → X(ℂ)` be a family of complex points along which the `s t` have theta
coordinates `θ'` of type `D'` for a full lattice `L'`, and suppose that every translation of the
parameter is induced by an endomorphism of `X`. Let `F : V → W` be complex linear with `u ∘ F`
dense in `X`, along which the `s t` have theta coordinates `θ` of a type `D` for a full lattice
`L` with `F L ⊆ L'`, spanning the theta functions of type `D`.

If `b ∈ W` pairs integrally with `F L` for the Riemann form of `D'`, the translated coordinates
`θ' (F z + b)` are, after normalisation, theta functions of type `D`, hence combinations of the
`θ' (F z)`; the combinations `σ` of the sections with these coefficients have, at the dense
points `u (F z)`, the coordinates of the sections at `u (F z + b)`. Two morphisms to projective
space that agree on a dense family of points of a reduced scheme are equal, so the projective map
of `σ` is that of `s` after the translation by `b`, and comparing the two theta coordinates of
`σ` along `u` shows that `b` pairs integrally with all of `L'`. As the Riemann forms of `D` and
`D'` agree along `F`, it follows that `F` is bijective when both Riemann forms are nondegenerate,
and that `F⁻¹ L' = L` when the Riemann form of `D` is nondegenerate.

## Main results

* `TauCeti.AlgebraicGeometry.nonvanishingLocus_sum_smul_eq_bot_of_dense`,
  `TauCeti.AlgebraicGeometry.sum_smul_eq_zero_of_dense`,
  `TauCeti.AlgebraicGeometry.sum_mul_eq_zero_of_dense`: relations among theta coordinates at a
  dense family of points hold for the sections (on a reduced scheme) and everywhere.
* `TauCeti.AlgebraicGeometry.iSup_nonvanishingLocus_sum_smul_eq_top`,
  `TauCeti.AlgebraicGeometry.exists_matrix_of_dense`: if the coordinates at two families, the
  second dense, are related by a matrix, so are the sections, and the combinations have no common
  zero.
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
  section of their quotient; here the translation itself is recovered from the projective map.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{0}} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : Submodule ℤ V} {I : Type} [Fintype I]

/-- **Combinations of sections that vanish on a dense family vanish nowhere.** If `θ` are theta
coordinates for the sections `s t` along a family of complex points over `Spec ℂ`, and
`∑ t, μ t * θ (x j) t = 0` at the points of a dense family, then the nonvanishing locus of
`∑ t, μ t • s t` is empty. -/
theorem nonvanishingLocus_sum_smul_eq_bot_of_dense {p : X ⟶ Spec (.of ℂ)}
    {N : InvertibleSheaf X} {s : I → Γ(N.obj, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
    (hφ : ∀ w, φ w ≫ p = 𝟙 _) {D : AppellHumbertData L} {θ : V → I → ℂ}
    (h : HasThetaCoordinates N.obj s φ D θ) {J : Type*} {x : J → V}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) (μ : I → ℂ) (hμ : ∀ j, ∑ t, μ t * θ (x j) t = 0) :
    N.obj.nonvanishingLocus (∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t) =
      ⊥ :=
  nonvanishingLocus_eq_bot_of_dense_of_isHomogeneousCoordinates_zero (x := fun j ↦ φ (x j))
    (t := fun _ : Unit ↦ ∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t)
    (fun j ↦ by
      have := h.isHomogeneousCoordinates_thetaEval (x j)
        (fun _ : Unit ↦ ∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t)
      simp only [h.thetaEval_sum_smul hφ, hμ, map_zero] at this
      exact this)
    hd ()

/-- **Combinations of sections that vanish on a dense family are zero.** On a reduced scheme, if
`θ` are theta coordinates for the sections `s t` along a family of complex points over `Spec ℂ`,
and `∑ t, μ t * θ (x j) t = 0` at the points of a dense family, then `∑ t, μ t • s t = 0`. -/
theorem sum_smul_eq_zero_of_dense [IsReduced X] {p : X ⟶ Spec (.of ℂ)} {N : InvertibleSheaf X}
    {s : I → Γ(N.obj, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)} (hφ : ∀ w, φ w ≫ p = 𝟙 _)
    {D : AppellHumbertData L} {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s φ D θ)
    {J : Type*} {x : J → V} (hd : Dense (⋃ j, Set.range (φ (x j)))) (μ : I → ℂ)
    (hμ : ∀ j, ∑ t, μ t * θ (x j) t = 0) :
    ∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ t) • s t = 0 :=
  (N.obj.nonvanishingLocus_eq_bot_iff _).1
    (nonvanishingLocus_sum_smul_eq_bot_of_dense hφ h hd μ hμ)

/-- **Relations among theta coordinates on a dense family hold everywhere.** If `θ` are theta
coordinates for sections along a family of complex points over `Spec ℂ`, and
`∑ t, μ t * θ (x j) t = 0` at the points of a dense family, then `∑ t, μ t * θ w t = 0` for all
`w`. -/
theorem sum_mul_eq_zero_of_dense {p : X ⟶ Spec (.of ℂ)} {N : InvertibleSheaf X}
    {s : I → Γ(N.obj, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)} (hφ : ∀ w, φ w ≫ p = 𝟙 _)
    {D : AppellHumbertData L} {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s φ D θ)
    {J : Type*} {x : J → V} (hd : Dense (⋃ j, Set.range (φ (x j)))) (μ : I → ℂ)
    (hμ : ∀ j, ∑ t, μ t * θ (x j) t = 0) (w : V) : ∑ t, μ t * θ w t = 0 := by
  rw [← h.thetaEval_sum_smul hφ]
  by_contra hne
  have := (h.preimage_nonvanishingLocus_eq_top_iff_thetaEval _ w).2 hne
  rw [nonvanishingLocus_sum_smul_eq_bot_of_dense hφ h hd μ hμ, Scheme.Hom.preimage_bot] at this
  exact bot_ne_top this

/-- **Combinations that recover the sections have no common zero.** Let `θ` be theta coordinates
for sections `s t` without common zero along a family of complex points over `Spec ℂ`. If at the
points of a dense family each `θ (x j) t` is a combination, with coefficients independent of `j`,
of the `∑ t', C a t' * θ (x j) t'`, then the sections `∑ t', C a t' • s t'` have no common zero. -/
theorem iSup_nonvanishingLocus_sum_smul_eq_top {κ : Type*} [Fintype κ] {p : X ⟶ Spec (.of ℂ)}
    {N : InvertibleSheaf X} {s : I → Γ(N.obj, ⊤)} (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    {φ : V → (Spec (.of ℂ) ⟶ X)} (hφ : ∀ w, φ w ≫ p = 𝟙 _) {D : AppellHumbertData L}
    {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s φ D θ) {J : Type*} {x : J → V}
    (hd : Dense (⋃ j, Set.range (φ (x j)))) {C : Matrix κ I ℂ}
    (hC : ∃ C' : Matrix I κ ℂ, ∀ j t, θ (x j) t = ∑ a, C' t a * ∑ t', C a t' * θ (x j) t') :
    ⨆ a, N.obj.nonvanishingLocus
      (∑ t, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (C a t) • s t) = ⊤ := by
  classical
  set c := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom
  set σ : κ → Γ(N.obj, ⊤) := fun a ↦ ∑ t, c (C a t) • s t with hσ_def
  obtain ⟨C', hC'⟩ := hC
  refine top_unique (hs.symm.le.trans (iSup_le fun t ↦ ?_))
  -- `s t - ∑ a, C' t a • σ a` has coordinates that vanish on the dense family
  have h0 := nonvanishingLocus_sum_smul_eq_bot_of_dense hφ h hd
    (fun t'' ↦ Pi.single (M := fun _ ↦ ℂ) t 1 t'' - ∑ a, C' t a * C a t'') fun j ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _, Finset.sum_sub_distrib]
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [sub_eq_zero, hC' j t]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hst : ∑ t'', c (Pi.single (M := fun _ ↦ ℂ) t 1 t'' - ∑ a, C' t a * C a t'') • s t'' =
      s t - ∑ a, c (C' t a) • σ a := by
    simp only [hσ_def, Finset.smul_sum, smul_smul, ← map_mul, map_sub, sub_smul,
      Finset.sum_sub_distrib, map_sum, Finset.sum_smul, Pi.single_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp
  rw [hst] at h0
  calc N.obj.nonvanishingLocus (s t)
      ≤ N.obj.nonvanishingLocus (s t - ∑ a, c (C' t a) • σ a) ⊔
          N.obj.nonvanishingLocus (∑ a, c (C' t a) • σ a) := by
        simpa using N.obj.nonvanishingLocus_add_le (s t - ∑ a, c (C' t a) • σ a)
          (∑ a, c (C' t a) • σ a)
    _ ≤ ⨆ a, N.obj.nonvanishingLocus (σ a) := by
        rw [h0, bot_sup_eq]
        exact Scheme.Modules.nonvanishingLocus_le_iSup_of_mem_span σ _
          (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- **Proportional coordinates at two families give a matrix of relations.** Let `θ` be theta
coordinates for sections along a family `φ` of complex points over `Spec ℂ`, and `x`, `y` two
families of parameters such that the points `φ (y j)` are dense. If
`∑ t, C a t * θ (x j) t = q j * θ (y j) a` with `q j ≠ 0`, then each `θ (x j) t` is a combination,
with coefficients independent of `j`, of the `∑ t', C a t' * θ (x j) t'`. -/
theorem exists_matrix_of_dense {p : X ⟶ Spec (.of ℂ)} {N : InvertibleSheaf X}
    {s : I → Γ(N.obj, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)} (hφ : ∀ w, φ w ≫ p = 𝟙 _)
    {D : AppellHumbertData L} {θ : V → I → ℂ} (h : HasThetaCoordinates N.obj s φ D θ)
    {J : Type*} {x y : J → V} (hy : Dense (⋃ j, Set.range (φ (y j)))) {C : Matrix I I ℂ}
    {q : J → ℂ} (hq0 : ∀ j, q j ≠ 0) (hq : ∀ j a, ∑ t, C a t * θ (x j) t = q j * θ (y j) a) :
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
    refine sum_mul_eq_zero_of_dense hφ h hy μ (fun j ↦ ?_) (x j)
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

/-- **A translation that is linear in theta coordinates pairs integrally with the lattice.** Let
`X` be a reduced scheme over `Spec ℂ`, `N` a line bundle on `X` with sections `s t` without common
zero, and `φ` a family of complex points of `X`, along which the `s t` have theta coordinates `θ`
of type `D`. Let `T` be an endomorphism of `X` that moves `φ w` to `φ (w + b)`, and `C` a complex
matrix such that, at the points `φ (x j)` of a dense family, the coordinates
`∑ t, C a t * θ (x j) t` are proportional to `θ (x j + b) a`. Then `b` lies in the dual of `L` for
the Riemann form of `D`. -/
theorem mem_dualSubmodule_of_forall_sum_mul_eq [IsReduced X] [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {p : X ⟶ Spec (.of ℂ)} {N : InvertibleSheaf X}
    {s : I → Γ(N.obj, ⊤)} (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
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
    iSup_nonvanishingLocus_sum_smul_eq_top hs hφ h hd (exists_matrix_of_dense hφ h hd' hq0 hq)
  -- the coefficient map is the base-ring map of `X` over `Spec ℂ`, which the points preserve
  have hc (w : V) : (φ w).appTop.hom.comp c = (Scheme.ΓSpecIso (.of ℂ)).inv.hom := by
    rw [← CommRingCat.hom_comp, Category.assoc, ← Scheme.Hom.comp_appTop, hφ, Scheme.Hom.id_appTop,
      Category.comp_id]
  -- the projective map of the `σ a` is that of the `s t` after `T`: they agree on dense points
  have hTσ : T ≫ N.projectiveMap s c hs = N.projectiveMap σ c hσ := by
    refine ext_of_dense_iUnion_range_of_isSeparated (terminal.from _) (terminal.hom_ext _ _)
      (fun j ↦ φ (x j)) hd fun j ↦ ?_
    rw [← Category.assoc, hT]
    refine (N.comp_projectiveMap_eq_of_isHomogeneousCoordinates c hσ N c hs
      (v := fun a ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ (x j + b) a)) (by rw [hc, hc]) ?_
      (h.isHomogeneousCoordinates _)).symm
    have := (h.matrix_sum hφ C).isHomogeneousCoordinates_mul (x j) (inv_ne_zero (hq0 j))
    simp only [hq, ← mul_assoc, inv_mul_cancel₀ (hq0 j), one_mul] at this
    exact this
  obtain ⟨Φ, hΦ, hΦs⟩ := N.exists_isSectionLift_of_comp_projectiveMap_eq N c c hσ hs T hTσ
  -- along `φ`, the `σ a = Φ (s a)` have the translated theta coordinates, of the twisted type
  have h₂ := HasThetaCoordinates.comp_isSectionLift (φ' := φ) hΦ
    (by simpa only [hT] using h.twistedTranslate b)
  rw [show Φ ∘ s = σ from funext hΦs] at h₂
  have hχ := h₂.semichar_eq (h.matrix_sum hφ C) (h₂.exists_ne_zero hσ)
  rw [← AppellHumbertData.riemannChar_eq_one_iff]
  simpa [AppellHumbertData.semichar_ofAddChar] using hχ

omit [Fintype I] in
/-- **Theta coordinates along a dense linear family give dual lattices.** In the situation of
`TauCeti.AlgebraicGeometry.bijective_of_hasThetaCoordinates`, a vector that pairs integrally with
the image `F L` for the Riemann form of `D'` pairs integrally with the whole lattice of `D'`. -/
theorem dualSubmodule_map_le_of_hasThetaCoordinates [IsReduced X] [Finite I]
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
reduced separated scheme over `Spec ℂ`, `N` a line bundle whose sections `s t` define a closed
immersion into projective space, and `u` a family of complex points of `X`, parametrized by `W`,
along which the `s t` have theta coordinates `θ'` of type `D'`, with nondegenerate Riemann form and
without common zero, and such that each translation of the parameter is induced by an
automorphism of `X`. Let `F : V → W` be complex linear, carrying `L` into the lattice of `D'`, with
`u ∘ F` dense, and suppose that along `u ∘ F` the `s t` have theta coordinates `θ` of a type `D`
with nondegenerate Riemann form, which span the theta functions of type `D`. Then `F` is
bijective. -/
theorem bijective_of_hasThetaCoordinates [IsReduced X] [Finite I]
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
`TauCeti.AlgebraicGeometry.bijective_of_hasThetaCoordinates`, a vector `z` with `F z` in the
lattice of `D'` lies in `L`. -/
theorem mem_of_apply_mem_of_hasThetaCoordinates [IsReduced X] [Finite I]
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
