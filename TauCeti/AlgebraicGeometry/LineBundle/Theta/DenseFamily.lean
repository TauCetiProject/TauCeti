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
import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates.Dense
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
`θ' (F z)`; the combinations `σ` of the sections with these coefficients have, at the dense points
`u (F z)`, coordinates proportional, with nonzero factors, to those of the sections at
`u (F z + b)`. Pulling the sections back along the translation, the cross products of the two
coordinate vectors are the coordinates of sections of a tensor product, which vanish at the dense
points and hence at every point (`TauCeti.AlgebraicGeometry.sum_mul_mul_eq_of_dense`). So the
`σ` have the translated coordinates along all of `u`, and comparing the two theta coordinates of `σ`
shows that `b` pairs integrally with all of `L'`, with no hypothesis on the Riemann forms. As the
Riemann forms of `D` and `D'` agree along `F`, it follows that `F` is bijective when both Riemann
forms are nondegenerate, and that `F⁻¹ L' = L` when the Riemann form of `D` is nondegenerate.

## Main results

* `TauCeti.AlgebraicGeometry.mem_dualSubmodule_of_forall_sum_mul_eq`: a translation that is linear
  in the theta coordinates pairs integrally with the lattice.
* `TauCeti.AlgebraicGeometry.dualSubmodule_map_le_of_hasThetaCoordinates`: every vector that
  pairs integrally with `F L` pairs integrally with `L'`.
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

variable {X : Scheme.{0}} {I : Type*} [Fintype I] {p : X ⟶ Spec (.of ℂ)}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-- **A translation that is linear in theta coordinates pairs integrally with the lattice.** Let
`X` be a scheme over `Spec ℂ`, `N` a line bundle on `X` with sections `s t` without common zero,
and `φ` a family of complex points of `X`, along which the `s t` have theta coordinates `θ` of
type `D`. Let `T` be an endomorphism of `X` that moves `φ w` to `φ (w + b)`, and `C` a complex
matrix such that, at the points `φ (x j)` of a dense family, the coordinates
`∑ t, C a t * θ (x j) t` are a nonzero multiple of `θ (x j + b) a`, with a factor independent of
`a`. Then `b` lies in the dual of `L` for the Riemann form of `D`. -/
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
