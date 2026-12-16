/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
public import TauCeti.Geometry.Manifold.Instances.HopfManifold
import TauCeti.Analysis.Complex.Hartogs
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Contraction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Hopf manifolds have no holomorphic forms

Let `E` be a complex normed space of dimension `n ≥ 2` and `c` a unit of `ℂ` with `‖c‖ ≠ 1`. The
Hopf manifold `(E ∖ {0}) / ⟨c⟩` (`TauCeti.HopfManifold E c`) is a compact complex manifold of
dimension `n`. It carries no nonzero holomorphic `p`-form for `p ≥ 1`, with coefficients in any
complex normed space: a smooth form of type `(p,0)` whose `∂bar` vanishes is zero
(`TauCeti.SmoothForm.IsOfType.eq_zero_of_delBar_eq_zero_hopfManifold`). Equivalently, the
Dolbeault cohomology `H^(p,0)` vanishes (`TauCeti.dolbeaultCohomology.subsingleton_hopfManifold`).
For the primary Hopf surface `(ℂ² ∖ {0}) / (z ↦ 2z)` this gives the Hodge numbers
`h^(1,0) = h^(2,0) = 0` (`TauCeti.HopfSurface.finrank_dolbeaultCohomology_eq_zero`).

The proof pulls a holomorphic `p`-form `α` back to `E ∖ {0}` along the orbit projection. For
constant vectors `w₁, …, w_p` the coefficient `f(z) = α_z(w₁, …, w_p)` there is holomorphic
(`TauCeti.SmoothForm.IsOfType.mdifferentiable_apply_of_delBar_eq_zero`). Since `α` lives on the
quotient, its pullback is invariant under the dilation `z ↦ a z` for every `a ∈ ⟨c⟩`, and since it
is complex-linear in each argument this reads `f(z) = aᵖ f(a z)`. Choosing `‖a‖ < 1`, Hartogs'
theorem extends `f` across `0` and forces `f = 0`
(`TauCeti.eq_zero_of_forall_eq_pow_smul_apply_smul`). The hypothesis `n ≥ 2` is needed: for
`n = 1` the Hopf manifold `ℂ× / ⟨c⟩` is an elliptic curve, with the nonzero holomorphic one-form
induced by `dz / z`.

## Main results

* `TauCeti.SmoothForm.IsOfType.eq_zero_of_delBar_eq_zero_hopfManifold`: a `∂bar`-closed form of
  type `(p,0)`, `p ≠ 0`, on a Hopf manifold of dimension at least two vanishes.
* `TauCeti.dolbeaultCohomology.subsingleton_hopfManifold`: `H^(p,0)` of such a Hopf manifold
  vanishes for `p ≠ 0`.
* `TauCeti.HopfSurface.finrank_dolbeaultCohomology_eq_zero`: `h^(p,0) = 0` for `p ≠ 0` on the
  primary Hopf surface, in particular `h^(1,0) = 0`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Example 2.1.4
  (Hopf manifolds).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (4.7) (the Hopf
  surface and the failure of Hodge symmetry).
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace HopfManifold

section Punctured

variable {E : Type*} [NormedAddCommGroup E]

/-- The open subset `E ∖ {0}` of `E`. -/
private def punctured : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩

private theorem mem_punctured {y : E} : y ∈ punctured (E := E) ↔ y ≠ 0 := Iff.rfl

private theorem coe_ne_zero (z : punctured (E := E)) : (z : E) ≠ 0 := z.property

/-- A point of `E ∖ {0}`, as a nonzero vector. -/
private def toNonZero (z : punctured (E := E)) : {v : E // v ≠ 0} := ⟨z, coe_ne_zero z⟩

variable [NormedSpace ℂ E]

/-- The dilation `z ↦ a z` of `E ∖ {0}` by a unit `a`. -/
private def dilate (a : ℂˣ) (z : punctured (E := E)) : punctured (E := E) :=
  ⟨(a : ℂ) • (z : E), smul_ne_zero a.ne_zero (coe_ne_zero z)⟩

private theorem mdifferentiableAt_dilate (a : ℂˣ) (z : punctured (E := E)) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (dilate a) z := by
  refine TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.1 ?_
  -- The inclusion after the dilation is the dilation of `E` restricted to `E ∖ {0}`.
  change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun x : E ↦ (a : ℂ) • x) ∘ Subtype.val) z
  exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.2
    (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.const_smul (a : ℂ)))

private theorem mfderiv_dilate_apply (a : ℂˣ) (z : punctured (E := E)) (w : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (dilate a) z w = (a : ℂ) • w := by
  have hsmul : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : E ↦ (a : ℂ) • x) z w = (a : ℂ) • w := by
    have hd : HasFDerivAt (fun x : E ↦ (a : ℂ) • x) ((a : ℂ) • ContinuousLinearMap.id ℝ E)
        (z : E) := (hasFDerivAt_id _).const_smul _
    rw [mfderiv_eq_fderiv, hd.fderiv]
    -- The identifications of the tangent spaces of the model space `E` with `E` are the identity.
    rfl
  -- The inclusion after the dilation is the dilation of `E` restricted to `E ∖ {0}`, so both
  -- differentials agree with that of the dilation of `E`.
  exact (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := dilate a) w).symm.trans
    ((TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := fun x : E ↦ (a : ℂ) • x) w).trans
      hsmul)

variable [Nontrivial E]

omit [NormedSpace ℂ E] in
private theorem contMDiff_toNonZero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {n : ℕ∞ω} : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) n (toNonZero (E := E)) :=
  contMDiff_nonZero_iff.2 contMDiff_subtypeVal

/-- The derivative of the inclusion of `E ∖ {0}` into the nonzero vectors is surjective: both are
charted by their inclusion into `E`. -/
private theorem surjective_mfderiv_toNonZero (z : punctured (E := E)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (toNonZero (E := E)) z) := by
  -- The inclusion of the nonzero vectors into `E` is their chart at every point.
  have hval : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : {v : E // v ≠ 0} → E)
      (toNonZero z) := contMDiff_val_nonZero.mdifferentiableAt one_ne_zero
  have hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : {v : E // v ≠ 0} → E)
      (toNonZero z)) :=
    (isInvertible_mfderiv_chart (IsManifold.chart_mem_maximalAtlas (toNonZero z))
      (mem_chart_source E (toNonZero z))).injective
  have hcomp := mfderiv_comp z hval
    ((contMDiff_toNonZero (𝕜 := ℝ) (n := 1)).mdifferentiableAt one_ne_zero)
  intro w
  obtain ⟨u, hu⟩ := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) z).surjective
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : {v : E // v ≠ 0} → E) (toNonZero z) w)
  refine ⟨u, hinj ?_⟩
  rw [← hu, ← ContinuousLinearMap.comp_apply, ← hcomp]
  exact congrArg (· u) (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E)) z)

variable {c : ℂˣ}

variable (E c) in
/-- The orbit projection onto the Hopf manifold, read on the open subset `E ∖ {0}`. -/
private def mkPunctured : punctured (E := E) → HopfManifold E c := mk E c ∘ toNonZero

omit [Nontrivial E] in
private theorem surjective_mkPunctured : Surjective (mkPunctured E c) := fun x ↦ by
  obtain ⟨v, rfl⟩ := mk_surjective x
  exact ⟨⟨v, v.property⟩, rfl⟩

variable [LocallyCompactSpace E] [Fact (‖(c : ℂ)‖ ≠ 1)]

private theorem contMDiff_mkPunctured : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (mkPunctured E c) :=
  ((isLocalDiffeomorph_mk (E := E) (c := c) (n := ∞)).restrictScalars ℝ).contMDiff.comp
    contMDiff_toNonZero

private theorem isPseudoholomorphic_mkPunctured :
    IsPseudoholomorphic (ofComplexManifold E (punctured (E := E)))
      (ofComplexManifold E (HopfManifold E c)) (mkPunctured E c) :=
  isPseudoholomorphic_ofComplexManifold_iff.2 <|
    mdifferentiable_mk.comp (contMDiff_toNonZero.mdifferentiable one_ne_zero)

private theorem surjective_mfderiv_mkPunctured (z : punctured (E := E)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (mkPunctured E c) z) := by
  have hmk := (isLocalDiffeomorph_mk (E := E) (c := c) (n := 1)).restrictScalars ℝ
  rw [mkPunctured, mfderiv_comp z (hmk.contMDiff.mdifferentiableAt one_ne_zero)
    ((contMDiff_toNonZero (n := 1)).mdifferentiableAt one_ne_zero)]
  exact ((hmk.isInvertible_mfderiv one_ne_zero _).surjective).comp
    (surjective_mfderiv_toNonZero z)

/-- A form of type `(k,0)` pulled back from the Hopf manifold is homogeneous of degree `-k` under
the dilations by the powers of `c`: its value at `z` equals `aᵏ` times its value at `a z`. -/
private theorem mpullback_mkPunctured_apply_eq_pow_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {k : ℕ} {α : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) F k}
    (hα : α.IsOfType (ofComplexManifold E (HopfManifold E c)) k 0) {a : ℂˣ}
    (ha : a ∈ Subgroup.zpowers c) (z : punctured (E := E)) (w : Fin k → E) :
    (SmoothForm.mpullback _ contMDiff_mkPunctured α).val z w =
      (a : ℂ) ^ k • (SmoothForm.mpullback _ contMDiff_mkPunctured α).val (dilate a z) w := by
  -- Since `α` lives on the quotient, the value at `z` on `w` is the value at `a z` on `a w`.
  have hinv : (SmoothForm.mpullback _ contMDiff_mkPunctured α).val z w =
      (SmoothForm.mpullback _ contMDiff_mkPunctured α).val (dilate a z)
        (fun i ↦ (a : ℂ) • w i) := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    have hcomp : mkPunctured E c ∘ dilate (c ^ m) = mkPunctured E c :=
      funext fun y ↦ mk_zpow_smul m (toNonZero y)
    have h := mpullback_comp_at (F := F) (k := k) (mdifferentiableAt_dilate (c ^ m) z)
      ((contMDiff_mkPunctured.mdifferentiable (by simp)) _) α.val
    rw [hcomp] at h
    rw [SmoothForm.coe_mpullback, h]
    exact (TauCeti.mpullback_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (dilate (c ^ m)) _ z w).trans
      (congrArg _ (funext fun i ↦ mfderiv_dilate_apply (c ^ m) z (w i)))
  -- A form of type `(k,0)` is complex-linear in each argument.
  have hsmul {A : E [⋀^Fin k]→L[ℝ] F}
      (hA : A.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) k 0) :
      A (fun i ↦ (a : ℂ) • w i) = (a : ℂ) ^ k • A w := by
    rw [hA.map_smul_univ (fun _ ↦ (a : ℂ)) w, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have htype := (hα.mpullback contMDiff_mkPunctured isPseudoholomorphic_mkPunctured).apply
    (dilate a z)
  rw [toEndomorphism_ofComplexManifold] at htype
  exact hinv.trans (hsmul htype)

end Punctured

end HopfManifold

open HopfManifold

namespace SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [LocallyCompactSpace E] {c : ℂˣ} [Fact (‖(c : ℂ)‖ ≠ 1)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Hopf manifolds have no holomorphic forms.** On the Hopf manifold `(E ∖ {0}) / ⟨c⟩` of a
complex normed space `E` of dimension at least two, a smooth form of type `(p,0)`, `p ≠ 0`, whose
`∂bar` vanishes is zero. -/
theorem IsOfType.eq_zero_of_delBar_eq_zero_hopfManifold (hE : 2 ≤ Module.finrank ℂ E) {p : ℕ}
    (hp : p ≠ 0) {α : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) F p}
    (hα : α.IsOfType (ofComplexManifold E (HopfManifold E c)) p 0)
    (hd : (ofComplexManifold E (HopfManifold E c)).delBar α = 0) : α = 0 := by
  -- Pull `α` back to `E ∖ {0}`, where it has holomorphic coefficients.
  set η := SmoothForm.mpullback _ contMDiff_mkPunctured α
  have hη : η.IsOfType (ofComplexManifold E punctured) p 0 :=
    hα.mpullback _ isPseudoholomorphic_mkPunctured
  have hηd : (ofComplexManifold E punctured).delBar η = 0 := by
    rw [← mpullback_delBar _ _ isPseudoholomorphic_mkPunctured, hd, map_zero]
  -- A contraction `a ∈ ⟨c⟩`, with `‖a‖ < 1`.
  obtain ⟨d, hd₁, hdc⟩ := exists_one_lt_norm_zpowers_eq (Fact.out : ‖(c : ℂ)‖ ≠ 1)
  have hmem : d⁻¹ ∈ Subgroup.zpowers c := hdc ▸ inv_mem (Subgroup.mem_zpowers d)
  have hnorm : ‖((d⁻¹ : ℂˣ) : ℂ)‖ < 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact inv_lt_one_of_one_lt₀ hd₁
  -- Each coefficient, extended by `0` across the origin, vanishes off the origin.
  suffices h : ∀ (w : Fin p → E) (z : punctured (E := E)), η.val z w = 0 by
    refine mpullback_injective_of_surjective contMDiff_mkPunctured surjective_mkPunctured
      surjective_mfderiv_mkPunctured ?_
    rw [map_zero]
    exact Subtype.ext (funext fun z ↦ ContinuousAlternatingMap.ext fun w ↦ h w z)
  intro w z
  let f : E → F := Function.extend (Subtype.val : punctured (E := E) → E) (η.val · w) 0
  have hf (y : punctured (E := E)) : f y = η.val y w :=
    Subtype.val_injective.extend_apply _ _ y
  have hdiff (y : E) (hy : y ≠ 0) : DifferentiableAt ℂ f y := by
    refine mdifferentiableAt_iff_differentiableAt.1
      (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff
        (x := ⟨y, mem_punctured.2 hy⟩) |>.1 ?_)
    have hfc : f ∘ Subtype.val = fun y ↦ η.val y w := funext hf
    rw [hfc]
    exact hη.mdifferentiable_apply_of_delBar_eq_zero hηd w _
  have hhom (y : E) (hy : y ≠ 0) :
      f y = ((d⁻¹ : ℂˣ) : ℂ) ^ p • f (((d⁻¹ : ℂˣ) : ℂ) • y) :=
    (hf _).trans ((mpullback_mkPunctured_apply_eq_pow_smul hα hmem ⟨y, mem_punctured.2 hy⟩ w).trans
      (congrArg _ (hf (dilate d⁻¹ ⟨y, mem_punctured.2 hy⟩)).symm))
  rw [← hf]
  exact eq_zero_of_forall_eq_pow_smul_apply_smul hE hdiff hnorm hp hhom (coe_ne_zero z)

end SmoothForm

namespace dolbeaultCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [LocallyCompactSpace E] {c : ℂˣ} [Fact (‖(c : ℂ)‖ ≠ 1)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **`H^(p,0)` of a Hopf manifold vanishes.** On the Hopf manifold `(E ∖ {0}) / ⟨c⟩` of a complex
normed space `E` of dimension at least two, the Dolbeault cohomology `H^(p,0)` vanishes for
`p ≠ 0`. -/
theorem subsingleton_hopfManifold (hE : 2 ≤ Module.finrank ℂ E) {p : ℕ} (hp : p ≠ 0) :
    Subsingleton (dolbeaultCohomology E (HopfManifold E c) F p 0) := by
  refine (mkZeroEquiv (E := E) (M := HopfManifold E c) (F := F) p).toEquiv.subsingleton_congr.1
    ⟨fun φ ψ ↦ ?_⟩
  suffices h : ∀ φ : Dolbeault.closedForms E (HopfManifold E c) F p 0, φ = 0 by rw [h φ, h ψ]
  intro φ
  have hφ := ((ofComplexManifold E (HopfManifold E c)).mem_typeForms p 0 φ.val.val).1
    φ.val.property
  have hd := (Dolbeault.mem_closedForms p 0 φ.val).1 φ.property
  exact Subtype.ext (Subtype.ext (hφ.eq_zero_of_delBar_eq_zero_hopfManifold hE hp hd))

end dolbeaultCohomology

/-- **The Hodge numbers `h^(p,0)`, `p ≠ 0`, of the primary Hopf surface vanish**, for any complex
normed coefficient space `F`. For `F = ℂ` and `p = 1` this is `h^(1,0) = 0`: the Hopf surface has
no nonzero holomorphic one-form. -/
theorem HopfSurface.finrank_dolbeaultCohomology_eq_zero (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] {p : ℕ} (hp : p ≠ 0) :
    Module.finrank ℂ (dolbeaultCohomology (EuclideanSpace ℂ (Fin 2)) HopfSurface F p 0) = 0 :=
  have := dolbeaultCohomology.subsingleton_hopfManifold (E := EuclideanSpace ℂ (Fin 2))
    (c := Units.mk0 (2 : ℂ) two_ne_zero) (F := F) (by rw [finrank_euclideanSpace_fin]) hp
  Module.finrank_zero_of_subsingleton

end TauCeti
