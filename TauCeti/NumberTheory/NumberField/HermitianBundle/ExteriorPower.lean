/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.GramForm
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange

import TauCeti.LinearAlgebra.ExteriorPower.Localization

/-!
# Exterior powers and determinants of hermitian vector bundles

For a hermitian metric `h` on an `𝓞 K`-module `E`, the exterior power
`⋀ⁿ E` carries the metric whose form at each complex embedding `σ` is the Gram form of `h_σ` on
the complex fibre `(⋀ⁿ E)_σ = ⋀ⁿ_ℂ E_σ`, identified by
`NumberField.ComplexEmbedding.Codomain.exteriorPowerEquiv`; the Gram form is
`(innerₛₗ ℂ).sesqExteriorPower n`. On decomposable vectors it is the Gram determinant

  `(⋀ⁿ h)_σ(x₁ ∧ ⋯ ∧ xₙ, y₁ ∧ ⋯ ∧ yₙ) = det (h_σ(xᵢ, yⱼ))`,

and these values determine it. The top exterior power of a hermitian vector bundle `Ē` of rank `r`
is the hermitian line `det Ē = Λʳ Ē`, the input for defining the Arakelov degree of a hermitian
vector bundle of higher rank.

## Main definitions

* `TauCeti.HermitianMetric.exteriorPower`: the metric on `⋀ⁿ E`.
* `TauCeti.HermitianMetric.IsometryEquiv.exteriorPower`: the isometry `⋀ⁿ E ≅ ⋀ⁿ F` induced by an
  isometry `E ≅ F`.
* `TauCeti.HermitianBundle.exteriorPower`, `TauCeti.HermitianBundle.det`: the exterior powers
  `Λⁿ Ē`, of rank `(rank Ē).choose n`, and the determinant `det Ē = Λ^{rank Ē} Ē`, a hermitian
  line.

## Main results

* `TauCeti.HermitianMetric.exteriorPower_form_tmul_ιMulti`: the Gram-determinant formula.
* `TauCeti.HermitianMetric.ext_ιMulti`: metrics on `⋀ⁿ E` are determined by their values on
  decomposable vectors.
* `TauCeti.HermitianMetric.form_tmul_map_tmul_map_eq_mul_of_ιMulti`: a form pulled back to
  `⋀ⁿ E` is a multiple of the form of a metric once it is so on decomposable vectors.
* `TauCeti.HermitianMetric.exteriorPower_rescale`: `⋀ⁿ (Ē(c)) = (⋀ⁿ Ē)(n c)`.
* `TauCeti.HermitianBundle.rank_det`: the determinant of a hermitian vector bundle is a line.
* `TauCeti.HermitianBundle.instInvertibleDet`: the determinant of a hermitian vector bundle is an
  invertible module.
* `TauCeti.HermitianMetric.isometryEquivExteriorPowerBaseChange`: the canonical comparison
  `TauCeti.exteriorPower.equivBaseChange` preserves the Gram metrics after scalar extension.
* `TauCeti.HermitianBundle.isometryEquivDetBaseChange`: the top-degree exterior-power comparison and
  `TauCeti.HermitianBundle.rank_baseChange` identify the determinant before and after base change.
  The formula `TauCeti.HermitianBundle.isometryEquivDetBaseChange_tmul_ιMulti` computes this
  isometry on pure wedges.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.2–A.3.
* P. Deligne, *Preuves des conjectures de Tate et de Shafarevitch*, Séminaire Bourbaki 616,
  §2.1.
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate ComplexOrder

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

namespace HermitianMetric

variable {K : Type*} [Field K]
variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
variable (h : HermitianMetric K E)

section Gram

/-- The complex fibre of `E` at `σ` as a normed group, with the norm of `h_σ`. -/
private abbrev fiberNormedAddCommGroup (σ : K →+* ℂ) : NormedAddCommGroup (Codomain σ ⊗[𝓞 K] E) :=
  (h.toCore σ).toNormedAddCommGroup

/-- The complex fibre of `E` at `σ` as an inner product space, with the inner product `h_σ`. -/
private abbrev fiberInnerProductSpace (σ : K →+* ℂ) :
    letI := h.fiberNormedAddCommGroup σ
    InnerProductSpace ℂ (Codomain σ ⊗[𝓞 K] E) :=
  .ofCore (h.toCore σ).toCore

/-- The Gram form of `h_σ` on the `n`-th complex exterior power of the complex fibre of `E`.
This definition and the lemmas below about it all install the same fibre instances
`fiberNormedAddCommGroup` and `fiberInnerProductSpace`, so the Gram-form lemmas apply to it as
stated. -/
private def fiberGram (σ : K →+* ℂ) (n : ℕ) :
    ⋀[ℂ]^n (Codomain σ ⊗[𝓞 K] E) →ₗ⋆[ℂ] ⋀[ℂ]^n (Codomain σ ⊗[𝓞 K] E) →ₗ[ℂ] ℂ :=
  letI := h.fiberNormedAddCommGroup σ
  letI := h.fiberInnerProductSpace σ
  (innerₛₗ ℂ).sesqExteriorPower n

private theorem fiberGram_ιMulti_ιMulti (σ : K →+* ℂ) {n : ℕ}
    (u v : Fin n → Codomain σ ⊗[𝓞 K] E) :
    h.fiberGram σ n (exteriorPower.ιMulti ℂ n u) (exteriorPower.ιMulti ℂ n v) =
      (Matrix.of fun i j ↦ h.form σ (u i) (v j)).det := by
  let _ := h.fiberNormedAddCommGroup σ
  let _ := h.fiberInnerProductSpace σ
  refine ((innerₛₗ ℂ).sesqExteriorPower_ιMulti_ιMulti n u v).trans ?_
  -- The inner product of the local inner product space is the form `h_σ`.
  simp only [innerₛₗ_apply_apply, ← h.inner_toCore]

private theorem isSymm_fiberGram (σ : K →+* ℂ) (n : ℕ) : (h.fiberGram σ n).IsSymm :=
  letI := h.fiberNormedAddCommGroup σ
  letI := h.fiberInnerProductSpace σ
  exteriorPower.isSymm_sesqExteriorPower_innerₛₗ n

private theorem fiberGram_self_pos (σ : K →+* ℂ) {n : ℕ} {u : ⋀[ℂ]^n (Codomain σ ⊗[𝓞 K] E)}
    (hu : u ≠ 0) : 0 < h.fiberGram σ n u u :=
  letI := h.fiberNormedAddCommGroup σ
  letI := h.fiberInnerProductSpace σ
  exteriorPower.sesqExteriorPower_innerₛₗ_self_pos hu

/-- The Gram form at `σ` on vectors `1 ⊗ (x₁ ∧ ⋯ ∧ xₙ)` of the complex fibre of `⋀ⁿ E`. -/
private theorem fiberGram_exteriorPowerEquiv_tmul_ιMulti (σ : K →+* ℂ) {n : ℕ}
    (x y : Fin n → E) :
    h.fiberGram σ n (Codomain.exteriorPowerEquiv σ E n (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x))
        (Codomain.exteriorPowerEquiv σ E n (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n y)) =
      (Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ x i) (1 ⊗ₜ y j)).det := by
  simp only [Codomain.exteriorPowerEquiv_tmul_ιMulti, map_one, one_smul, fiberGram_ιMulti_ιMulti]

/-- The Gram forms at complex conjugate embeddings are complex conjugate on `⋀ⁿ E`. -/
private theorem fiberGram_conjugate (σ : K →+* ℂ) {n : ℕ} (x y : ⋀[𝓞 K]^n E) :
    h.fiberGram (conjugate σ) n (Codomain.exteriorPowerEquiv _ E n (1 ⊗ₜ x))
        (Codomain.exteriorPowerEquiv _ E n (1 ⊗ₜ y)) =
      conj (h.fiberGram σ n (Codomain.exteriorPowerEquiv σ E n (1 ⊗ₜ x))
        (Codomain.exteriorPowerEquiv σ E n (1 ⊗ₜ y))) := by
  induction exteriorPower.mem_span_ιMulti x using Submodule.span_induction generalizing y with
  | mem _ hx =>
    obtain ⟨a, rfl⟩ := hx
    induction exteriorPower.mem_span_ιMulti y using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [fiberGram_exteriorPowerEquiv_tmul_ιMulti, fiberGram_exteriorPowerEquiv_tmul_ιMulti,
        RingHom.map_det]
      congr 1
      ext i j
      simp [h.form_conjugate_tmul]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | smul a _ _ hy =>
      simp only [Codomain.tmul_smul, map_smul, smul_eq_mul, hy, map_mul, conjugate_coe_eq]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
  | smul a _ _ hx =>
    simp only [Codomain.tmul_smul, map_smul, LinearMap.map_smulₛₗ₂, smul_eq_mul, hx, map_mul,
      conjugate_coe_eq, Complex.conj_conj]

end Gram

/-- The **exterior power** of a hermitian metric `h` on `E`: the metric on `⋀ⁿ E` whose form at
`σ` is the Gram form of `h_σ` on the complex fibre `(⋀ⁿ E)_σ = ⋀ⁿ_ℂ E_σ`, determined by
`(⋀ⁿ h)_σ(x₁ ∧ ⋯ ∧ xₙ, y₁ ∧ ⋯ ∧ yₙ) = det (h_σ(xᵢ, yⱼ))`
(`TauCeti.HermitianMetric.exteriorPower_form_tmul_ιMulti`). -/
def exteriorPower (n : ℕ) : HermitianMetric K (⋀[𝓞 K]^n E) where
  form σ := (h.fiberGram σ n ∘ₛₗ (Codomain.exteriorPowerEquiv σ E n).toLinearMap).compl₂
    (Codomain.exteriorPowerEquiv σ E n).toLinearMap
  isSymm_form σ := LinearMap.isSymm_def.mpr fun _ _ ↦ (h.isSymm_fiberGram σ n).eq _ _
  form_self_pos σ _ hu :=
    h.fiberGram_self_pos σ ((Codomain.exteriorPowerEquiv σ E n).map_ne_zero_iff.mpr hu)
  form_conjugate_tmul σ x y := h.fiberGram_conjugate σ x y

/-- The form of `⋀ⁿ h` is the Gram form of `h_σ` read through `Codomain.exteriorPowerEquiv`;
this unfolds the definition of `exteriorPower`. -/
private theorem exteriorPower_form_apply (σ : K →+* ℂ) {n : ℕ}
    (u v : Codomain σ ⊗[𝓞 K] ⋀[𝓞 K]^n E) :
    (h.exteriorPower n).form σ u v =
      h.fiberGram σ n (Codomain.exteriorPowerEquiv σ E n u)
        (Codomain.exteriorPowerEquiv σ E n v) :=
  (rfl)

/-- **The Gram-determinant formula**:
`(⋀ⁿ h)_σ(x₁ ∧ ⋯ ∧ xₙ, y₁ ∧ ⋯ ∧ yₙ) = det (h_σ(xᵢ, yⱼ))`. -/
@[simp]
theorem exteriorPower_form_tmul_ιMulti (σ : K →+* ℂ) {n : ℕ} (x y : Fin n → E) :
    (h.exteriorPower n).form σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x)
        (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n y) =
      (Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ x i) (1 ⊗ₜ y j)).det := by
  rw [exteriorPower_form_apply, fiberGram_exteriorPowerEquiv_tmul_ιMulti]

/-- The Gram-determinant formula on the whole complex fibre: for vectors `uᵢ, vⱼ` of the complex
fibre of `E` at `σ`, the form of `⋀ⁿ h` on the elements of the complex fibre of `⋀ⁿ E`
corresponding to `u₁ ∧ ⋯ ∧ uₙ` and `v₁ ∧ ⋯ ∧ vₙ` is `det (h_σ(uᵢ, vⱼ))`. -/
theorem exteriorPower_form_exteriorPowerEquiv_symm_ιMulti (σ : K →+* ℂ) {n : ℕ}
    (u v : Fin n → Codomain σ ⊗[𝓞 K] E) :
    (h.exteriorPower n).form σ
        ((Codomain.exteriorPowerEquiv σ E n).symm (exteriorPower.ιMulti ℂ n u))
        ((Codomain.exteriorPowerEquiv σ E n).symm (exteriorPower.ιMulti ℂ n v)) =
      (Matrix.of fun i j ↦ h.form σ (u i) (v j)).det := by
  rw [exteriorPower_form_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    fiberGram_ιMulti_ιMulti]

/-- The squared norm of `1 ⊗ (x₁ ∧ ⋯ ∧ xₙ)` is the Gram determinant `det (h_σ(xᵢ, xⱼ))`. -/
theorem norm_exteriorPower_tmul_ιMulti_sq (σ : K →+* ℂ) {n : ℕ} (x : Fin n → E) :
    (h.exteriorPower n).norm σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x) ^ 2 =
      (Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ x i) (1 ⊗ₜ x j)).det.re := by
  rw [norm_sq, exteriorPower_form_tmul_ιMulti]

/-- Let `g` be a metric on `⋀ⁿ E` and `g'` a metric on `F`. If the form of `g'`, pulled back along
linear maps `f, f' : ⋀ⁿ E → F` in its two arguments, is `c` times the form of `g` on
decomposable vectors, then it is so on all of `⋀ⁿ E`. -/
theorem form_tmul_map_tmul_map_eq_mul_of_ιMulti {n : ℕ} {g : HermitianMetric K (⋀[𝓞 K]^n E)}
    {g' : HermitianMetric K F} (f f' : ⋀[𝓞 K]^n E →ₗ[𝓞 K] F) (σ : K →+* ℂ) (c : ℂ)
    (hf : ∀ a b : Fin n → E,
      g'.form σ (1 ⊗ₜ f (exteriorPower.ιMulti (𝓞 K) n a))
          (1 ⊗ₜ f' (exteriorPower.ιMulti (𝓞 K) n b)) =
        c * g.form σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n a)
          (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n b))
    (x y : ⋀[𝓞 K]^n E) :
    g'.form σ (1 ⊗ₜ f x) (1 ⊗ₜ f' y) = c * g.form σ (1 ⊗ₜ x) (1 ⊗ₜ y) := by
  exact form_tmul_map_tmul_map_eq_mul_of_span_eq_top f f' σ c
    (exteriorPower.ιMulti_span (𝓞 K) n E) hf x y

/-- The forms of a metric on `⋀ⁿ E` and of a metric on `F`, pulled back along a linear map
`f : ⋀ⁿ E → F`, agree on all of `⋀ⁿ E` once they agree on decomposable vectors. -/
theorem form_tmul_map_eq_of_ιMulti {n : ℕ} {g : HermitianMetric K (⋀[𝓞 K]^n E)}
    {g' : HermitianMetric K F} (f : ⋀[𝓞 K]^n E →ₗ[𝓞 K] F) (σ : K →+* ℂ)
    (hf : ∀ a b : Fin n → E,
      g'.form σ (1 ⊗ₜ f (exteriorPower.ιMulti (𝓞 K) n a))
          (1 ⊗ₜ f (exteriorPower.ιMulti (𝓞 K) n b)) =
        g.form σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n a) (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n b))
    (x y : ⋀[𝓞 K]^n E) :
    g'.form σ (1 ⊗ₜ f x) (1 ⊗ₜ f y) = g.form σ (1 ⊗ₜ x) (1 ⊗ₜ y) := by
  simpa using form_tmul_map_tmul_map_eq_mul_of_ιMulti f f σ 1 (by simpa using hf) x y

/-- Two hermitian metrics on `⋀ⁿ E` are equal when their forms agree on decomposable vectors. -/
theorem ext_ιMulti {n : ℕ} {g g' : HermitianMetric K (⋀[𝓞 K]^n E)}
    (hg : ∀ σ (a b : Fin n → E),
      g.form σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n a) (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n b) =
        g'.form σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n a) (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n b)) :
    g = g' :=
  ext_tmul _ fun σ x y ↦
    (form_tmul_map_eq_of_ιMulti LinearMap.id σ (fun a b ↦ (hg σ a b).symm) x y).symm

/-- Rescaling the metric by `c` rescales its `n`-th exterior power by `n c`: the norm of a
decomposable `n`-vector is multiplied by `e^{-n c}`. -/
theorem exteriorPower_rescale (c : ℝ) (n : ℕ) :
    (h.rescale c).exteriorPower n = (h.exteriorPower n).rescale (n * c) := by
  refine ext_ιMulti fun σ a b ↦ ?_
  have hmat : (Matrix.of fun i j ↦ (h.rescale c).form σ (1 ⊗ₜ a i) (1 ⊗ₜ b j)) =
      ((Real.exp (-2 * c) : ℝ) : ℂ) • Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ a i) (1 ⊗ₜ b j) := by
    ext i j
    simp
  rw [exteriorPower_form_tmul_ιMulti, rescale_form_apply, exteriorPower_form_tmul_ιMulti, hmat,
    Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, ← Real.exp_natCast_mul,
    show (n : ℝ) * (-2 * c) = -2 * (n * c) by ring]

/-- The zeroth exterior power of any hermitian metric is the trivial line: `⋀⁰ E ≅ Ō_K` through
`exteriorPower.zeroEquiv`. -/
def isometryEquivExteriorPowerZero [NumberField K] :
    IsometryEquiv (h.exteriorPower 0) (trivial K) where
  toLinearEquiv := exteriorPower.zeroEquiv (𝓞 K) E
  form_tmul σ := form_tmul_map_eq_of_ιMulti _ σ fun a b ↦ by
    simp [Matrix.det_fin_zero]

@[simp]
theorem isometryEquivExteriorPowerZero_apply [NumberField K] (x : ⋀[𝓞 K]^0 E) :
    h.isometryEquivExteriorPowerZero x = exteriorPower.zeroEquiv (𝓞 K) E x :=
  (rfl)

/-- The first exterior power of a hermitian metric is the metric itself: `⋀¹ E ≅ E` through
`exteriorPower.oneEquiv`. -/
def isometryEquivExteriorPowerOne : IsometryEquiv (h.exteriorPower 1) h where
  toLinearEquiv := exteriorPower.oneEquiv (𝓞 K) E
  form_tmul σ := form_tmul_map_eq_of_ιMulti _ σ fun a b ↦ by
    simp [Matrix.det_unique]

@[simp]
theorem isometryEquivExteriorPowerOne_apply (x : ⋀[𝓞 K]^1 E) :
    h.isometryEquivExteriorPowerOne x = exteriorPower.oneEquiv (𝓞 K) E x :=
  (rfl)

section BaseChange

variable {L : Type*} [Field L] [Algebra K L]

/-- Extension of scalars commutes isometrically with exterior powers. The underlying
equivalence is the canonical exterior-power comparison for scalar extension. -/
def isometryEquivExteriorPowerBaseChange (n : ℕ) :
    IsometryEquiv ((h.exteriorPower n).baseChange (L := L)) (h.baseChange.exteriorPower n) where
  toLinearEquiv := (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n (R := 𝓞 K) (M := E)).symm
  form_tmul τ x y := by
    let W := ⋀[𝓞 K]^n E
    let v (a : Fin n → E) : Codomain τ ⊗[𝓞 L] (𝓞 L ⊗[𝓞 K] W) :=
      1 ⊗ₜ ((1 : 𝓞 L) ⊗ₜ exteriorPower.ιMulti (𝓞 K) n a)
    have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
      have hw := span_one_tmul_eq_top (A := 𝓞 L) (exteriorPower.ιMulti_span (𝓞 K) n E)
      -- `Codomain τ` and `ℂ` act on the fibre by the same scalar action.
      exact span_one_tmul_eq_top (A := Codomain τ) hw
    let e := (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n (R := 𝓞 K) (M := E)).symm
    let f := (e.toLinearMap.baseChange (Codomain τ)).restrictScalars ℂ
    have he (a : Fin n → E) :
        e ((1 : 𝓞 L) ⊗ₜ exteriorPower.ιMulti (𝓞 K) n a) =
          exteriorPower.ιMulti (𝓞 L) n (fun i ↦ (1 : 𝓞 L) ⊗ₜ a i) :=
      (TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti (𝓞 L) 1 a).trans (one_smul _ _)
    have hform : (((h.baseChange.exteriorPower n).form τ).comp f).compl₂ f =
        ((h.exteriorPower n).baseChange (L := L)).form τ := by
      apply LinearMap.ext_on_range hspan
      intro a
      apply LinearMap.ext_on_range hspan
      intro b
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, v, f,
        LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, he,
        exteriorPower_form_tmul_ιMulti, baseChange_form_tmul_tmul, map_one, one_mul]
    have hxy := DFunLike.congr_fun (DFunLike.congr_fun hform (1 ⊗ₜ x)) (1 ⊗ₜ y)
    simpa only [f, e, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap] using hxy

/-- The underlying linear equivalence is the scalar-extension comparison for exterior powers. -/
@[simp]
theorem toLinearEquiv_isometryEquivExteriorPowerBaseChange (n : ℕ) :
    (h.isometryEquivExteriorPowerBaseChange (L := L) n).toLinearEquiv =
      (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n (R := 𝓞 K) (M := E)).symm :=
  (rfl)

/-- The exterior-power isometry sends a tensor of a wedge to the scaled wedge of the images. -/
@[simp]
theorem isometryEquivExteriorPowerBaseChange_tmul_ιMulti (n : ℕ) (a : 𝓞 L) (x : Fin n → E) :
    h.isometryEquivExteriorPowerBaseChange n (a ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x) =
      a • exteriorPower.ιMulti (𝓞 L) n (fun i ↦ (1 : 𝓞 L) ⊗ₜ x i) :=
  TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti (𝓞 L) a x

end BaseChange

/-- Equal exterior degrees give canonically isometric exterior power metrics. -/
def isometryEquivExteriorPowerOfEq {n m : ℕ} (hnm : n = m) :
    IsometryEquiv (h.exteriorPower n) (h.exteriorPower m) where
  toLinearEquiv := LinearEquiv.ofEq _ _ (congrArg (⋀[𝓞 K]^· E) hnm)
  form_tmul σ x y := by
    subst m
    rw [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply]

/-- The underlying linear equivalence identifies exterior powers of equal degree. -/
@[simp]
theorem toLinearEquiv_isometryEquivExteriorPowerOfEq {n m : ℕ} (hnm : n = m) :
    (h.isometryEquivExteriorPowerOfEq hnm).toLinearEquiv =
      LinearEquiv.ofEq _ _ (congrArg (⋀[𝓞 K]^· E) hnm) :=
  (rfl)

/-- The identification renumbers the factors of a decomposable vector by the degree equality. -/
@[simp]
theorem isometryEquivExteriorPowerOfEq_apply_ιMulti {n m : ℕ} (hnm : n = m)
    (x : Fin n → E) :
    h.isometryEquivExteriorPowerOfEq hnm (exteriorPower.ιMulti (𝓞 K) n x) =
      exteriorPower.ιMulti (𝓞 K) m (x ∘ Fin.cast hnm.symm) := by
  rw [← IsometryEquiv.coe_toLinearEquiv, toLinearEquiv_isometryEquivExteriorPowerOfEq,
    exteriorPower.ofEq_ιMulti hnm]

namespace IsometryEquiv

variable {h} {h' : HermitianMetric K F}

/-- The isometry `⋀ⁿ E ≅ ⋀ⁿ F` induced by an isometry `e : E ≅ F`, sending
`x₁ ∧ ⋯ ∧ xₙ` to `e x₁ ∧ ⋯ ∧ e xₙ`. -/
def exteriorPower (e : IsometryEquiv h h') (n : ℕ) :
    IsometryEquiv (h.exteriorPower n) (h'.exteriorPower n) where
  toLinearEquiv := e.toLinearEquiv.exteriorPower n
  form_tmul σ := form_tmul_map_eq_of_ιMulti _ σ fun a b ↦ by
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.exteriorPower_apply_ιMulti,
      exteriorPower_form_tmul_ιMulti, Function.comp_apply, coe_toLinearEquiv, form_tmul_map]

/-- The induced exterior-power isometry has the usual exterior-power linear equivalence. -/
@[simp]
theorem toLinearEquiv_exteriorPower (e : IsometryEquiv h h') (n : ℕ) :
    (e.exteriorPower n).toLinearEquiv = e.toLinearEquiv.exteriorPower n :=
  (rfl)

@[simp]
theorem exteriorPower_apply_ιMulti (e : IsometryEquiv h h') {n : ℕ} (a : Fin n → E) :
    e.exteriorPower n (_root_.exteriorPower.ιMulti (𝓞 K) n a) =
      _root_.exteriorPower.ιMulti (𝓞 K) n (e ∘ a) :=
  LinearEquiv.exteriorPower_apply_ιMulti _ n a

end IsometryEquiv

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K]

/-- The **`n`-th exterior power** `Λⁿ Ē` of a hermitian vector bundle: the module `⋀ⁿ Ē` with the
exterior power metric. -/
@[expose] def exteriorPower (Ē : HermitianBundle.{u, v} K) (n : ℕ) :
    HermitianBundle.{u, max u v} K where
  carrier := ⋀[𝓞 K]^n Ē
  metric := Ē.metric.exteriorPower n

theorem exteriorPower_metric (Ē : HermitianBundle.{u, v} K) (n : ℕ) :
    (Ē.exteriorPower n).metric = Ē.metric.exteriorPower n :=
  (rfl)

/-- The rank of `Λⁿ Ē` is `(rank Ē).choose n`. -/
@[simp]
theorem rank_exteriorPower (Ē : HermitianBundle.{u, v} K) (n : ℕ) :
    (Ē.exteriorPower n).rank = Ē.rank.choose n := by
  rw [rank_eq_finrank_tensorProduct, rank_eq_finrank_tensorProduct]
  exact ((TensorProduct.isBaseChange (𝓞 K) Ē K).exteriorPowerEquiv n).finrank_eq.trans
    (exteriorPower.finrank_eq (R := K) (M := K ⊗[𝓞 K] Ē) (n := n))

/-- The **determinant** `det Ē = Λ^{rank Ē} Ē` of a hermitian vector bundle, a hermitian line
(`TauCeti.HermitianBundle.rank_det`). -/
@[expose] def det (Ē : HermitianBundle.{u, v} K) : HermitianBundle.{u, max u v} K :=
  Ē.exteriorPower Ē.rank

theorem det_def (Ē : HermitianBundle.{u, v} K) : Ē.det = Ē.exteriorPower Ē.rank :=
  (rfl)

/-- The determinant of a hermitian vector bundle has rank one. -/
@[simp]
theorem rank_det (Ē : HermitianBundle.{u, v} K) : Ē.det.rank = 1 := by
  rw [det_def, rank_exteriorPower, Nat.choose_self]

/-- **The determinant of a hermitian vector bundle is invertible**: the top exterior power of a
finite projective module of constant rank over the domain `𝓞 K`. -/
instance instInvertibleDet (E : HermitianBundle.{u, v} K) : Module.Invertible (𝓞 K) E.det :=
  exteriorPower.invertible_of_rankAtStalk_eq fun p ↦ by
    rw [Module.rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank, rank_def]

variable {L : Type*} [Field L] [Algebra K L]

/-- The determinant of a hermitian vector bundle commutes isometrically with base change.
The comparison is the scalar-extension equivalence in top degree, reindexed by rank
invariance. -/
def isometryEquivDetBaseChange (E : HermitianBundle K) :
    HermitianMetric.IsometryEquiv (E.det.baseChange (L := L)).metric
      (E.baseChange.det).metric where
  toLinearEquiv :=
    (E.metric.isometryEquivExteriorPowerBaseChange (L := L) E.rank).toLinearEquiv.trans <|
      LinearEquiv.ofEq _ _ (congrArg (⋀[𝓞 L]^· (𝓞 L ⊗[𝓞 K] E))
        (E.rank_baseChange (L := L)).symm)
  form_tmul τ x y := by
    have form_ofEq (m : ℕ) (hm : E.rank = m)
        (u v : ⋀[𝓞 L]^E.rank (𝓞 L ⊗[𝓞 K] E)) :
        ((E.metric.baseChange (L := L)).exteriorPower m).form τ
          (1 ⊗ₜ LinearEquiv.ofEq _ _
            (congrArg (⋀[𝓞 L]^· (𝓞 L ⊗[𝓞 K] E)) hm) u)
          (1 ⊗ₜ LinearEquiv.ofEq _ _
            (congrArg (⋀[𝓞 L]^· (𝓞 L ⊗[𝓞 K] E)) hm) v) =
        (E.metric.baseChange.exteriorPower E.rank).form τ (1 ⊗ₜ u) (1 ⊗ₜ v) := by
      subst m
      rfl
    let e := E.metric.isometryEquivExteriorPowerBaseChange (L := L) E.rank
    exact (form_ofEq _ (E.rank_baseChange (L := L)).symm (e x) (e y)).trans (e.form_tmul τ x y)

/-- The underlying determinant comparison is the exterior-power comparison
in top degree, reindexed by rank invariance. -/
@[simp]
theorem toLinearEquiv_isometryEquivDetBaseChange (E : HermitianBundle K) :
    (E.isometryEquivDetBaseChange (L := L)).toLinearEquiv =
      (E.metric.isometryEquivExteriorPowerBaseChange (L := L) E.rank).toLinearEquiv.trans
        (LinearEquiv.ofEq _ _ (congrArg (⋀[𝓞 L]^· (𝓞 L ⊗[𝓞 K] E))
          (E.rank_baseChange (L := L)).symm)) :=
  (rfl)

/-- On a tensor of a top wedge, the determinant isometry wedges the base-changed vectors in
the same order. -/
@[simp]
theorem isometryEquivDetBaseChange_tmul_ιMulti (E : HermitianBundle K) (a : 𝓞 L)
    (x : Fin E.rank → E) :
    E.isometryEquivDetBaseChange (a ⊗ₜ exteriorPower.ιMulti (𝓞 K) E.rank x) =
      a • exteriorPower.ιMulti (𝓞 L) (E.baseChange (L := L)).rank
        (fun i ↦ (1 : 𝓞 L) ⊗ₜ x (Fin.cast (E.rank_baseChange (L := L)) i)) := by
  -- The bundled determinants hide the exterior-power types from rewriting.
  refine (DFunLike.congr_fun (E.toLinearEquiv_isometryEquivDetBaseChange (L := L)) _).trans ?_
  refine (LinearEquiv.trans_apply _).trans ?_
  refine (congrArg _
    (E.metric.isometryEquivExteriorPowerBaseChange_tmul_ιMulti E.rank a x)).trans ?_
  refine (LinearEquiv.map_smul (_ :
    ⋀[𝓞 L]^E.rank (𝓞 L ⊗[𝓞 K] E) ≃ₗ[𝓞 L]
      ⋀[𝓞 L]^(E.baseChange (L := L)).rank (𝓞 L ⊗[𝓞 K] E)) a _).trans ?_
  exact congrArg (a • ·) (exteriorPower.ofEq_ιMulti (R := 𝓞 L)
    (E.rank_baseChange (L := L)).symm (fun i ↦ (1 : 𝓞 L) ⊗ₜ x i))

end HermitianBundle

end TauCeti
