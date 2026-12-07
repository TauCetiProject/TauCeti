/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeology.DifferentialForm.Basic
public import TauCeti.Geometry.Diffeology.Manifold
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace

/-!
# Differential forms on a manifold as plotwise forms

Let `M` be a finite-dimensional boundaryless real manifold modelled on `E`, carrying a diffeology
compatible with its smooth structure (`TauCeti.IsContMDiffCompatible`), so that its plots
`p : ℝⁿ → M` are exactly its smooth parametrizations. A smooth form `ω` on `M` defines the
plotwise form `p ↦ p^* ω`, and every plotwise form on `M` arises in this way from a unique smooth
form: on a manifold the two notions of differential form agree
(`TauCeti.Diffeology.DifferentialForm.smoothFormEquiv`). The identification is a linear
equivalence which commutes with the exterior derivative
(`TauCeti.Diffeology.DifferentialForm.extDeriv_smoothFormEquiv`), with pullback along smooth
maps (`TauCeti.Diffeology.DifferentialForm.pullback_smoothFormEquiv`) and with wedge products
(`TauCeti.Diffeology.DifferentialForm.wedgeWith_smoothFormEquiv`,
`TauCeti.Diffeology.DifferentialForm.wedge_smoothFormEquiv`).

The smooth form underlying a plotwise form `σ` is read in the global parametrizations
`e : ℝᵐ → M` of `TauCeti.exists_contMDiff_parametrization`: at a point `y` of the image of the
parametrization chosen at `y`, it is `(e⁻¹)^* σ_e`. Near any point, every plot factors smoothly
through such an `e`, so by the locality of plotwise forms
(`TauCeti.Diffeology.DifferentialForm.toFun_apply_eq_of_eqOn`) this recovers `σ` on every plot
(`TauCeti.Diffeology.DifferentialForm.mpullback_smoothFormEquiv_symm`). Its smoothness follows
because its pullback along each parametrization is the smooth flat form `σ_e`.

The comparison lets forms on a manifold be pulled back to diffeological spaces which are not
manifolds, such as the spaces of smooth maps `C^∞(X, M)` with their functional diffeology, and
lets plotwise forms on a product `ℝⁿ × X` with a manifold `X` be treated as smooth forms, for
instance to be integrated over `X`.

## Main declarations

* `TauCeti.Diffeology.DifferentialForm.smoothFormEquiv`: the linear equivalence between smooth
  forms and plotwise forms on a manifold with compatible diffeology.
* `TauCeti.Diffeology.DifferentialForm.toFun_smoothFormEquiv`: the plotwise form of a smooth form
  `ω` is `p ↦ p^* ω`.
* `TauCeti.Diffeology.DifferentialForm.mpullback_smoothFormEquiv_symm`: the smooth form of a
  plotwise form `σ` pulls back to `σ_p` along every plot `p`.
* `TauCeti.Diffeology.DifferentialForm.extDeriv_smoothFormEquiv`,
  `TauCeti.Diffeology.DifferentialForm.pullback_smoothFormEquiv`,
  `TauCeti.Diffeology.DifferentialForm.wedgeWith_smoothFormEquiv`,
  `TauCeti.Diffeology.DifferentialForm.wedge_smoothFormEquiv`: compatibility with the exterior
  derivative, pullback and wedge products.

## References

* P. Iglesias-Zemmour, *Diffeology*, Mathematical Surveys and Monographs **185**, American
  Mathematical Society (2013), Chapter 6 (differential forms on diffeological spaces, and the
  comparison with differential forms on manifolds).
-/

public noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.Diffeology.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [DiffeologicalSpace M] [IsContMDiffCompatible E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### From smooth forms to plotwise forms -/

/-- The plotwise form `p ↦ p^* α` of a smooth form `α` on `M`. -/
private def ofSmoothForm (α : SmoothForm 𝓘(ℝ, E) M F k) : DifferentialForm M F k where
  toFun {n} p _ := TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) p α.val
  contDiff_toFun' p hp :=
    contDiffOn_univ.mp (α.contDiffOn_mpullback isOpen_univ hp.contMDiff.contMDiffOn)
  toFun_comp' p hp f hf x := by
    rw [mpullback_comp_at ((hf.contMDiff x).mdifferentiableAt (by simp))
      ((hp.contMDiff (f x)).mdifferentiableAt (by simp))]
    exact congrFun (mpullback_eq_flat f _) x

/-! ### From plotwise forms to smooth forms -/

variable (E) in
/-- A global parametrization `e : ℝᵐ → M` whose image contains `y`, with smooth inverse on its
image, chosen by `TauCeti.exists_contMDiff_parametrization`. -/
private def param (y : M) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M :=
  (exists_contMDiff_parametrization (E := E) (n := ⊤) y).choose

omit [DiffeologicalSpace M] [IsContMDiffCompatible E M] in
variable (E) in
private theorem param_spec (y : M) :
    (param E y).source = univ ∧ y ∈ (param E y).target ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) ∞ (param E y) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ (param E y).symm
        (param E y).target :=
  (exists_contMDiff_parametrization (E := E) (n := ⊤) y).choose_spec

/-- The rough form underlying a plotwise form `σ`: at `y`, the form of `σ` on the parametrization
`e` chosen at `y`, read through `e⁻¹`. -/
private def toRoughForm (σ : DifferentialForm M F k) : RoughForm 𝓘(ℝ, E) M F k := fun y ↦
  TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (param E y).symm
    (σ.toFun (param E y) (param_spec E y).2.2.1.isPlot) y

private theorem toRoughForm_apply (σ : DifferentialForm M F k) (y : M) :
    toRoughForm σ y =
      TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (param E y).symm (σ.toFun (param E y) (param_spec E y).2.2.1.isPlot) y :=
  rfl

/-- On every plot `q`, a plotwise form is the pullback of its underlying rough form. -/
private theorem toFun_eq_mpullback_toRoughForm (σ : DifferentialForm M F k) {n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → M) (hq : _root_.Diffeology.IsPlot q) :
    σ.toFun q hq = TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) q (toRoughForm σ) := by
  funext u
  obtain ⟨-, hyt, he, hes⟩ := param_spec E (q u)
  set e := param E (q u)
  -- Near `u`, the plot `q` factors through `e` as `e ∘ (e⁻¹ ∘ q)`.
  have hW : IsOpen (q ⁻¹' e.target) := e.open_target.preimage hq.contMDiff.continuous
  have hg : ContDiffOn ℝ ∞ (e.symm ∘ q) (q ⁻¹' e.target) :=
    contMDiffOn_iff_contDiffOn.mp (hes.comp hq.contMDiff.contMDiffOn (mapsTo_preimage _ _))
  have hesd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      e.symm (q u) :=
    (hes.contMDiffAt (e.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
  -- Both sides are the form of `σ` on `e`, pulled back along `e⁻¹ ∘ q`.
  have hval : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) q (toRoughForm σ) u =
      TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) q
        (TauCeti.mpullback 𝓘(ℝ, E) _ e.symm (σ.toFun e he.isPlot)) u :=
    mpullback_apply_congr (toRoughForm_apply σ (q u))
  rw [σ.toFun_apply_eq_of_eqOn hq he.isPlot hW hg (fun z hz ↦ (e.right_inv hz).symm) hyt, hval]
  exact (congrFun (mpullback_eq_flat (e.symm ∘ q)
    (σ.toFun e he.isPlot : RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ F k))
      u).symm.trans (mpullback_comp_at ((hq.contMDiff u).mdifferentiableAt (by simp)) hesd _)

/-- The rough form underlying a plotwise form is smooth. -/
private theorem isSmoothForm_toRoughForm (σ : DifferentialForm M F k) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (toRoughForm σ) := by
  rw [isSmoothForm_def]
  intro y
  obtain ⟨hsrc, hyt, he, hes⟩ := param_spec E y
  set e := param E y
  -- Its pullback along `e` is the smooth flat form of `σ` on `e`, and `e⁻¹` is a smooth section
  -- of `e` near `y`.
  have key := (contMDiffAt_mpullback_form_iff_of_section («ω» := toRoughForm σ) (m := ∞)
    e.open_target (by rwa [e.right_inv hyt]) (e.left_inv (hsrc ▸ mem_univ (e.symm y))) hes
    (fun z hz ↦ e.right_inv hz) (he (e.symm y)) (by simp)).mp
  rw [e.right_inv hyt, ← toFun_eq_mpullback_toRoughForm σ e he.isPlot] at key
  exact key ((isSmoothForm_modelSpace_iff.mpr (σ.contDiff_toFun e he.isPlot)).contMDiff _)

/-! ### The equivalence -/

/-- **Smooth forms on a manifold are its plotwise forms.** On a finite-dimensional boundaryless
manifold with compatible diffeology, a smooth form `α` defines the plotwise form `p ↦ p^* α`, and
every plotwise form arises in this way from a unique smooth form. -/
def smoothFormEquiv : SmoothForm 𝓘(ℝ, E) M F k ≃ₗ[ℝ] DifferentialForm M F k where
  toFun := ofSmoothForm
  map_add' α β := by
    ext n p _ : 1
    exact map_add (TauCeti.mpullback (F := F) (k := k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) p)
      α.val β.val
  map_smul' c α := by
    ext n p _ : 1
    exact TauCeti.mpullback_smul (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (F := F) p c α.val
  invFun σ := ⟨toRoughForm σ, (isSmoothForm_toRoughForm σ).mem_smoothBundleForms⟩
  left_inv α := by
    refine Subtype.ext (funext fun y ↦ ?_)
    obtain ⟨-, hyt, he, hes⟩ := param_spec E y
    -- `e ∘ e⁻¹` is the identity near `y`, for the parametrization `e` chosen at `y`.
    have hid : param E y ∘ (param E y).symm =ᶠ[𝓝 y] id := (param E y).eventually_right_inverse hyt
    have h := mpullback_comp_at (F := F) (k := k)
      ((hes.contMDiffAt ((param E y).open_target.mem_nhds hyt)).mdifferentiableAt (by simp))
      ((he _).mdifferentiableAt (by simp)) α.val
    rw [hid.mpullback_eq, mpullback_id] at h
    exact (toRoughForm_apply _ y).trans h.symm
  right_inv σ := by
    ext n p hp : 1
    exact (toFun_eq_mpullback_toRoughForm σ p hp).symm

/-- The plotwise form of a smooth form `α` is `p ↦ p^* α`. -/
@[simp]
theorem toFun_smoothFormEquiv (α : SmoothForm 𝓘(ℝ, E) M F k) {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → M) (hp : _root_.Diffeology.IsPlot p) :
    (smoothFormEquiv α).toFun p hp =
      TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) p α.val :=
  (rfl)

/-- The smooth form of a plotwise form `σ` pulls back to the form `σ_p` of `σ` on every plot `p`.
This characterizes it, since every point of `M` is the image of a point at which some plot has
surjective derivative. -/
@[simp]
theorem mpullback_smoothFormEquiv_symm (σ : DifferentialForm M F k) {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → M) (hp : _root_.Diffeology.IsPlot p) :
    TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) p (smoothFormEquiv.symm σ).val =
      σ.toFun p hp := by
  rw [← toFun_smoothFormEquiv, LinearEquiv.apply_symm_apply]

/-! ### Compatibility with the operations on forms -/

/-- The identification of smooth and plotwise forms commutes with the exterior derivative. -/
@[simp]
theorem extDeriv_smoothFormEquiv (α : SmoothForm 𝓘(ℝ, E) M F k) :
    (smoothFormEquiv α).extDeriv = smoothFormEquiv (mextDerivₗ 𝓘(ℝ, E) k α) := by
  ext n p hp u : 2
  simp only [toFun_extDeriv, toFun_smoothFormEquiv, mextDerivₗ_apply]
  rw [mpullback_mextDeriv_at ((hp.contMDiff u).of_le (by simp))
    ((α.contMDiff (p u)).of_le (by simp)), mextDeriv_eq_extDeriv]

/-- The identification of smooth and plotwise forms commutes with pullback along smooth maps
between manifolds with compatible diffeologies. -/
theorem pullback_smoothFormEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E']
    {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
    [DiffeologicalSpace N] [IsContMDiffCompatible E' N] {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (α : SmoothForm 𝓘(ℝ, E') N F k) :
    (smoothFormEquiv α).pullback f hf.dSmooth = smoothFormEquiv (SmoothForm.mpullback f hf α) := by
  ext n p hp u : 2
  simp only [toFun_pullback, toFun_smoothFormEquiv, SmoothForm.coe_mpullback]
  exact mpullback_comp_at ((hp.contMDiff u).mdifferentiableAt (by simp))
    ((hf (p u)).mdifferentiableAt (by simp)) _

section Wedge

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {l : ℕ}

/-- The identification of smooth and plotwise forms commutes with the paired wedge product along
a continuous bilinear pairing. -/
@[simp]
theorem wedgeWith_smoothFormEquiv (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (α : SmoothForm 𝓘(ℝ, E) M F₁ k)
    (β : SmoothForm 𝓘(ℝ, E) M F₂ l) :
    (smoothFormEquiv α).wedgeWith μ (smoothFormEquiv β) =
      smoothFormEquiv (SmoothForm.wedgeWith μ α β) := by
  ext n p hp u : 2
  simp only [toFun_wedgeWith, toFun_smoothFormEquiv, SmoothForm.coe_wedgeWith,
    mpullback_wedgeWith, RoughForm.wedgeWith_apply']
  -- The two sides differ only in how the vector space and topology of the tangent spaces of `ℝⁿ`
  -- are presented: as those of `TangentSpace` on one side and of `ℝⁿ` on the other.
  rfl

/-- The identification of smooth and plotwise forms commutes with the wedge product of real-valued
forms. -/
@[simp]
theorem wedge_smoothFormEquiv (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l) :
    (smoothFormEquiv α).wedge (smoothFormEquiv β) = smoothFormEquiv (SmoothForm.wedge α β) := by
  rw [SmoothForm.wedge_def, wedge_def, wedgeWith_smoothFormEquiv]

end Wedge

end TauCeti.Diffeology.DifferentialForm
