/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Sub-bundles and quotients of hermitian vector bundles

Let `K` be a number field and `h` a hermitian metric on an `𝓞 K`-module `E`. For an `𝓞 K`-submodule
`F ⊂ E`:

* `F` carries the **restricted metric**, `h_σ` on the complex fibre `F_σ ⊂ E_σ`. More generally,
  `h` pulls back along any injective `𝓞 K`-linear map `f : F → E`, since its complexifications
  `f_σ` stay injective (`ℂ` is flat over `𝓞 K`).
* `E ⧸ F` carries the **quotient metric**: its complex fibre `(E ⧸ F)_σ = E_σ ⧸ F_σ` is identified
  with the orthogonal complement of `F_σ` in `E_σ`, and `h_σ` is restricted to it. The norm of a
  class is the norm of its orthogonal lift (`norm_quotient_baseChange_mkQ`), and at most the norm
  of any lift (`norm_quotient_baseChange_mkQ_le`).

When `E` is a hermitian vector bundle, `F` is finitely generated projective, and so is `E ⧸ F` when
`F` is saturated, that is, `E ⧸ F` is torsion-free; both are then hermitian vector bundles.

## Main definitions

* `TauCeti.HermitianMetric.comap`: the pullback of a metric along an injective linear map.
* `TauCeti.HermitianMetric.isometryEquivComap`: a metric is isometric to its pullback along a
  linear isomorphism.
* `TauCeti.HermitianMetric.quotientLift`: the identification of the complex fibre of `E ⧸ F` with
  the orthogonal complement of the fibre of `F`, as a section of the projection.
* `TauCeti.HermitianMetric.quotient`: the quotient metric on `E ⧸ F`.
* `TauCeti.HermitianBundle.ofSubmodule`, `TauCeti.HermitianBundle.quotient`: the hermitian vector
  bundles on a submodule, and on the quotient by a saturated submodule.
* `TauCeti.HermitianBundle.isometryEquivOfSubmoduleMap`: a sub-bundle of a sub-bundle of `Ē` is a
  sub-bundle of `Ē`.
* `TauCeti.HermitianBundle.isometryEquivOfSubmoduleTop`: the sub-bundle on all of `Ē` is `Ē`.
* `TauCeti.HermitianMetric.IsometryEquiv.submoduleMap`: an isometry of bundles restricts to
  sub-bundles.
* `TauCeti.HermitianBundle.isometryEquivQuotientSubmoduleOf`: for `F ≤ G` with `F` saturated, the
  quotient `G ⧸ F` of the sub-bundle on `G` is the sub-bundle of `Ē ⧸ F` on the image of `G`.
* `TauCeti.HermitianBundle.quotientSection`: a section of the quotient map `Ē → Ē ⧸ F` for a
  saturated submodule `F`.

## Main results

* `TauCeti.HermitianMetric.norm_quotient_baseChange_mapQ_le`: a bound of the norm of a map at a
  complex embedding holds also for the induced map of quotients.
* `TauCeti.HermitianMetric.quotient_comap`: for a submodule `N` of the range of `f`, the quotient by
  `f⁻¹(N)` of the pullback metric along `f` is the pullback of the quotient metric by `N`.
* `TauCeti.HermitianBundle.rank_ofSubmodule_add_rank_quotient`: ranks add along a saturated
  sub-bundle.
* `TauCeti.HermitianBundle.rank_ofSubmodule_add_rank_ofSubmodule_map_mkQ`: for `F ≤ G`, the ranks
  of `F` and of the image of `G` in `Ē ⧸ F` add up to the rank of `G`.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.2–A.3.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127, §1.2.
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

variable {K : Type*} [Field K]
variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]

namespace HermitianMetric

variable (h : HermitianMetric K E)

/-! ### Pulling back along injective maps -/

/-- The **pullback** of a hermitian metric `h` on `E` along an injective `𝓞 K`-linear map
`f : F → E`: the form at `σ` is `h_σ(f_σ u, f_σ v)`, where `f_σ` is the complexification of `f`.
For the inclusion of a submodule this is the restricted metric. -/
def comap [NumberField K] (f : F →ₗ[𝓞 K] E) (hf : Function.Injective f) :
    HermitianMetric K F where
  form σ := ((h.form σ).comp ((f.baseChange (Codomain σ)).restrictScalars ℂ)).compl₂
    ((f.baseChange (Codomain σ)).restrictScalars ℂ)
  isSymm_form σ := LinearMap.isSymm_def.mpr fun u v ↦ (h.isSymm_form σ).eq _ _
  form_self_pos σ u hu := by
    refine h.form_self_pos σ (u := f.baseChange (Codomain σ) u) fun h0 ↦ hu ?_
    exact Codomain.baseChange_injective σ hf (h0.trans (map_zero _).symm)
  form_conjugate_tmul σ x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.baseChange_tmul, h.form_conjugate_tmul]

@[simp]
theorem comap_form_apply [NumberField K] (f : F →ₗ[𝓞 K] E) (hf : Function.Injective f)
    (σ : K →+* ℂ) (u v : Codomain σ ⊗[𝓞 K] F) :
    (h.comap f hf).form σ u v =
      h.form σ (f.baseChange (Codomain σ) u) (f.baseChange (Codomain σ) v) :=
  (rfl)

/-- The pullback metric agrees with `h` on vectors of `F`. -/
theorem comap_form_tmul [NumberField K] (f : F →ₗ[𝓞 K] E) (hf : Function.Injective f)
    (σ : K →+* ℂ) (x y : F) :
    (h.comap f hf).form σ (1 ⊗ₜ x) (1 ⊗ₜ y) = h.form σ (1 ⊗ₜ f x) (1 ⊗ₜ f y) := by
  rw [comap_form_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]

/-- The norms of the pullback metric are those of `h`. -/
@[simp]
theorem norm_comap [NumberField K] (f : F →ₗ[𝓞 K] E) (hf : Function.Injective f)
    (σ : K →+* ℂ) (u : Codomain σ ⊗[𝓞 K] F) :
    (h.comap f hf).norm σ u = h.norm σ (f.baseChange (Codomain σ) u) := by
  rw [norm_def, norm_def, comap_form_apply]

@[simp]
theorem placeNorm_comap [NumberField K] (f : F →ₗ[𝓞 K] E) (hf : Function.Injective f)
    (v : InfinitePlace K) (x : F) :
    (h.comap f hf).placeNorm v x = h.placeNorm v (f x) := by
  rw [← v.mk_embedding, placeNorm_mk, placeNorm_mk, norm_comap, LinearMap.baseChange_tmul]

/-- A hermitian metric `h` on `E` is isometric, by `e⁻¹`, to its pullback along a linear
isomorphism `e : F ≃ E`. -/
def isometryEquivComap [NumberField K] (e : F ≃ₗ[𝓞 K] E) :
    IsometryEquiv h (h.comap e.toLinearMap e.injective) where
  toLinearEquiv := e.symm
  form_tmul σ x y := by simp

@[simp]
theorem isometryEquivComap_apply [NumberField K] (e : F ≃ₗ[𝓞 K] E) (x : E) :
    h.isometryEquivComap e x = e.symm x :=
  (rfl)

@[simp]
theorem toLinearEquiv_isometryEquivComap [NumberField K] (e : F ≃ₗ[𝓞 K] E) :
    (h.isometryEquivComap e).toLinearEquiv = e.symm :=
  (rfl)

@[simp]
theorem isometryEquivComap_symm_apply [NumberField K] (e : F ≃ₗ[𝓞 K] E) (x : F) :
    (h.isometryEquivComap e).symm x = e x := by
  simpa using (h.isometryEquivComap e).symm_apply_apply (e x)

/-! ### The quotient metric -/

variable (F' : Submodule (𝓞 K) E)

/-- The complexification of `E → E ⧸ F` is surjective with kernel the image of the complexified
fibre of `F`. -/
private theorem exact_baseChange (σ : K →+* ℂ) :
    Function.Exact (F'.subtype.baseChange (Codomain σ)) (F'.mkQ.baseChange (Codomain σ)) := by
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact lTensor_exact _ (LinearMap.exact_subtype_mkQ F') (Submodule.mkQ_surjective F')

private theorem baseChange_mkQ_surjective (σ : K →+* ℂ) :
    Function.Surjective (F'.mkQ.baseChange (Codomain σ)) := by
  rw [LinearMap.baseChange_eq_lTensor]
  exact LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective F')

/-- A vector `v` of `E_σ` is `h_σ`-orthogonal to the fibre `F_σ` of a submodule. -/
def IsOrthogonalFiber (σ : K →+* ℂ) (v : Codomain σ ⊗[𝓞 K] E) : Prop :=
  ∀ w : Codomain σ ⊗[𝓞 K] F', h.form σ (F'.subtype.baseChange (Codomain σ) w) v = 0

theorem isOrthogonalFiber_iff {σ : K →+* ℂ} {v : Codomain σ ⊗[𝓞 K] E} :
    h.IsOrthogonalFiber F' σ v ↔
      ∀ w : Codomain σ ⊗[𝓞 K] F', h.form σ (F'.subtype.baseChange (Codomain σ) w) v = 0 :=
  Iff.rfl

/-- Let `f : F → E` be injective and `N` a submodule of its range. For the pullback metric, a vector
`v` of `F_σ` is orthogonal to the fibre of `f⁻¹(N)` if and only if `f_σ v` is orthogonal to `N_σ`
for `h`. -/
theorem isOrthogonalFiber_comap_iff [NumberField K] (f : F →ₗ[𝓞 K] E) (hf : Function.Injective f)
    {N : Submodule (𝓞 K) E} (hN : N ≤ LinearMap.range f) {σ : K →+* ℂ}
    {v : Codomain σ ⊗[𝓞 K] F} :
    (h.comap f hf).IsOrthogonalFiber (N.comap f) σ v ↔
      h.IsOrthogonalFiber N σ (f.baseChange (Codomain σ) v) := by
  -- `f` maps `f⁻¹(N)` onto `N`, and so does its complexification.
  have hr : Function.Surjective ((f.submoduleComap N).baseChange (Codomain σ)) := by
    rw [LinearMap.baseChange_eq_lTensor]
    refine LinearMap.lTensor_surjective _ (LinearMap.range_eq_top.1 ?_)
    rw [LinearMap.range_submoduleComap, Submodule.submoduleOf_eq_top]
    exact hN
  have hcomp : f ∘ₗ (N.comap f).subtype = N.subtype ∘ₗ f.submoduleComap N :=
    LinearMap.ext fun x ↦ by simp
  have hw (w : Codomain σ ⊗[𝓞 K] N.comap f) :
      f.baseChange (Codomain σ) ((N.comap f).subtype.baseChange (Codomain σ) w) =
        N.subtype.baseChange (Codomain σ) ((f.submoduleComap N).baseChange (Codomain σ) w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_comp,
      LinearMap.comp_apply]
  rw [isOrthogonalFiber_iff, isOrthogonalFiber_iff, hr.forall]
  exact forall_congr' fun w ↦ by rw [comap_form_apply, hw]

/-- Vectors orthogonal to `F_σ` with the same image in `(E ⧸ F)_σ` are equal. -/
theorem eq_of_isOrthogonalFiber {σ : K →+* ℂ} {v v' : Codomain σ ⊗[𝓞 K] E}
    (hv : h.IsOrthogonalFiber F' σ v) (hv' : h.IsOrthogonalFiber F' σ v')
    (he : F'.mkQ.baseChange (Codomain σ) v = F'.mkQ.baseChange (Codomain σ) v') : v = v' := by
  obtain ⟨w, hw⟩ := (exact_baseChange F' σ (v - v')).1 (by rw [map_sub, he, sub_self])
  rw [← sub_eq_zero, ← h.form_self_eq_zero_iff (σ := σ)]
  nth_rewrite 1 [← hw]
  rw [map_sub, hv w, hv' w, sub_zero]

/-- Every vector of `(E ⧸ F)_σ` lifts to a vector of `E_σ` orthogonal to `F_σ`: subtract from any
lift its orthogonal projection onto `F_σ`. -/
private theorem exists_isOrthogonalFiber [Module.Finite (𝓞 K) E] (σ : K →+* ℂ)
    (u : Codomain σ ⊗[𝓞 K] (E ⧸ F')) :
    ∃ v, F'.mkQ.baseChange (Codomain σ) v = u ∧ h.IsOrthogonalFiber F' σ v := by
  obtain ⟨v₀, rfl⟩ := baseChange_mkQ_surjective F' σ u
  let : NormedAddCommGroup (Codomain σ ⊗[𝓞 K] E) := (h.toCore σ).toNormedAddCommGroup
  let : InnerProductSpace ℂ (Codomain σ ⊗[𝓞 K] E) := .ofCore (h.toCore σ).toCore
  have : FiniteDimensional ℂ (Codomain σ ⊗[𝓞 K] E) := Module.Finite.trans (Codomain σ) _
  let W := LinearMap.range ((F'.subtype.baseChange (Codomain σ)).restrictScalars ℂ)
  refine ⟨v₀ - W.starProjection v₀, ?_, fun w ↦ ?_⟩
  · obtain ⟨w, hw⟩ : W.starProjection v₀ ∈ W := W.starProjection_apply_mem v₀
    rw [map_sub, ← hw, LinearMap.restrictScalars_apply,
      (exact_baseChange F' σ).apply_apply_eq_zero, sub_zero]
  · have key := Submodule.inner_right_of_mem_orthogonal (K := W) ⟨w, rfl⟩
      (W.sub_starProjection_mem_orthogonal v₀)
    rw [← h.inner_toCore]
    exact key

/-- The lift of a vector of `(E ⧸ F)_σ` to the orthogonal complement of `F_σ` in `E_σ`. Together
with the projection it identifies `(E ⧸ F)_σ` with that orthogonal complement: it is a section of
the projection (`baseChange_mkQ_quotientLift`) with values orthogonal to `F_σ`
(`isOrthogonalFiber_quotientLift`), and these characterize it (`quotientLift_eq`). -/
def quotientLift [Module.Finite (𝓞 K) E] (σ : K →+* ℂ) :
    Codomain σ ⊗[𝓞 K] (E ⧸ F') →ₗ[ℂ] Codomain σ ⊗[𝓞 K] E :=
  have hex := h.exists_isOrthogonalFiber F' σ
  have hu := fun u ↦ (hex u).choose_spec
  { toFun u := (hex u).choose
    map_add' u u' := h.eq_of_isOrthogonalFiber F' (hu _).2
      (fun w ↦ by rw [map_add, (hu u).2 w, (hu u').2 w, add_zero])
      (by rw [map_add, (hu _).1, (hu u).1, (hu u').1])
    map_smul' c u := h.eq_of_isOrthogonalFiber F' (hu _).2
      (fun w ↦ by rw [LinearMap.map_smul, (hu u).2 w, smul_zero])
      (by rw [RingHom.id_apply, LinearMap.map_smul_of_tower, (hu _).1, (hu u).1]) }

variable [Module.Finite (𝓞 K) E]

@[simp]
theorem baseChange_mkQ_quotientLift (σ : K →+* ℂ) (u : Codomain σ ⊗[𝓞 K] (E ⧸ F')) :
    F'.mkQ.baseChange (Codomain σ) (h.quotientLift F' σ u) = u :=
  (h.exists_isOrthogonalFiber F' σ u).choose_spec.1

theorem isOrthogonalFiber_quotientLift (σ : K →+* ℂ) (u : Codomain σ ⊗[𝓞 K] (E ⧸ F')) :
    h.IsOrthogonalFiber F' σ (h.quotientLift F' σ u) :=
  (h.exists_isOrthogonalFiber F' σ u).choose_spec.2

/-- `quotientLift` is the unique lift orthogonal to `F_σ`. -/
theorem quotientLift_eq {σ : K →+* ℂ} {v : Codomain σ ⊗[𝓞 K] E}
    (hv : h.IsOrthogonalFiber F' σ v) :
    h.quotientLift F' σ (F'.mkQ.baseChange (Codomain σ) v) = v :=
  h.eq_of_isOrthogonalFiber F' (h.isOrthogonalFiber_quotientLift F' σ _) hv
    (h.baseChange_mkQ_quotientLift F' σ _)

/-- Every vector of `E_σ` is its orthogonal lift through `(E ⧸ F)_σ` plus a vector of `F_σ`. -/
theorem exists_eq_quotientLift_add (σ : K →+* ℂ) (v : Codomain σ ⊗[𝓞 K] E) :
    ∃ w, v = h.quotientLift F' σ (F'.mkQ.baseChange (Codomain σ) v) +
      F'.subtype.baseChange (Codomain σ) w := by
  obtain ⟨w, hw⟩ := (exact_baseChange F' σ (v - h.quotientLift F' σ
    (F'.mkQ.baseChange (Codomain σ) v))).1 (by rw [map_sub, baseChange_mkQ_quotientLift, sub_self])
  exact ⟨w, by rw [hw, add_sub_cancel]⟩

omit [Module.Finite (𝓞 K) E] in
/-- Complex conjugation of fibres maps vectors orthogonal to `F_σ` to vectors orthogonal to
`F_{conj σ}`. -/
theorem IsOrthogonalFiber.fiberConj {σ : K →+* ℂ} {v : Codomain σ ⊗[𝓞 K] E}
    (hv : h.IsOrthogonalFiber F' σ v) :
    h.IsOrthogonalFiber F' (conjugate σ) (fiberConj E σ v) := by
  intro w
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => rw [map_add, LinearMap.map_add₂, h₁, h₂, add_zero]
  | tmul c x =>
    have := congrArg conj (hv (1 ⊗ₜ x))
    rw [← form_fiberConj, fiberConj_baseChange] at this
    simp only [fiberConj_tmul, Codomain.conj_one, LinearMap.baseChange_tmul,
      Submodule.subtype_apply, map_zero] at this
    simp [Codomain.tmul_eq_smul _ c, this]

/-- The lifts at conjugate embeddings are exchanged by complex conjugation of fibres. -/
theorem quotientLift_fiberConj (σ : K →+* ℂ) (u : Codomain σ ⊗[𝓞 K] (E ⧸ F')) :
    h.quotientLift F' (conjugate σ) (fiberConj (E ⧸ F') σ u) =
      fiberConj E σ (h.quotientLift F' σ u) := by
  conv_lhs => rw [← h.baseChange_mkQ_quotientLift F' σ u, fiberConj_baseChange]
  exact h.quotientLift_eq F' ((h.isOrthogonalFiber_quotientLift F' σ u).fiberConj h F')

/-- The **quotient metric** on `E ⧸ F`: the complex fibre `(E ⧸ F)_σ` is identified with the
orthogonal complement of `F_σ` in `E_σ` by `quotientLift`, and carries the restriction of `h_σ`.
The norm of a class is the smallest norm of its lifts (`norm_quotient_baseChange_mkQ`,
`norm_quotient_baseChange_mkQ_le`). -/
def quotient : HermitianMetric K (E ⧸ F') where
  form σ := ((h.form σ).comp (h.quotientLift F' σ)).compl₂ (h.quotientLift F' σ)
  isSymm_form σ := LinearMap.isSymm_def.mpr fun u v ↦ (h.isSymm_form σ).eq _ _
  form_self_pos σ u hu := h.form_self_pos σ fun h0 ↦
    hu (by rw [← h.baseChange_mkQ_quotientLift F' σ u, h0, map_zero])
  form_conjugate_tmul σ x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    rw [← fiberConj_one_tmul σ x, ← fiberConj_one_tmul σ y, h.quotientLift_fiberConj,
      h.quotientLift_fiberConj, form_fiberConj]

@[simp]
theorem quotient_form_apply (σ : K →+* ℂ) (u v : Codomain σ ⊗[𝓞 K] (E ⧸ F')) :
    (h.quotient F').form σ u v = h.form σ (h.quotientLift F' σ u) (h.quotientLift F' σ v) :=
  (rfl)

/-- On vectors orthogonal to `F_σ`, the quotient metric is `h_σ`. -/
theorem quotient_form_baseChange_mkQ {σ : K →+* ℂ} {v v' : Codomain σ ⊗[𝓞 K] E}
    (hv : h.IsOrthogonalFiber F' σ v) (hv' : h.IsOrthogonalFiber F' σ v') :
    (h.quotient F').form σ (F'.mkQ.baseChange (Codomain σ) v)
      (F'.mkQ.baseChange (Codomain σ) v') = h.form σ v v' := by
  rw [quotient_form_apply, h.quotientLift_eq F' hv, h.quotientLift_eq F' hv']

/-- The quotient norm of the class of `v` is at most the norm of `v`. The lifts orthogonal to
`F_σ` attain it (`norm_quotient_baseChange_mkQ`). -/
theorem norm_quotient_baseChange_mkQ_le (σ : K →+* ℂ) (v : Codomain σ ⊗[𝓞 K] E) :
    (h.quotient F').norm σ (F'.mkQ.baseChange (Codomain σ) v) ≤ h.norm σ v := by
  set u := h.quotientLift F' σ (F'.mkQ.baseChange (Codomain σ) v)
  obtain ⟨w, hw⟩ := (exact_baseChange F' σ (v - u)).1
    (by rw [map_sub, h.baseChange_mkQ_quotientLift, sub_self])
  have horth : h.form σ u (F'.subtype.baseChange (Codomain σ) w) = 0 :=
    h.form_eq_zero_symm.mp (h.isOrthogonalFiber_quotientLift F' σ _ w)
  have hv : v = u + F'.subtype.baseChange (Codomain σ) w := by rw [hw, add_sub_cancel]
  rw [norm_def, quotient_form_apply, ← norm_def]
  refine (pow_le_pow_iff_left₀ (h.norm_nonneg σ u) (h.norm_nonneg σ v) two_ne_zero).mp ?_
  rw [hv, h.norm_add_sq_eq_norm_sq_add_norm_sq_of_form_eq_zero horth]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The quotient norm of the class of `x` at a place is at most the norm of `x` there. -/
theorem placeNorm_quotient_mk_le (v : InfinitePlace K) (x : E) :
    (h.quotient F').placeNorm v (Submodule.Quotient.mk x) ≤ h.placeNorm v x := by
  rw [← v.mk_embedding, placeNorm_mk, placeNorm_mk, ← Submodule.mkQ_apply,
    ← LinearMap.baseChange_tmul]
  exact h.norm_quotient_baseChange_mkQ_le F' _ _

/-- On a lift `v` orthogonal to `F_σ`, the quotient norm of its class is `‖v‖_σ`. -/
theorem norm_quotient_baseChange_mkQ {σ : K →+* ℂ} {v : Codomain σ ⊗[𝓞 K] E}
    (hv : h.IsOrthogonalFiber F' σ v) :
    (h.quotient F').norm σ (F'.mkQ.baseChange (Codomain σ) v) = h.norm σ v := by
  rw [norm_def, norm_def, quotient_form_baseChange_mkQ h F' hv hv]

/-- **Norms of the induced map of quotients.** If `f : E → F` maps a submodule `N` into `N'` and
`‖f_σ u‖_σ ≤ C ‖u‖_σ` on the complex fibre of `E` at `σ`, then the induced map `E ⧸ N → F ⧸ N'`
satisfies the same bound for the quotient metrics. -/
theorem norm_quotient_baseChange_mapQ_le [Module.Finite (𝓞 K) F]
    {g : HermitianMetric K F} {N : Submodule (𝓞 K) E} {N' : Submodule (𝓞 K) F}
    (f : E →ₗ[𝓞 K] F) (hf : N ≤ N'.comap f) {σ : K →+* ℂ} {C : ℝ}
    (hC : ∀ u, g.norm σ (f.baseChange (Codomain σ) u) ≤ C * h.norm σ u)
    (u : Codomain σ ⊗[𝓞 K] (E ⧸ N)) :
    (g.quotient N').norm σ ((N.mapQ N' f hf).baseChange (Codomain σ) u) ≤
      C * (h.quotient N).norm σ u := by
  have hu : (N.mapQ N' f hf).baseChange (Codomain σ) u =
      N'.mkQ.baseChange (Codomain σ) (f.baseChange (Codomain σ) (h.quotientLift N σ u)) := by
    conv_lhs => rw [← h.baseChange_mkQ_quotientLift N σ u,
      Submodule.baseChange_mapQ_baseChange_mkQ]
  rw [hu, norm_def (h.quotient N), quotient_form_apply, ← norm_def]
  exact (g.norm_quotient_baseChange_mkQ_le N' σ _).trans (hC _)

/-- **The quotient of a pullback metric**: let `f : F → E` be injective and `N` a submodule of its
range. Then the quotient by `f⁻¹(N)` of the pullback metric on `F` is the pullback of the quotient
metric on `E ⧸ N` along the induced injective map `F ⧸ f⁻¹(N) → E ⧸ N`. For the inclusion of a
submodule `G ≥ N` this says that `G ⧸ N` gets the same metric as a quotient of `G` and as a
submodule of `E ⧸ N`. -/
theorem quotient_comap [NumberField K] [Module.Finite (𝓞 K) F] (f : F →ₗ[𝓞 K] E)
    (hf : Function.Injective f) {N : Submodule (𝓞 K) E} (hN : N ≤ LinearMap.range f) :
    (h.comap f hf).quotient (N.comap f) =
      (h.quotient N).comap ((N.comap f).mapQ N f le_rfl)
        ((Submodule.mapQ_injective_iff _ _ f le_rfl).2 le_rfl) := by
  refine HermitianMetric.ext (funext fun σ ↦ LinearMap.ext₂ fun u v ↦ ?_)
  -- Take lifts of `u` and `v` orthogonal to the fibre of `f⁻¹(N)`. Their images in `E_σ` are
  -- orthogonal lifts of the images of `u` and `v`.
  obtain ⟨u, rfl, hu⟩ := (h.comap f hf).exists_isOrthogonalFiber (N.comap f) σ u
  obtain ⟨v, rfl, hv⟩ := (h.comap f hf).exists_isOrthogonalFiber (N.comap f) σ v
  rw [quotient_form_baseChange_mkQ _ _ hu hv]
  simp only [comap_form_apply, Submodule.baseChange_mapQ_baseChange_mkQ]
  exact (quotient_form_baseChange_mkQ _ _ ((h.isOrthogonalFiber_comap_iff f hf hN).1 hu)
    ((h.isOrthogonalFiber_comap_iff f hf hN).1 hv)).symm

end HermitianMetric

namespace HermitianBundle

variable [NumberField K] (Ē : HermitianBundle K) (F : Submodule (𝓞 K) Ē)

/-- The **sub-bundle** of a hermitian vector bundle `Ē` on an `𝓞 K`-submodule `F`, with the
restricted metric. It is a hermitian vector bundle: `F` is finitely generated since `𝓞 K` is
Noetherian, and projective since it is torsion-free over the Dedekind domain `𝓞 K`. -/
@[expose] def ofSubmodule : HermitianBundle K where
  carrier := F
  isProjective :=
    have : Module.FinitePresentation (𝓞 K) F := Module.finitePresentation_of_finite _ _
    Module.Flat.projective_of_finitePresentation
  metric := Ē.metric.comap F.subtype F.injective_subtype

theorem ofSubmodule_metric :
    (Ē.ofSubmodule F).metric = Ē.metric.comap F.subtype F.injective_subtype :=
  (rfl)

/-- A submodule of a hermitian vector bundle is projective, being the carrier of the sub-bundle
`Ē.ofSubmodule F`. -/
instance instProjectiveSubmodule : Module.Projective (𝓞 K) F :=
  (Ē.ofSubmodule F).isProjective

/-- The form of a sub-bundle on vectors of the submodule is the form of the bundle. -/
@[simp]
theorem ofSubmodule_form_tmul (σ : K →+* ℂ) (x y : F) :
    (Ē.ofSubmodule F).metric.form σ (1 ⊗ₜ x) (1 ⊗ₜ y) =
      Ē.metric.form σ (1 ⊗ₜ (x : Ē)) (1 ⊗ₜ (y : Ē)) :=
  Ē.metric.comap_form_tmul F.subtype F.injective_subtype σ x y

/-- The norms of a sub-bundle are those of the bundle, on the image of the complex fibre. -/
@[simp]
theorem norm_ofSubmodule (σ : K →+* ℂ) (u : Codomain σ ⊗[𝓞 K] F) :
    (Ē.ofSubmodule F).metric.norm σ u =
      Ē.metric.norm σ (F.subtype.baseChange (Codomain σ) u) :=
  Ē.metric.norm_comap F.subtype F.injective_subtype σ u

/-- **A sub-bundle of a sub-bundle is a sub-bundle**: for a submodule `F` of `Ē` and a submodule
`F'` of `F`, the metric that `F'` gets from the sub-bundle on `F` is the one that its image in `Ē`
gets from `Ē`. -/
def isometryEquivOfSubmoduleMap (F' : Submodule (𝓞 K) F) :
    HermitianMetric.IsometryEquiv ((Ē.ofSubmodule F).ofSubmodule F').metric
      (Ē.ofSubmodule (F'.map F.subtype)).metric where
  toLinearEquiv := F.equivSubtypeMap F'
  form_tmul σ (x y : F') := by
    have hv (z : F') : (F.equivSubtypeMap F' z : Ē) = ((z : F) : Ē) := by
      simp only [Submodule.equivSubtypeMap_apply, LinearMap.domRestrict_apply,
        Submodule.subtype_apply]
    exact (Ē.ofSubmodule_form_tmul _ σ _ _).trans <|
      (congrArg₂ (fun a b : Ē ↦ Ē.metric.form σ (1 ⊗ₜ a) (1 ⊗ₜ b)) (hv x) (hv y)).trans
      (((Ē.ofSubmodule F).ofSubmodule_form_tmul F' σ x y).trans
        (Ē.ofSubmodule_form_tmul F σ x y)).symm

/-- An isometry `Ē ≅ Ē'` restricts to an isometry from the sub-bundle on a submodule `F` to the
sub-bundle on its image. -/
def _root_.TauCeti.HermitianMetric.IsometryEquiv.submoduleMap {Ē Ē' : HermitianBundle K}
    (e : HermitianMetric.IsometryEquiv Ē.metric Ē'.metric) (F : Submodule (𝓞 K) Ē) :
    HermitianMetric.IsometryEquiv (Ē.ofSubmodule F).metric
      (Ē'.ofSubmodule (F.map e.toLinearEquiv.toLinearMap)).metric where
  toLinearEquiv := e.toLinearEquiv.submoduleMap F
  form_tmul σ (x y : F) := by
    have hv (z : F) : (e.toLinearEquiv.submoduleMap F z : Ē') = e.toLinearEquiv z :=
      e.toLinearEquiv.submoduleMap_apply F z
    exact (Ē'.ofSubmodule_form_tmul _ σ _ _).trans <|
      (congrArg₂ (fun a b : Ē' ↦ Ē'.metric.form σ (1 ⊗ₜ a) (1 ⊗ₜ b)) (hv x) (hv y)).trans <|
      (e.form_tmul σ x y).trans (Ē.ofSubmodule_form_tmul F σ x y).symm

/-- The restricted isometry sends a vector `x` of `F` to `e x`. -/
@[simp]
theorem _root_.TauCeti.HermitianMetric.IsometryEquiv.submoduleMap_apply
    {Ē Ē' : HermitianBundle K} (e : HermitianMetric.IsometryEquiv Ē.metric Ē'.metric)
    (F : Submodule (𝓞 K) Ē) (x : F) :
    Subtype.val (p := (· ∈ F.map e.toLinearEquiv.toLinearMap)) (e.submoduleMap F x) = e x :=
  (rfl)

/-- The inverse of the restricted isometry sends a vector `x` of the image of `F` to `e⁻¹ x`. -/
@[simp]
theorem _root_.TauCeti.HermitianMetric.IsometryEquiv.submoduleMap_symm_apply
    {Ē Ē' : HermitianBundle K} (e : HermitianMetric.IsometryEquiv Ē.metric Ē'.metric)
    (F : Submodule (𝓞 K) Ē) (x : F.map e.toLinearEquiv.toLinearMap) :
    Subtype.val (p := (· ∈ F)) ((e.submoduleMap F).symm x) = e.symm x := by
  refine (e.symm_apply_eq.2 ?_).symm
  exact (congrArg (Subtype.val (p := (· ∈ F.map e.toLinearEquiv.toLinearMap)))
    ((e.submoduleMap F).apply_symm_apply x)).symm.trans (e.submoduleMap_apply F _)

/-- The underlying linear equivalence of the restricted isometry is `LinearEquiv.submoduleMap`. -/
@[simp]
theorem _root_.TauCeti.HermitianMetric.IsometryEquiv.toLinearEquiv_submoduleMap
    {Ē Ē' : HermitianBundle K} (e : HermitianMetric.IsometryEquiv Ē.metric Ē'.metric)
    (F : Submodule (𝓞 K) Ē) :
    (e.submoduleMap F).toLinearEquiv = e.toLinearEquiv.submoduleMap F :=
  (rfl)

/-- The isometry sends a vector of `F'` to the same vector of `Ē`. -/
@[simp]
theorem isometryEquivOfSubmoduleMap_apply (F' : Submodule (𝓞 K) F)
    (x : F') : Ē.isometryEquivOfSubmoduleMap F F' x = F.equivSubtypeMap F' x :=
  (rfl)

/-- The inverse isometry sends a vector of the image of `F'` in `Ē` to the same vector of `F'`. -/
@[simp]
theorem isometryEquivOfSubmoduleMap_symm_apply (F' : Submodule (𝓞 K) F)
    (x : F'.map F.subtype) :
    (Ē.isometryEquivOfSubmoduleMap F F').symm x = (F.equivSubtypeMap F').symm x :=
  (Ē.isometryEquivOfSubmoduleMap F F').symm_apply_eq.2 <| by
    rw [isometryEquivOfSubmoduleMap_apply, LinearEquiv.apply_symm_apply]

/-- The underlying linear equivalence of the isometry is `Submodule.equivSubtypeMap`. -/
@[simp]
theorem toLinearEquiv_isometryEquivOfSubmoduleMap (F' : Submodule (𝓞 K) F) :
    (Ē.isometryEquivOfSubmoduleMap F F').toLinearEquiv = F.equivSubtypeMap F' :=
  (rfl)

/-- **The sub-bundle on all of `Ē` is `Ē`**: the isometry is the inclusion of the submodule `⊤`. -/
def isometryEquivOfSubmoduleTop :
    HermitianMetric.IsometryEquiv (Ē.ofSubmodule ⊤).metric Ē.metric where
  toLinearEquiv := Submodule.topEquiv
  form_tmul σ (x y : (⊤ : Submodule (𝓞 K) Ē)) := by
    have hv (z : (⊤ : Submodule (𝓞 K) Ē)) : Submodule.topEquiv z = (z : Ē) :=
      Submodule.topEquiv_apply z
    exact (congrArg₂ (fun a b : Ē ↦ Ē.metric.form σ (1 ⊗ₜ a) (1 ⊗ₜ b)) (hv x) (hv y)).trans
      (Ē.ofSubmodule_form_tmul ⊤ σ x y).symm

/-- The isometry sends a vector of `⊤` to the same vector of `Ē`. -/
@[simp]
theorem isometryEquivOfSubmoduleTop_apply (x : (⊤ : Submodule (𝓞 K) Ē)) :
    Ē.isometryEquivOfSubmoduleTop x = (x : Ē) :=
  (rfl)

/-- The inverse isometry sends a vector of `Ē` to the same vector of `⊤`. -/
@[simp]
theorem isometryEquivOfSubmoduleTop_symm_apply (x : Ē) :
    Ē.isometryEquivOfSubmoduleTop.symm x = (⟨x, Submodule.mem_top⟩ : (⊤ : Submodule (𝓞 K) Ē)) :=
  Ē.isometryEquivOfSubmoduleTop.symm_apply_eq.2
    (Ē.isometryEquivOfSubmoduleTop_apply ⟨x, Submodule.mem_top⟩).symm

/-- The underlying linear equivalence of the isometry is `Submodule.topEquiv`. -/
@[simp]
theorem toLinearEquiv_isometryEquivOfSubmoduleTop :
    Ē.isometryEquivOfSubmoduleTop.toLinearEquiv = Submodule.topEquiv :=
  (rfl)

variable {F} in
/-- The inclusion `F → G` of submodules of a hermitian vector bundle preserves the norms of the
sub-bundles at every complex embedding. -/
@[simp high]
theorem norm_ofSubmodule_baseChange_inclusion {G : Submodule (𝓞 K) Ē} (hFG : F ≤ G)
    (σ : K →+* ℂ) (u : Codomain σ ⊗[𝓞 K] F) :
    (Ē.ofSubmodule G).metric.norm σ ((Submodule.inclusion hFG).baseChange (Codomain σ) u) =
      (Ē.ofSubmodule F).metric.norm σ u := by
  refine (Ē.norm_ofSubmodule G σ _).trans (.trans ?_ (Ē.norm_ofSubmodule F σ u).symm)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, Submodule.subtype_comp_inclusion]

/-- The rank of the sub-bundle on `F` is the rank of the module `F`. -/
theorem rank_ofSubmodule : (Ē.ofSubmodule F).rank = Module.finrank (𝓞 K) F :=
  -- The module of `Ē.ofSubmodule F` is `F` by definition.
  rank_def _

variable {F} in
/-- The sub-bundle on `F` has rank zero if and only if `F` is zero. -/
@[simp]
theorem rank_ofSubmodule_eq_zero : (Ē.ofSubmodule F).rank = 0 ↔ F = ⊥ := by
  rw [rank_ofSubmodule, Submodule.finrank_eq_zero]

/-- The sub-bundle on `F` has rank at most the rank of `Ē`. -/
theorem rank_ofSubmodule_le : (Ē.ofSubmodule F).rank ≤ Ē.rank := by
  rw [rank_ofSubmodule, rank_def]
  exact Submodule.finrank_le F

/-- The sub-bundle on all of `Ē` has the rank of `Ē`. -/
@[simp]
theorem rank_ofSubmodule_top : (Ē.ofSubmodule ⊤).rank = Ē.rank := by
  rw [rank_def, rank_def]
  exact Ē.isometryEquivOfSubmoduleTop.toLinearEquiv.finrank_eq

/-- For submodules `F` and `G` of `Ē`, the submodule `G ⊓ F` has the same rank as a sub-bundle of
the sub-bundle on `F` and as a sub-bundle of `Ē`. -/
@[simp]
theorem rank_ofSubmodule_submoduleOf (G : Submodule (𝓞 K) Ē) :
    ((Ē.ofSubmodule F).ofSubmodule (G.submoduleOf F)).rank = (Ē.ofSubmodule (G ⊓ F)).rank := by
  rw [rank_def, rank_def, ← Submodule.map_subtype_submoduleOf]
  exact (Ē.isometryEquivOfSubmoduleMap F (G.submoduleOf F)).toLinearEquiv.finrank_eq

/-- The **quotient bundle** `Ē ⧸ F` of a hermitian vector bundle by a saturated submodule `F`
(`Ē ⧸ F` torsion-free), with the quotient metric. Saturation makes `Ē ⧸ F` projective. -/
@[expose] def quotient [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)] : HermitianBundle K where
  carrier := Ē ⧸ F
  isProjective :=
    have : Module.FinitePresentation (𝓞 K) (Ē ⧸ F) := Module.finitePresentation_of_finite _ _
    Module.Flat.projective_of_finitePresentation
  metric := Ē.metric.quotient F

theorem quotient_metric [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)] :
    (Ē.quotient F).metric = Ē.metric.quotient F :=
  (rfl)

variable [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)]

/-- The quotient of a hermitian vector bundle by a saturated submodule is projective, being the
carrier of the quotient bundle `Ē.quotient F`. -/
instance instProjectiveQuotient : Module.Projective (𝓞 K) (Ē ⧸ F) :=
  (Ē.quotient F).isProjective

/-- **Ranks add along a saturated sub-bundle**: `rank F + rank (Ē ⧸ F) = rank Ē`. -/
theorem rank_ofSubmodule_add_rank_quotient :
    (Ē.ofSubmodule F).rank + (Ē.quotient F).rank = Ē.rank := by
  rw [rank_def, rank_def, rank_def, add_comm]
  exact Submodule.finrank_quotient_add_finrank F

/-- The intersection of `G` with a saturated submodule `F` of `Ē` is a saturated submodule of the
sub-bundle on `G`. -/
instance instIsTorsionFreeQuotientSubmoduleOf (G : Submodule (𝓞 K) Ē) :
    -- The type of `N` makes this the module of the quotient bundle `(Ē.ofSubmodule G).quotient N`.
    letI N : Submodule (𝓞 K) (Ē.ofSubmodule G) := F.submoduleOf G
    Module.IsTorsionFree (𝓞 K) (Ē.ofSubmodule G ⧸ N) := by
  rw [Submodule.submoduleOf]
  exact Submodule.isTorsionFree_quotient_comap F G.subtype

section Subquotient

variable {F} {G : Submodule (𝓞 K) Ē}

/-- **A quotient of a sub-bundle is a sub-bundle of a quotient**: for submodules `F ≤ G` of `Ē` with
`F` saturated, the metric that `G ⧸ F` gets as a quotient of the sub-bundle on `G` is the one that
the image of `G` in `Ē ⧸ F` gets as a sub-bundle of the quotient bundle `Ē ⧸ F`. -/
def isometryEquivQuotientSubmoduleOf (hFG : F ≤ G) :
    HermitianMetric.IsometryEquiv ((Ē.ofSubmodule G).quotient (F.submoduleOf G)).metric
      ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).metric where
  -- `F.submoduleOf G` is by definition `F.comap G.subtype`, and the modules of the two bundles are
  -- by definition `G ⧸ F.submoduleOf G` and `G.map F.mkQ`.
  toLinearEquiv := G.quotientComapSubtypeEquivMapMkQ F
  form_tmul σ (x y : G ⧸ F.comap G.subtype) := by
    have hmap (z : G ⧸ F.comap G.subtype) : (G.quotientComapSubtypeEquivMapMkQ F z : Ē ⧸ F) =
        (F.comap G.subtype).mapQ F G.subtype le_rfl z := by
      induction z using Submodule.Quotient.induction_on with
      | H z => simp
    have hq := Ē.metric.quotient_comap G.subtype G.injective_subtype (N := F)
      (hFG.trans_eq G.range_subtype.symm)
    exact ((Ē.quotient F).ofSubmodule_form_tmul (G.map F.mkQ) σ _ _).trans <|
      (congrArg₂ (fun a b : Ē ⧸ F ↦ (Ē.metric.quotient F).form σ (1 ⊗ₜ a) (1 ⊗ₜ b))
        (hmap x) (hmap y)).trans <|
      ((Ē.metric.quotient F).comap_form_tmul _ _ σ x y).symm.trans <|
      congrArg (fun m : HermitianMetric K (G ⧸ F.comap G.subtype) ↦ m.form σ (1 ⊗ₜ x) (1 ⊗ₜ y))
        hq.symm

/-- The isometry sends the class of a vector of `G` to its class in `Ē ⧸ F`. -/
@[simp]
theorem isometryEquivQuotientSubmoduleOf_apply (hFG : F ≤ G) (x : G ⧸ F.submoduleOf G) :
    Ē.isometryEquivQuotientSubmoduleOf hFG x = G.quotientComapSubtypeEquivMapMkQ F x :=
  (rfl)

/-- The inverse isometry sends the class in `Ē ⧸ F` of a vector of `G` to its class in the quotient
of `G`. -/
@[simp]
theorem isometryEquivQuotientSubmoduleOf_symm_apply (hFG : F ≤ G) (x : G.map F.mkQ) :
    (Ē.isometryEquivQuotientSubmoduleOf hFG).symm x =
      (G.quotientComapSubtypeEquivMapMkQ F).symm x :=
  (Ē.isometryEquivQuotientSubmoduleOf hFG).symm_apply_eq.2
    ((Ē.isometryEquivQuotientSubmoduleOf_apply hFG _).trans (LinearEquiv.apply_symm_apply _ x)).symm

/-- The underlying linear equivalence of the isometry is
`Submodule.quotientComapSubtypeEquivMapMkQ`. -/
@[simp]
theorem toLinearEquiv_isometryEquivQuotientSubmoduleOf (hFG : F ≤ G) :
    (Ē.isometryEquivQuotientSubmoduleOf hFG).toLinearEquiv =
      G.quotientComapSubtypeEquivMapMkQ F :=
  (rfl)

/-- For submodules `F ≤ G` of `Ē` with `F` saturated, the ranks of `F` and of the sub-bundle of
`Ē ⧸ F` on the image of `G` add up to the rank of `G`. -/
theorem rank_ofSubmodule_add_rank_ofSubmodule_map_mkQ (hFG : F ≤ G) :
    (Ē.ofSubmodule F).rank + ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).rank =
      (Ē.ofSubmodule G).rank := by
  have hF := Ē.rank_ofSubmodule_submoduleOf G F
  rw [inf_eq_left.2 hFG] at hF
  have hG : ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).rank =
      ((Ē.ofSubmodule G).quotient (F.submoduleOf G)).rank := by
    rw [rank_def, rank_def]
    exact (Ē.isometryEquivQuotientSubmoduleOf hFG).toLinearEquiv.finrank_eq.symm
  rw [← hF, hG]
  exact (Ē.ofSubmodule G).rank_ofSubmodule_add_rank_quotient (F.submoduleOf G)

end Subquotient

/-- A section of the quotient map `Ē → Ē ⧸ F` of a saturated submodule, which exists because
`Ē ⧸ F` is projective. -/
def quotientSection : (Ē ⧸ F) →ₗ[𝓞 K] Ē :=
  (Module.projective_lifting_property F.mkQ LinearMap.id (Submodule.mkQ_surjective F)).choose

theorem mkQ_comp_quotientSection : F.mkQ ∘ₗ Ē.quotientSection F = LinearMap.id :=
  (Module.projective_lifting_property F.mkQ LinearMap.id (Submodule.mkQ_surjective F)).choose_spec

@[simp]
theorem mk_quotientSection (y : Ē ⧸ F) :
    (Submodule.Quotient.mk (Ē.quotientSection F y) : Ē ⧸ F) = y :=
  LinearMap.congr_fun (Ē.mkQ_comp_quotientSection F) y

end HermitianBundle

end TauCeti
