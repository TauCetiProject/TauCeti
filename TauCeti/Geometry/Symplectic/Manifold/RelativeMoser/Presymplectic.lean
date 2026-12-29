/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Regularize
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Moser's theorem for degenerate two-forms

Let `σ₀` and `σ₁` be closed two-forms on `M` with `σ₁ - σ₀ = dβ`, and write
`σ_s = σ₀ + s (σ₁ - σ₀)` for the path joining them. Moser's argument solves
`ι_{X} σ_s = -β` for a field `X`, whose flow carries `σ₁` back to `σ₀`. When the `σ_s` are
nondegenerate, `X` is determined by `β`. This file treats degenerate forms whose null directions are
known and do not move along the path: finitely many smooth vector fields `Z i` are null for `σ₀` and
`σ₁`, they span the null directions of every `σ_s`, and `β` vanishes on them.

Then the equation has a solution, unique up to null directions, and a Riemannian metric `g` selects
the solution orthogonal to them. To see that it is smooth, regularize the forms: the bilinear form

`B_s = σ_s + ∑ i, ⟨Z i, ·⟩ ⊗ ⟨Z i, ·⟩`

is nondegenerate, and because `β (Z i) = 0`, the solution of `B_s (X, ·) = -β` also satisfies
`σ_s (X, ·) = -β` and `⟨Z i, X⟩ = 0` (`LinearMap.BilinForm.apply_eq_of_regularize_apply_eq`). The
fields `Z i` need not be linearly independent.

The selected field depends only on `σ₀`, `σ₁`, `β` and `g`, not on the choice of the `Z i`, so the
resulting partial diffeomorphism commutes with every isometry of `g` preserving the forms and `β`.
With an invariant metric this is the input to the equivariant theorem, in
`TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Presymplectic.Orbit`, where the `Z i` are
fundamental vector fields.

## Main results

* `TauCeti.SmoothTwoForm.exists_isOpen_forall_ker_bilinFormAt_le_span`: that the fields `Z i` span
  the null directions along the path is an open condition.
* `TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_ker_le_span`: Moser's
  theorem for forms whose null directions are spanned by the fields `Z i`, natural with respect to
  the isometries preserving the data.

The empty family is the nondegenerate case. There the first result is
`TauCeti.SmoothTwoForm.exists_isOpen_forall_nondegenerate`, while
`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_mextDeriv_eq_sub` gives more
than the second: it needs no metric, `Φ` commutes with every diffeomorphism preserving the forms and
`β`, and the differential of `Φ` is the identity at the zeros of `β` where `β` has zero first jet.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 7.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm

/-! ### The regularized flat maps -/

section Regularize

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {ι : Type*} [Fintype ι]

/-- `LinearMap.BilinForm.regularize` for continuous bilinear forms: the form
`B + ∑ i, ⟨z i, ·⟩ ⊗ ⟨z i, ·⟩`, where `g = ⟨·, ·⟩`. -/
private def regularizeL (B g : V →L[ℝ] V →L[ℝ] ℝ) (z : ι → V) : V →L[ℝ] V →L[ℝ] ℝ :=
  B + ∑ i, (g (z i)).smulRight (g (z i))

variable {B g : V →L[ℝ] V →L[ℝ] ℝ} {z : ι → V}

private theorem regularizeL_apply (v w : V) :
    regularizeL B g z v w = B v w + ∑ i, g (z i) v * g (z i) w := by
  simp [regularizeL]

private theorem coe_regularizeL_apply (v : V) :
    (regularizeL B g z v : V →ₗ[ℝ] ℝ) = B.toBilinForm.regularize g.toBilinForm z v := by
  ext w
  simp [regularizeL_apply, LinearMap.BilinForm.regularize_apply]

private theorem injective_regularizeL_iff : Function.Injective (regularizeL B g z) ↔
    Function.Injective (B.toBilinForm.regularize g.toBilinForm z) := by
  simp only [Function.Injective, ← coe_regularizeL_apply, ContinuousLinearMap.coe_inj]

end Regularize

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {ι : Type*} {σ₀ σ₁ : SmoothTwoForm I M} {Z : ι → (x : M) → TangentSpace I x}

/-- The regularized flat maps of the slices of the Moser family, for a field `g` of bilinear forms
which is smooth at a point, form a section along the projection `ℝ × M → M` which is smooth over
this point. -/
private theorem contMDiffAt_regularize_flat [Fintype ι] (σ₀ σ₁ : SmoothTwoForm I M)
    {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p : ℝ × M}
    (hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g x)) p.2)
    (hZ : ∀ i, ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z i x⟩ : TangentBundle I M)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        (regularizeL ((σ₀ + Real.smoothTransition p.1 • (σ₁ - σ₀)).flat p.2) (g p.2)
          fun i ↦ Z i p.2)) p := by
  have hθ (i : ι) : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x : M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x
        (g x (Z i x))) p.2 := hg.clm_bundle_apply (hZ i p.2)
  have hS : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (∑ i, (g x (Z i x)).smulRight (g x (Z i x)))) p.2 :=
    ContMDiffAt.sum_section
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) fun i _ ↦
        (hθ i).clm_bundle_smulRight (hθ i)
  exact (contMDiff_flat_add_smoothTransition_smul_sub σ₀ σ₁ p).add_sectionAlong
    (hS.comp p contMDiffAt_snd)

variable [FiniteDimensional ℝ E]

/-- Where the fields `Z i` span the null directions of `σ`, the regularized flat map of `σ` is
invertible, for a positive definite form `g`. -/
private theorem isInvertible_regularize_flat [Fintype ι] {σ : SmoothTwoForm I M} {x : M}
    {g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hg : ∀ v ≠ 0, 0 < g v v)
    (hker : LinearMap.ker (σ.bilinFormAt x) ≤ Submodule.span ℝ (range fun i ↦ Z i x)) :
    (regularizeL (σ.flat x) g fun i ↦ Z i x).IsInvertible :=
  (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    ContinuousLinearMap.dual_finrank_eq.symm).2
    (injective_regularizeL_iff.2 <| by
      rw [toBilinForm_flat]
      exact LinearMap.BilinForm.injective_regularize (σ.isAlt_bilinFormAt x) hg hker)

/-- **Null directions spanned by given fields: an open condition.** Let `Z i` be finitely many
smooth vector fields which are null directions of both `σ₀` and `σ₁`. If at the points of a set `K`
they span all the null directions of every form of the path `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, then
they do so on an open neighbourhood of `K`. For the empty family this is
`TauCeti.SmoothTwoForm.exists_isOpen_forall_nondegenerate`. -/
theorem exists_isOpen_forall_ker_bilinFormAt_le_span [Finite ι]
    (hZ : ∀ i, ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z i x⟩ : TangentBundle I M))
    (hZ₀ : ∀ i x, Z i x ∈ LinearMap.ker (σ₀.bilinFormAt x))
    (hZ₁ : ∀ i x, Z i x ∈ LinearMap.ker (σ₁.bilinFormAt x)) {K : Set M}
    (hker : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.ker ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x) ≤
      Submodule.span ℝ (range fun i ↦ Z i x)) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ ∀ x ∈ N, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearMap.ker ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x) ≤
        Submodule.span ℝ (range fun i ↦ Z i x) := by
  have := Fintype.ofFinite ι
  have h (x : M) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearMap.ker ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt y) ≤
        Submodule.span ℝ (range fun i ↦ Z i y) := by
    -- Regularize with a local metric, so that `M` need not carry a global one.
    obtain ⟨g, hg, hgpos⟩ := exists_contMDiffOn_baseSet_symm_pos_isVonNBounded (IB := I) (n := ⊤)
      (F := E) (E := fun x : M ↦ TangentSpace I x) x
    have hx₀ := (trivializationAt E (fun x : M ↦ TangentSpace I x) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ x)
    have hpos : ∀ᶠ y in 𝓝 x, ∀ v ≠ 0, 0 < g y v v :=
      Filter.mem_of_superset hx₀ fun y hy ↦ (hgpos y hy).2.1
    -- The regularized flat maps are invertible over `x`, so they are near `x`, uniformly in time.
    have hinv : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
        (regularizeL ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat y) (g y)
          fun i ↦ Z i y).IsInvertible := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
      -- The bundles and the base map are given explicitly: unification would otherwise read the
      -- section along the identity of `M`.
      have h := ContinuousAt.eventually_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E)
        (F₂ := E →L[ℝ] ℝ) (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
        (b := Prod.snd) (x := (t, x))
        (ϕ := fun p : ℝ × M ↦ regularizeL ((σ₀ + Real.smoothTransition p.1 • (σ₁ - σ₀)).flat p.2)
          (g p.2) fun i ↦ Z i p.2)
        (contMDiffAt_regularize_flat (p := (t, x)) σ₀ σ₁ (hg.contMDiffAt hx₀) hZ).continuousAt
        (isInvertible_regularize_flat hpos.self_of_nhds
          (hker x hx _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))
      exact (continuous_swap.tendsto' (x, t) (t, x) rfl).eventually h
    filter_upwards [hinv, hpos] with y hy hgy s hs
    obtain ⟨t, ht, rfl⟩ := Real.smoothTransition.surjOn_Icc hs
    have hinj := injective_regularizeL_iff.1 (hy t ht).injective
    rw [toBilinForm_flat] at hinj
    exact LinearMap.BilinForm.ker_le_span_of_injective_regularize hgy
      (fun i ↦ by simp [LinearMap.mem_ker.1 (hZ₀ i y), LinearMap.mem_ker.1 (hZ₁ i y)]) hinj
  exact ⟨interior {y | ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.ker ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt y) ≤
    Submodule.span ℝ (range fun i ↦ Z i y)}, isOpen_interior,
    fun x hx ↦ mem_interior_iff_mem_nhds.2 (h x hx), fun _ hy ↦ interior_subset hy⟩

/-! ### The Moser field of a degenerate path -/

/-- The Moser vector field of the path `σ₀ + c(t) (σ₁ - σ₀)` and the primitive `β`, for a path whose
null directions are spanned by the fields `Z i`: the solution `X_t` of `B_t X_t = -c'(t) β`, for the
regularized flat maps `B_t`. -/
private def nullMoserField [Fintype ι] (σ₀ σ₁ : SmoothTwoForm I M) (β : SmoothForm I M ℝ 1)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Z : ι → (x : M) → TangentSpace I x) (t : ℝ) (x : M) : TangentSpace I x :=
  (regularizeL ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x) (g.inner x)
    fun i ↦ Z i x).inverse (-deriv Real.smoothTransition t • SmoothForm.degreeOneEquiv β x)

variable {β : SmoothForm I M ℝ 1}
  {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

omit [FiniteDimensional ℝ E] in
/-- The Moser field solves `σ_t (X_t, ·) = -c'(t) β` and is orthogonal to the null directions
`Z i`. -/
private theorem flat_nullMoserField [Fintype ι] {t : ℝ} {x : M}
    (hZ₀ : ∀ i, Z i x ∈ LinearMap.ker (σ₀.bilinFormAt x))
    (hZ₁ : ∀ i, Z i x ∈ LinearMap.ker (σ₁.bilinFormAt x)) (hβZ : ∀ i, β.val x ![Z i x] = 0)
    (hinv : (regularizeL ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x) (g.inner x)
      fun i ↦ Z i x).IsInvertible) :
    (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x (nullMoserField σ₀ σ₁ β g Z t x) =
        -deriv Real.smoothTransition t • SmoothForm.degreeOneEquiv β x ∧
      ∀ i, g.inner x (Z i x) (nullMoserField σ₀ σ₁ β g Z t x) = 0 := by
  have h := congrArg ContinuousLinearMap.toLinearMap (hinv.self_apply_inverse
    (-deriv Real.smoothTransition t • SmoothForm.degreeOneEquiv β x))
  rw [coe_regularizeL_apply, toBilinForm_flat] at h
  obtain ⟨h₁, h₂⟩ := LinearMap.BilinForm.apply_eq_of_regularize_apply_eq
    (SmoothForm.isAlt_bilinFormAt _ x).isRefl (g.pos x)
    (fun i ↦ by simp [LinearMap.mem_ker.1 (hZ₀ i), LinearMap.mem_ker.1 (hZ₁ i)])
    (fun i ↦ by simp [hβZ]) h
  refine ⟨ContinuousLinearMap.coe_injective ?_, h₂⟩
  rw [← h₁, ← toBilinForm_flat]
  -- `ContinuousLinearMap.toBilinForm` only forgets continuity.
  rfl

/-- **The Moser field is natural.** A diffeomorphism `h` preserving `σ₀`, `σ₁`, `β` and the metric
carries the Moser field to itself. It need not carry each field `Z i` to itself: it preserves their
span, the space of null directions. -/
private theorem mfderiv_nullMoserField [Fintype ι]
    (hZ₀ : ∀ i x, Z i x ∈ LinearMap.ker (σ₀.bilinFormAt x))
    (hZ₁ : ∀ i x, Z i x ∈ LinearMap.ker (σ₁.bilinFormAt x)) (hβZ : ∀ i x, β.val x ![Z i x] = 0)
    (hker : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.ker ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x) ≤
      Submodule.span ℝ (range fun i ↦ Z i x))
    (h : M ≃ₘ⟮I, I⟯ M) (h₀ : mpullback I I h σ₀.val = σ₀.val)
    (h₁ : mpullback I I h σ₁.val = σ₁.val) (hβ : mpullback I I h β.val = β.val)
    (hg : ∀ x (v w : TangentSpace I x),
      g.inner (h x) (mfderiv I I h x v) (mfderiv I I h x w) = g.inner x v w) (t : ℝ) (x : M) :
    mfderiv I I h x (nullMoserField σ₀ σ₁ β g Z t x) = nullMoserField σ₀ σ₁ β g Z t (h x) := by
  have hc : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hinv (y : M) := isInvertible_regularize_flat (g.pos y) (hker y _ hc)
  have hL : (mfderiv I I h x).IsInvertible := h.isInvertible_mfderiv (by simp)
  obtain ⟨hflat, horth⟩ := flat_nullMoserField (hZ₀ · x) (hZ₁ · x) (hβZ · x) (hinv x)
  set σ := σ₀ + Real.smoothTransition t • (σ₁ - σ₀)
  set X := nullMoserField σ₀ σ₁ β g Z t x
  -- `h` preserves the slice `σ`.
  have key := flat_add_smul_sub_apply_mfderiv_of_mpullback_eq h₀ h₁ (Real.smoothTransition t) x
  -- So `dh` maps the null directions at `x` onto those at `h x`, and `dh X` is orthogonal to them.
  have hZX (i : ι) : g.inner (h x) (Z i (h x)) (mfderiv I I h x X) = 0 := by
    obtain ⟨u, hu⟩ := hL.surjective (Z i (h x))
    have hZσ : Z i (h x) ∈ LinearMap.ker (σ.bilinFormAt (h x)) := by
      simp [σ, LinearMap.mem_ker.1 (hZ₀ i (h x)), LinearMap.mem_ker.1 (hZ₁ i (h x))]
    have hu0 : σ.flat x u = 0 := by
      ext w
      rw [← key, hu, mem_ker_bilinFormAt_iff_flat_eq_zero.1 hZσ, zero_apply, zero_apply]
    rw [← hu, hg]
    -- `u` is a null direction at `x`, so a combination of the `Z j x`, which are orthogonal to `X`.
    refine LinearMap.eqOn_span (f := (g.inner x).toBilinForm.flip X) (g := 0) ?_
      (hker x _ hc (mem_ker_bilinFormAt_iff_flat_eq_zero.2 hu0))
    rintro _ ⟨j, rfl⟩
    exact horth j
  -- Both sides solve the same equation, tested on the vectors `dh w`.
  refine (((hinv (h x)).inverse_apply_self _).symm.trans
    (congrArg _ (ContinuousLinearMap.ext fun w' ↦ ?_)))
  obtain ⟨w, rfl⟩ := hL.surjective w'
  rw [regularizeL_apply, Finset.sum_eq_zero fun i _ ↦ by rw [hZX, zero_mul], add_zero, key, hflat]
  simp only [smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, ← mpullback_apply_one, hβ]

/-- The Moser field of a path whose null directions are spanned by the fields `Z i` is smooth. -/
private theorem contMDiff_nullMoserField [Fintype ι]
    (hZ : ∀ i, ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z i x⟩ : TangentBundle I M))
    (hinv : ∀ t x, (regularizeL ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x) (g.inner x)
      fun i ↦ Z i x).IsInvertible) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, nullMoserField σ₀ σ₁ β g Z p.1 p.2⟩ : TangentBundle I M)) := by
  intro p
  exact (ContMDiffAt.clm_bundle_inverse (x := p) (b := Prod.snd)
    (ϕ := fun p : ℝ × M ↦ regularizeL ((σ₀ + Real.smoothTransition p.1 • (σ₁ - σ₀)).flat p.2)
      (g.inner p.2) fun i ↦ Z i p.2)
    (contMDiffAt_regularize_flat σ₀ σ₁ (g.contMDiff p.2) hZ) (hinv p.1 p.2)).clm_bundle_apply
      (contMDiff_neg_deriv_smoothTransition_smul_degreeOneEquiv β p)

variable [I.Boundaryless] [T2Space M]

/-- **Moser's theorem for degenerate forms with given null directions.** Let `σ₀` be a closed
two-form on a boundaryless Hausdorff manifold `M`, and let `σ₁ - σ₀ = dβ` for a smooth one-form `β`.
Let `Z i` be finitely many smooth vector fields which are null directions of `σ₀` and `σ₁` and on
which `β` vanishes, and suppose that they span the null directions of every form
`σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, at every point. Then, for a Riemannian metric `g` on `M`, there is
a smooth partial diffeomorphism `Φ` of `M` such that

* its source and its target contain every zero of `β`, and `Φ` fixes it;
* `Φ` pulls `σ₁` back to `σ₀` at every point of its source;
* the source of `Φ` is invariant under every isometry `h` of `g` which preserves `σ₀`, `σ₁` and
  `β`, and `Φ ∘ h = h ∘ Φ` there. The isometry need not preserve the fields `Z i`. -/
theorem exists_partialDiffeomorph_fix_mpullback_eq_of_ker_le_span [Finite ι]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h₀ : σ₀.IsClosed) (hβ : mextDeriv β.val = (σ₁ - σ₀).val)
    (hZ : ∀ i, ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z i x⟩ : TangentBundle I M))
    (hZ₀ : ∀ i x, Z i x ∈ LinearMap.ker (σ₀.bilinFormAt x))
    (hZ₁ : ∀ i x, Z i x ∈ LinearMap.ker (σ₁.bilinFormAt x)) (hβZ : ∀ i x, β.val x ![Z i x] = 0)
    (hker : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.ker ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x) ≤
      Submodule.span ℝ (range fun i ↦ Z i x)) :
    ∃ Φ : PartialDiffeomorph I I M M ∞,
      (∀ x, β.val x = 0 → x ∈ Φ.source ∧ x ∈ Φ.target ∧ Φ x = x) ∧
      (∀ x ∈ Φ.source, mpullback I I Φ σ₁.val x = σ₀.val x) ∧
      ∀ h : M ≃ₘ⟮I, I⟯ M, mpullback I I h σ₀.val = σ₀.val → mpullback I I h σ₁.val = σ₁.val →
        mpullback I I h β.val = β.val →
        (∀ x (v w : TangentSpace I x),
          g.inner (h x) (mfderiv I I h x v) (mfderiv I I h x w) = g.inner x v w) →
        ∀ x ∈ Φ.source, h x ∈ Φ.source ∧ Φ (h x) = h (Φ x) := by
  have := Fintype.ofFinite ι
  have hinv (t : ℝ) (x : M) := isInvertible_regularize_flat (g.pos x)
    (hker x _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
  obtain ⟨Φ, -, hΦ0, hΦσ, hΦh⟩ := exists_partialDiffeomorph_eq_timeDependentFlowOf_of_interior_eq
    h₀ hβ (contMDiff_nullMoserField (β := β) hZ hinv) fun t ↦ by
      funext x
      rw [interior_apply_eq_ofSubsingleton_flat,
        (flat_nullMoserField (hZ₀ · x) (hZ₁ · x) (hβZ · x) (hinv t x)).1]
      ext v
      have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hv]
      simp
  refine ⟨Φ, fun x hx ↦ hΦ0 x fun t ↦ ?_, hΦσ, fun h hh₀ hh₁ hhβ hg ↦
    hΦh h (mfderiv_nullMoserField hZ₀ hZ₁ hβZ hker h hh₀ hh₁ hhβ hg)⟩
  have hx' : SmoothForm.degreeOneEquiv β x = 0 := ContinuousLinearMap.ext fun v ↦ by simp [hx]
  simp [nullMoserField, hx']

end TauCeti.SmoothTwoForm
