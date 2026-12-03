/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.Density.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection

/-!
# The current of a form on an oriented manifold

Let `M` be a manifold of dimension `j + l` oriented by `o`, and `F` a `j`-form on `M`. The
`l`-current of `F` (`TauCeti.Manifold.Orientation.formCurrent o F`) is

`[F] ζ = ∫_M F ∧ ζ`

on test `l`-forms `ζ` (`TauCeti.Manifold.Orientation.formCurrent_apply`, for continuous `F`). A
typical example is the curvature current `(2π)⁻¹ ∫ i F_A ∧ ζ` of a unitary connection on a
Hermitian line bundle over a closed four-manifold, whose weak limits are studied through their
mass.

**Construction.** An `l`-current of `M` is a distributional section of the bundle of
density-valued `l`-vectors (`TauCeti.Current`). The form `F` defines such a section: at `x` it
sends an `l`-covector `ψ` to the density of the top form `F x ∧ ψ` for the orientation of the
tangent space (`TauCeti.Manifold.Orientation.formCurrentSection`). The current of `F` is the
distributional section of this field (`TauCeti.BundleDistribution.ofSection`). A test form `ζ`
pairs with it to the density of `F ∧ ζ`, whose integral is the oriented integral of `F ∧ ζ`
(`TauCeti.integralTopForm_eq_integralDensity`).

**Continuity.** For a continuous form `F` the field is continuous
(`TauCeti.Manifold.Orientation.continuous_formCurrentSection`), hence locally integrable. In the
preferred trivializations at a point `x₀`, its value at `y` sends a model `l`-covector `ψ` to the
wedge of the coordinates of `F y` with `ψ`, evaluated on a fixed basis of the model, times the sign
of that basis for the tangent orientation read in the chart. That sign is locally constant, since
the tangent orientation of an oriented manifold is a continuous orientation of the tangent bundle.

**Stokes' theorem.** The current depends linearly on the form
(`TauCeti.Manifold.Orientation.formCurrent_smul`, `TauCeti.Manifold.Orientation.formCurrent_add`).
On a manifold without boundary, the Leibniz rule `d (F ∧ ζ) = dF ∧ ζ + (-1) ^ j F ∧ dζ` and
`∫_M d (F ∧ ζ) = 0` give `[F] (dζ) = (-1) ^ (j + 1) [dF] ζ` for `C¹` forms `F`: the boundary of
the current of `F` is `(-1) ^ (j + 1)` times the current of `dF`
(`TauCeti.Manifold.Orientation.boundaryCLM_formCurrent`). In particular the current of a closed
form is closed (`TauCeti.Manifold.Orientation.boundaryCLM_formCurrent_of_mextDeriv_eq_zero`). The
Euclidean counterpart, for forms on an open subset of an oriented vector space, is
`Orientation.formCurrent`.

## Main definitions

* `TauCeti.Manifold.Orientation.formCurrentSection`: the density-valued `l`-vector field of `F`.
* `TauCeti.Manifold.Orientation.formCurrent`: the current `ζ ↦ ∫_M F ∧ ζ` of `F`.

## Main results

* `TauCeti.Manifold.Orientation.continuous_formCurrentSection`: the field of a continuous form is
  continuous.
* `TauCeti.Manifold.Orientation.formCurrent_apply`: `[F] ζ = ∫_M F ∧ ζ` for continuous `F`.
* `TauCeti.Manifold.Orientation.formCurrent_smul`, `TauCeti.Manifold.Orientation.formCurrent_zero`,
  `TauCeti.Manifold.Orientation.formCurrent_neg`, `TauCeti.Manifold.Orientation.formCurrent_add`:
  linearity in the form.
* `TauCeti.Manifold.Orientation.boundaryCLM_formCurrent`: Stokes' theorem
  `∂[F] = (-1) ^ (j + 1) [dF]` for `C¹` forms on a manifold without boundary.
* `TauCeti.Manifold.Orientation.boundaryCLM_formCurrent_of_mextDeriv_eq_zero`: closed forms give
  closed currents.

## References

* G. de Rham, *Variétés différentiables*, Hermann, 1955, Chapter III (currents on manifolds, and
  the currents of forms).
* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7 (currents represented by
  integration).
-/

public section

noncomputable section

open Bundle Set Module Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {j l : ℕ}

/-! ### Changes of degree -/

/-- A density of degree `m` read in degree `m'`, for `m = m'`: its value on an `m'`-tuple `v` is
its value on the `m`-tuple `v ∘ Fin.cast h`. -/
private def castDegree {V : Type*} [AddCommGroup V] [Module ℝ V] {m m' : ℕ} (h : m = m') :
    Density V m →ₗ[ℝ] Density V m' where
  toFun μ := ⟨fun v ↦ μ (v ∘ Fin.cast h), fun T v ↦ μ.comp_apply T (v ∘ Fin.cast h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem castDegree_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {m m' : ℕ}
    (h : m = m') (μ : Density V m) (v : Fin m' → V) :
    castDegree h μ v = μ (v ∘ Fin.cast h) := (rfl)

/-- Integration of densities does not see a change of degree. -/
private theorem integralDensity_castDegree {m m' : ℕ} (h : m = m') (μ : RoughDensity I M m) :
    integralDensity (fun x ↦ castDegree h (μ x)) = integralDensity μ := by
  subst h
  congr

/-- A density is integrable exactly when its reading in another, equal, degree is. -/
private theorem integrableDensity_castDegree_iff {m m' : ℕ} (h : m = m')
    (μ : RoughDensity I M m) :
    IntegrableDensity (fun x ↦ castDegree h (μ x)) ↔ IntegrableDensity μ := by
  subst h
  rfl

/-- A change of degree preserves the integrability of top forms. -/
private theorem integrableTopForm_cast {m m' : ℕ} (h : m = m') (φ : RoughForm I M ℝ m) :
    IntegrableTopForm (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) h φ) ↔
      IntegrableTopForm φ := by
  subst h
  rfl

/-- Integrating a top form against an orientation reindexed along `Fin m ≃ Fin m'` is integrating
the form, read in degree `m`, against the original orientation. -/
private theorem integralTopForm_reindex_finCongr [FiniteDimensional ℝ E] {m m' : ℕ} (h : m = m')
    (o : Manifold.Orientation I M (Fin m)) (φ : RoughForm I M ℝ m') :
    integralTopForm (o.reindex (finCongr h)) φ =
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) h.symm φ) := by
  subst h
  rw [finCongr_refl, Manifold.Orientation.reindex_refl]
  rfl

namespace Manifold.Orientation

variable [FiniteDimensional ℝ E]

/-- The degree `j + l` of an orientation indexed by `Fin (j + l)` is the dimension of `M`. -/
private theorem add_eq_finrank (o : Manifold.Orientation I M (Fin (j + l))) :
    j + l = finrank ℝ E := by
  simpa using o.card_eq

/-- The basis of the model `E` indexed by `Fin (j + l)`. -/
private def modelBasis (o : Manifold.Orientation I M (Fin (j + l))) : Basis (Fin (j + l)) ℝ E :=
  (finBasis ℝ E).reindex (finCongr o.add_eq_finrank.symm)

variable [IsManifold I ∞ M] (o : Manifold.Orientation I M (Fin (j + l))) (F : RoughForm I M ℝ j)

/-! ### The density-valued `l`-vector field of a form -/

/-- The density-valued `l`-vector at `x` of a `j`-form `F` on a manifold of dimension `j + l`
oriented by `o`: it sends an `l`-covector `ψ` at `x` to the density of the top form `F x ∧ ψ` for
the orientation of the tangent space. -/
def formCurrentSection (x : M) :
    (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x :=
  haveI := o.fact_finrank_tangentSpace x
  LinearMap.toContinuousLinearMap <| (castDegree o.add_eq_finrank) ∘ₗ
    { toFun ψ := (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (F x) ψ).toAlternatingMap.toDensity
            (o.orientationAt x)
      map_add' ψ ψ' := by
        rw [ContinuousAlternatingMap.pairedWedge_add_right,
          ContinuousAlternatingMap.toAlternatingMap_add, AlternatingMap.toDensity_add]
      map_smul' c ψ := by
        rw [ContinuousAlternatingMap.pairedWedge_smul_right,
          ContinuousAlternatingMap.toAlternatingMap_smul, AlternatingMap.toDensity_smul,
          RingHom.id_apply] }

/-- The density-valued `l`-vector of `F` at `x` evaluates an `l`-covector `ψ` on a tuple `v` of
tangent vectors to the density of `F x ∧ ψ` on `v`, read in degree `j + l`. -/
theorem formCurrentSection_apply (x : M) (ψ : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ)
    (v : Fin (finrank ℝ E) → TangentSpace I x) :
    o.formCurrentSection F x ψ v =
      haveI := o.fact_finrank_tangentSpace x
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (F x) ψ).toAlternatingMap.toDensity
          (o.orientationAt x) (v ∘ Fin.cast (by simpa using o.card_eq)) := (rfl)

/-- Evaluated on the value of an `l`-form `α`, the density-valued `l`-vector of `F` is the density
of the top form `F ∧ α`. -/
theorem formCurrentSection_apply_apply (α : RoughForm I M ℝ l) (x : M)
    (v : Fin (finrank ℝ E) → TangentSpace I x) :
    o.formCurrentSection F x (α x) v =
      (F.wedge α).toDensity o x (v ∘ Fin.cast (by simpa using o.card_eq)) := by
  have := o.fact_finrank_tangentSpace x
  rw [formCurrentSection_apply]
  -- Both densities take the value of `F ∧ α` at `x` on positively oriented bases.
  let b : Basis (Fin (j + l)) ℝ (TangentSpace I x) := finBasisOfFinrankEq ℝ _ Fact.out
  rw [Density.apply_eq_abs_det_mul _ b, Density.apply_eq_abs_det_mul ((F.wedge α).toDensity o x) b,
    RoughForm.toDensity_apply_basis, AlternatingMap.toDensity_apply_basis, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply']
  rfl

private theorem formCurrentSection_apply_apply_eq (α : RoughForm I M ℝ l) (x : M) :
    o.formCurrentSection F x (α x) = castDegree o.add_eq_finrank ((F.wedge α).toDensity o x) := by
  ext v
  rw [formCurrentSection_apply_apply, castDegree_apply]

omit [FiniteDimensional ℝ E] in
/-- In the preferred trivializations at `x₀`, the inverse chart of the bundle of `l`-covectors
sends a model `l`-covector `ψ` to the `l`-covector at `y` whose coordinates are `ψ`. -/
private theorem compContinuousLinearMap_symm_continuousLinearEquivAt {x₀ y : M}
    (hyA : y ∈ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x₀).baseSet)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    ((Trivialization.continuousLinearEquivAt ℝ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x₀) y hyA).symm ψ).compContinuousLinearMap
        ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ y) = ψ := by
  set θ := (Trivialization.continuousLinearEquivAt ℝ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x₀) y hyA).symm ψ with hθ
  have h := (Trivialization.continuousLinearEquivAt ℝ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x₀) y hyA).apply_symm_apply ψ
  have h2 : Trivialization.continuousLinearEquivAt ℝ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x₀) y hyA θ =
      (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x₀ ⟨y, θ⟩).2 :=
    Trivialization.continuousLinearEquivAt_apply' _ ⟨y, θ⟩ ((Trivialization.mem_source _).2 hyA)
  rw [← hθ, h2, FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd] at h
  exact h

/-- In the preferred trivialization at `x₀`, the density-valued `l`-vector of `F` at `y`, applied
to an `l`-covector `θ`, is read on the model basis carried to `T_y M`: the sign of that basis for
the orientation, times `F y ∧ θ` on it. -/
private theorem continuousLinearEquivAt_formCurrentSection_apply {x₀ y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)
    (hyD : y ∈ (trivializationAt ℝ (DensityBundle I M) x₀).baseSet)
    (θ : TangentSpace I y [⋀^Fin l]→L[ℝ] ℝ) :
    Trivialization.continuousLinearEquivAt ℝ (trivializationAt ℝ (DensityBundle I M) x₀) y hyD
        (o.formCurrentSection F y θ) =
      (o.orientationAt y).signBasis ((modelBasis o).map
        ((trivializationAt E (TangentSpace I : M → Type _) x₀).linearEquivAt ℝ y hy).symm) *
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (F y) θ ((modelBasis o).map
          ((trivializationAt E (TangentSpace I : M → Type _) x₀).linearEquivAt ℝ y hy).symm) := by
  -- The density chart evaluates a density on the frame of the tangent chart.
  have h3 : Trivialization.continuousLinearEquivAt ℝ
      (trivializationAt ℝ (fun x ↦ Density (TangentSpace I x) (finrank ℝ E)) x₀) y hyD
        (o.formCurrentSection F y θ) =
      (trivializationAt ℝ (fun x ↦ Density (TangentSpace I x) (finrank ℝ E)) x₀
        ⟨y, o.formCurrentSection F y θ⟩).2 :=
    Trivialization.continuousLinearEquivAt_apply' _ ⟨y, _⟩ ((Trivialization.mem_source _).2 hyD)
  rw [h3, Density.trivializationAt_eq, Trivialization.density_apply]
  dsimp only
  rw [formCurrentSection_apply]
  have := o.fact_finrank_tangentSpace y
  -- That frame, read in degree `j + l`, is the model basis carried to `T_y M` by the chart.
  have hBv : (fun i ↦ (trivializationAt E (TangentSpace I : M → Type _) x₀).symm y
      (finBasis ℝ E i)) ∘ Fin.cast o.add_eq_finrank = ⇑((modelBasis o).map
        ((trivializationAt E (TangentSpace I : M → Type _) x₀).linearEquivAt ℝ y hy).symm) := by
    ext i
    simp [modelBasis, Trivialization.linearEquivAt_symm_apply]
  rw [hBv, AlternatingMap.toDensity_apply_basis]
  rfl

/-- In the preferred trivializations at `x₀`, the density-valued `l`-vector of `F` at `y` sends an
`l`-covector `ψ` of the model to `F ∧ ψ` read in coordinates on the model basis, weighted by the
sign of that basis for the tangent orientation read in coordinates. -/
private theorem inCoordinates_formCurrentSection_apply {x₀ y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    ContinuousLinearMap.inCoordinates (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ℝ (DensityBundle I M) x₀ y x₀ y
        (o.formCurrentSection F y) ψ =
      ((trivializationAt E (TangentSpace I : M → Type _) x₀).mapOrientation (Fin (j + l)) hy
          (o.orientationAt y)).signBasis (modelBasis o) *
        ContinuousAlternatingMap.wedge
          (ContinuousAlternatingMap.inCoordinates E ℝ x₀ y x₀ y (F y)) ψ (modelBasis o) := by
  have hyD : y ∈ (trivializationAt ℝ (DensityBundle I M) x₀).baseSet := by
    rw [DensityBundle.baseSet_trivializationAt]
    simpa using hy
  have hyA : y ∈ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x₀).baseSet := by
    simpa using hy
  rw [ContinuousLinearMap.inCoordinates_eq hyA hyD]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [continuousLinearEquivAt_formCurrentSection_apply o F hy hyD]
  set e := (trivializationAt E (TangentSpace I : M → Type _) x₀).linearEquivAt ℝ y hy with he
  congr 1
  · -- The sign of the carried basis for `T_y M` is that of the model basis in coordinates.
    have hBe : ((modelBasis o).map e.symm).map e = modelBasis o := by
      ext i
      simp [he, Trivialization.apply_mk_symm _ hy]
    rw [Trivialization.mapOrientation_apply, ← he,
      ← Orientation.signBasis_map (o.orientationAt y) ((modelBasis o).map e.symm) e, hBe]
  · -- `F y ∧ θ` on the carried basis is the wedge of their coordinates on the model basis.
    have hBf : ⇑((modelBasis o).map e.symm) =
        (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ y ∘ ⇑(modelBasis o) := by
      ext i
      simp only [he, Basis.map_apply, Trivialization.linearEquivAt_symm_apply, Function.comp_apply]
      exact (Trivialization.symmL_apply _ hy _).symm
    rw [hBf, ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
      compContinuousLinearMap_symm_continuousLinearEquivAt hyA, ContinuousAlternatingMap.wedge_def]
    congr 2
    ext v
    simp [ContinuousAlternatingMap.inCoordinates]

variable {F} in
/-- **The density-valued `l`-vector field of a continuous form is continuous.** In the preferred
trivializations at `x₀`, it reads near `x₀` as the wedge with the coordinates of `F`, evaluated on
a basis of the model, times the sign of that basis for the tangent orientation, which is locally
constant. -/
theorem continuous_formCurrentSection
    (hF : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F x)) :
    Continuous fun x ↦
      TotalSpace.mk' ((E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) x (o.formCurrentSection F x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  -- The coordinates of `F` in the trivialization at `x₀` are continuous at `x₀`.
  have hFc := ((continuousAt_continuousAlternatingMap_bundle _).1 (hF.continuousAt (x := x₀))).2
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  -- Near `x₀` the tangent orientation reads as a single orientation of the model.
  have hev := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq
    (trivializationAt E (TangentSpace I : M → Type _) x₀) hx₀
  simp only [Manifold.Orientation.toVectorBundleOrientation_apply] at hev
  have hbase : ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    (trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds hx₀
  refine ContinuousAt.congr (f := fun y ↦
    (((trivializationAt E (TangentSpace I : M → Type _) x₀).mapOrientation (Fin (j + l)) hx₀
        (o.orientationAt x₀)).signBasis (modelBasis o) : ℝ) •
      (ContinuousAlternatingMap.wedgeApplyCLM ⇑(modelBasis o)).flip
        (ContinuousAlternatingMap.inCoordinates E ℝ x₀ y x₀ y (F y))) ?_ ?_
  · exact ((ContinuousAlternatingMap.wedgeApplyCLM ⇑(modelBasis o)).flip.continuous.continuousAt
      |>.comp hFc).const_smul (_ : ℝ)
  · filter_upwards [hev, hbase] with y hy hyb
    ext ψ
    rw [inCoordinates_formCurrentSection_apply o F hyb]
    simp [hy hyb]

/-- The density-valued `l`-vector field is homogeneous in the form. -/
theorem formCurrentSection_smul (c : ℝ) (x : M) :
    o.formCurrentSection (c • F) x = c • o.formCurrentSection F x := by
  ext ψ v
  simp [formCurrentSection_apply, ContinuousAlternatingMap.pairedWedge_smul_left,
    AlternatingMap.toDensity_smul]

/-- The density-valued `l`-vector field is additive in the form. -/
theorem formCurrentSection_add (F' : RoughForm I M ℝ j) (x : M) :
    o.formCurrentSection (F + F') x = o.formCurrentSection F x + o.formCurrentSection F' x := by
  ext ψ v
  simp [formCurrentSection_apply, ContinuousAlternatingMap.pairedWedge_add_left,
    AlternatingMap.toDensity_add]

/-! ### The current of a form -/

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The **current of a form**: for a `j`-form `F` on a manifold `M` oriented by `o`, of dimension
`j + l`, the `l`-current `[F] ζ = ∫_M F ∧ ζ` on test `l`-forms `ζ`
(`TauCeti.Manifold.Orientation.formCurrent_apply`, for continuous `F`). It is the distributional
section of the density-valued `l`-vector field of `F`
(`TauCeti.Manifold.Orientation.formCurrentSection`), and is zero when that field is not locally
integrable. -/
def formCurrent : Current I M l :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  BundleDistribution.ofSection I ((E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) (o.formCurrentSection F)

variable {F}

/-- **The current of a continuous form** `F` evaluates a test form `ζ` to the integral of the top
form `F ∧ ζ` over `M`. -/
theorem formCurrent_apply (hF : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F x))
    (s : TestForm I M l) :
    o.formCurrent F s = integralTopForm o (F.wedge ⇑(TestForm.formEquiv s)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [formCurrent, BundleDistribution.ofSection_apply
    ((o.continuous_formCurrentSection hF).locallyIntegrableSection I),
    integralTopForm_eq_integralDensity, ← integralDensity_castDegree o.add_eq_finrank]
  congr
  funext x
  rw [← TestForm.apply_formEquiv_apply, formCurrentSection_apply_apply_eq]

include o in
/-- On an oriented manifold, the top form `F ∧ ζ` of a continuous form `F` and a test form `ζ` is
integrable. -/
private theorem integrableTopForm_wedge_formEquiv
    (hF : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F x)) (s : TestForm I M l) :
    IntegrableTopForm (F.wedge ⇑(TestForm.formEquiv s)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h := ((o.continuous_formCurrentSection hF).locallyIntegrableSection I).integrableDensity s
  simp_rw [← TestForm.apply_formEquiv_apply, formCurrentSection_apply_apply_eq] at h
  rwa [integrableDensity_castDegree_iff, integrableDensity_toDensity_iff] at h

variable (F) in
/-- The current of a form is homogeneous in the form. -/
@[simp]
theorem formCurrent_smul (c : ℝ) : o.formCurrent (c • F) = c • o.formCurrent F := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h : o.formCurrentSection (c • F) = c • o.formCurrentSection F :=
    funext (o.formCurrentSection_smul F c)
  rw [formCurrent, formCurrent, h, BundleDistribution.ofSection_smul]

/-- The current of the zero form is zero. -/
@[simp]
theorem formCurrent_zero : o.formCurrent (0 : RoughForm I M ℝ j) = 0 := by
  simpa using o.formCurrent_smul (0 : RoughForm I M ℝ j) 0

variable (F) in
/-- The current of the negated form is the negated current. -/
@[simp]
theorem formCurrent_neg : o.formCurrent (-F) = -o.formCurrent F := by
  simpa using o.formCurrent_smul F (-1)

/-- The current of a sum of continuous forms is the sum of their currents. -/
theorem formCurrent_add {F' : RoughForm I M ℝ j}
    (hF : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F x))
    (hF' : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F' x)) :
    o.formCurrent (F + F') = o.formCurrent F + o.formCurrent F' := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h : o.formCurrentSection (F + F') =
      fun x ↦ o.formCurrentSection F x + o.formCurrentSection F' x :=
    funext (o.formCurrentSection_add F F')
  rw [formCurrent, formCurrent, formCurrent, h, BundleDistribution.ofSection_add
    ((o.continuous_formCurrentSection hF).locallyIntegrableSection I)
    ((o.continuous_formCurrentSection hF').locallyIntegrableSection I)]

/-! ### Stokes' theorem -/

omit o in
/-- **Stokes' theorem for the current of a form.** On a manifold without boundary oriented by
`o`, the boundary of the current of a `C¹` `j`-form `F` is, up to the sign `(-1) ^ (j + 1)`, the
current of its exterior derivative: `[F] (dζ) = ∫ F ∧ dζ = (-1) ^ (j + 1) ∫ dF ∧ ζ` for every
test form `ζ`. The current of the `(j + 1)`-form `dF` uses the orientation `o` with its index
reassociated. -/
theorem boundaryCLM_formCurrent {k : ℕ} (o : Manifold.Orientation I M (Fin (j + (k + 1))))
    (hF : IsSmoothForm I 1 F) :
    Current.boundaryCLM (o.formCurrent F) =
      (-1 : ℝ) ^ (j + 1) • (o.reindex (finCongr (by omega))).formCurrent (mextDeriv F) := by
  have hF₀ : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F x) :=
    hF.contMDiff.continuous
  have hdF : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin (j + 1)]→L[ℝ] ℝ) x (mextDeriv F x) :=
    hF.continuous_mextDeriv.contMDiff.continuous
  ext s
  set α : RoughForm I M ℝ k := ⇑(TestForm.formEquiv s) with hαdef
  have hα : IsSmoothForm I 1 α := (isSmoothForm_def 1 _).2
    ((TestForm.formEquiv s).contMDiff.of_le (by simp))
  rw [Current.boundaryCLM_apply, formCurrent_apply o hF₀, TestForm.coe_formEquiv_extDerivCLM,
    _root_.smul_apply, formCurrent_apply _ hdF, integralTopForm_reindex_finCongr, smul_eq_mul,
    ← hαdef]
  -- By the Leibniz rule, `d (F ∧ α) = dF ∧ α + (-1) ^ j F ∧ dα`.
  have hL : mextDeriv (F.wedge α) =
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
        (show j + 1 + k = j + k + 1 by omega) ((mextDeriv F).wedge α) +
        (-1 : ℝ) ^ j • F.wedge (mextDeriv α) := by
    funext x
    ext v
    rw [mextDeriv_wedge (hF.contMDiff.mdifferentiableAt one_ne_zero)
      (hα.contMDiff.mdifferentiableAt one_ne_zero) v, Pi.add_apply, _root_.add_apply,
      RoughForm.cast_apply, Pi.smul_apply, _root_.smul_apply]
    rfl
  -- The integral of `d (F ∧ α)` vanishes, `F ∧ α` being compactly supported.
  have hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (j + k)]→L[ℝ] ℝ) (F.wedge α)) := by
    refine (TestForm.formEquiv s).isCompact_tsupport.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx ↦ ?_)
    intro h0
    apply hx
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', show α x = 0 from h0]
    simp only [ContinuousAlternatingMap.pairedWedge_zero_right]
    rfl
  have hS := integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary
    (o : Manifold.Orientation I M (Fin (j + k + 1))) (hF.wedge hα) hc
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  have hi₁ := (integrableTopForm_cast (show j + 1 + k = j + k + 1 by omega) _).2
    (integrableTopForm_wedge_formEquiv
      (o.reindex (finCongr (show j + (k + 1) = j + 1 + k by omega))) hdF s)
  have hi₂ := (integrableTopForm_wedge_formEquiv o hF₀ (TestForm.extDerivCLM s)).smul
    ((-1 : ℝ) ^ j)
  rw [TestForm.coe_formEquiv_extDerivCLM, ← hαdef] at hi₂
  rw [hL, integralTopForm_add_of_integrable _ hi₁ hi₂, integralTopForm_smul, ← hαdef] at hS
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1 : ℝ) ^ j * hS - integralTopForm o (F.wedge (mextDeriv α)) * hsq

omit o in
/-- **Stokes' theorem for the current of a closed form.** On a manifold without boundary, the
current of a closed `C¹` form has zero boundary: `[F] (dζ) = ∫ F ∧ dζ = 0` for every test form
`ζ`. -/
theorem boundaryCLM_formCurrent_of_mextDeriv_eq_zero {k : ℕ}
    (o : Manifold.Orientation I M (Fin (j + (k + 1)))) (hF : IsSmoothForm I 1 F)
    (hdF : mextDeriv F = 0) :
    Current.boundaryCLM (o.formCurrent F) = 0 := by
  rw [boundaryCLM_formCurrent o hF, hdF, formCurrent_zero, smul_zero]

end Manifold.Orientation

end TauCeti
