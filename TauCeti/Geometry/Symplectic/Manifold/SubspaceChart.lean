/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.Equiv.SubmodulePreimage
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.TwoForm.Closed
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.OpenPartialHomeomorph.SubsetPreimage

/-!
# Symplectic submanifolds of a normed space with a constant form

Let `Ω` be a continuous alternating bilinear form on a normed space `X`, which may have infinite
dimension. The pullback of `Ω`, as a constant two-form, along a smooth map `ψ` from an open subset
of a finite-dimensional space is closed. If it is nondegenerate at a point, then it is symplectic
near that point.

This applies to submanifolds `S` of `X` that are straightened by a local diffeomorphism `φ` of `X`,
`S = φ⁻¹(ℋ)` near `0` for a finite-dimensional subspace `ℋ`, such as the finite-dimensional models
of the solutions of an elliptic equation. If `φ` is tangent to the identity at `0` and `Ω` is
nondegenerate on `ℋ`, then `S` is symplectic near `0`, with a chart by an open subset of `ℋ`. If the
derivative of a function `m` on `X` is `Ω(T a, ·)` for a vector field `T` that is tangent to `S`,
then `T` restricts to the Hamiltonian vector field of `m` on `S`, although `Ω` need not be
nondegenerate on `X` in any sense.

## Main definitions

* `TauCeti.SymplecticSubspaceChart`: a symplectic chart at `0` of a subset of `X` by a subspace.
* `TauCeti.SymplecticSubspaceChart.hamiltonianVelocity`: the Hamiltonian vector field of a function
  on the chart, with values in `X`.

## Main results

* `TauCeti.SmoothTwoForm.exists_opens_isSymplectic_mpullback_const`: the pullback of a constant form
  is symplectic near a point where it is nondegenerate.
* `TauCeti.SymplecticSubspaceChart.nonempty_of_openPartialHomeomorph`: existence of charts.
* `TauCeti.SymplecticSubspaceChart.exists_range_subset_of_openPartialHomeomorph`: existence of
  charts with range in a given neighbourhood of `0`.
* `TauCeti.SymplecticSubspaceChart.apply_hamiltonianVelocity`: Hamilton's equation in `X`.
* `TauCeti.SymplecticSubspaceChart.hamiltonianVelocity_comp`: Hamiltonian vector fields on a chart.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2, where the method is used for
  the space of connections.
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- **Pullbacks of constant forms are symplectic near a point of nondegeneracy.** Let `ψ` be a
smooth map from an open subset `W` of a finite-dimensional space to a normed space with a continuous
alternating form `Ω`. If the pullback of `Ω` along the derivative of `ψ` at `y₀ ∈ W` is
nondegenerate, then the pullback of the constant two-form `Ω` along `ψ` is symplectic on an open
neighbourhood of `y₀` in `W`. -/
theorem exists_opens_isSymplectic_mpullback_const [FiniteDimensional ℝ V]
    {Ω : X →L[ℝ] X →L[ℝ] ℝ} (hΩ : ∀ v, Ω v v = 0) {ψ : V → X} {W : Set V} (hW : IsOpen W)
    (hψ : ContDiffOn ℝ ∞ ψ W) {y₀ : V} (hy₀ : y₀ ∈ W)
    (hnd : ∀ v, (∀ w, Ω (fderiv ℝ ψ y₀ v) (fderiv ℝ ψ y₀ w) = 0) → v = 0) :
    ∃ U : Opens V, y₀ ∈ U ∧ (U : Set V) ⊆ W ∧
      ∃ hU : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, X) ∞ (ψ ∘ (Subtype.val : U → V)),
        IsSymplectic (SmoothForm.mpullback _ hU (const Ω)) := by
  -- The pulled back bilinear forms depend continuously on the point.
  let F : V → V →L[ℝ] V →L[ℝ] ℝ := fun y ↦ Ω.bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y)
  have hd : ContinuousAt (fderiv ℝ ψ) y₀ :=
    (hψ.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds hy₀)
  have hcont : ContinuousAt F y₀ := continuousAt_const.clm_bilinearComp hd hd
  have h₀ : (F y₀).toBilinForm.Nondegenerate :=
    .ofSeparatingLeft fun v hv ↦ hnd v fun w ↦ hv w
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1
    ((hcont.eventually_toBilinForm_nondegenerate h₀).and (hW.mem_nhds hy₀))
  have hU' : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, X) ∞ (ψ ∘ (Subtype.val : (⟨U, hUo⟩ : Opens V) → V)) :=
    fun y ↦ ((hψ.contDiffAt (hW.mem_nhds (hU y y.property).2)).contMDiffAt).comp y
      contMDiff_subtypeVal.contMDiffAt
  refine ⟨⟨U, hUo⟩, hyU, fun y hy ↦ (hU y hy).2, hU', ?_⟩
  refine ⟨SmoothForm.IsClosed.mpullback (isClosed_const Ω) _ hU', ?_⟩
  refine isNondegenerate_iff_separatingLeft.2 fun y v hv ↦ (hU y y.property).1.1 v fun w ↦ ?_
  exact (eval₂_mpullback_const hΩ _ y v w).symm.trans (hv w)

end SmoothTwoForm

/-! ### Charts of subsets of a normed space by a subspace -/

/-- A **symplectic chart at `0`** of a subset `S` of a normed space `X` with a continuous bilinear
form `Ω`, by an open neighbourhood `source` of `0` in a subspace `ℋ`: a smooth embedding `toFun` of
`source` in `X`, tangent at `0` to the inclusion of `ℋ`, whose range is `S` near `0`, together with
a symplectic form `form` on `source`, the restriction of `Ω`. -/
structure SymplecticSubspaceChart {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : X →L[ℝ] X →L[ℝ] ℝ) (ℋ : Submodule ℝ X) (S : Set X) where
  /-- The domain of the chart, an open subset of the subspace. -/
  source : Opens ℋ
  zero_mem_source : 0 ∈ source
  /-- The embedding of the domain in the normed space. -/
  toFun : source → X
  /-- The restriction of the bilinear form to the domain. -/
  form : SmoothTwoForm 𝓘(ℝ, ℋ) source
  contMDiff_toFun : ContMDiff 𝓘(ℝ, ℋ) 𝓘(ℝ, X) ∞ toFun
  isEmbedding_toFun : Topology.IsEmbedding toFun
  /-- Near `0`, the range is the given subset. -/
  exists_range_eq : ∃ N ∈ 𝓝 (0 : X), range toFun = N ∩ S
  map_zero' : toFun ⟨0, zero_mem_source⟩ = 0
  /-- The chart is tangent at `0` to the inclusion of the subspace. -/
  mfderiv_zero_apply (v : ℋ) :
    mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) toFun ⟨0, zero_mem_source⟩ v = (v : X)
  isSymplectic_form : form.IsSymplectic
  /-- The form is the restriction of `Ω`. -/
  eval₂_form (y : source) (v w : TangentSpace 𝓘(ℝ, ℋ) y) : SmoothBundleForm.eval₂ form y v w =
    Ω (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) toFun y v) (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) toFun y w)
  /-- The velocities of curves in the subset are tangent to the chart. -/
  exists_mfderiv_eq (y : source) {c : ℝ → X} {v : X} (hc : HasDerivAt c v 0) (hc0 : c 0 = toFun y)
    (hcS : ∀ t, c t ∈ S) : ∃ w : TangentSpace 𝓘(ℝ, ℋ) y,
      mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) toFun y w = v

namespace SymplecticSubspaceChart

section Slice

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ℋ : Submodule ℝ X)
  (φ : OpenPartialHomeomorph X X)

variable {φ ℋ} in
/-- If `S` is `φ⁻¹(ℋ)` in the domain of `φ`, then the restriction of `φ⁻¹` to a neighbourhood of `0`
in `ℋ` has the range `S` near `0`. -/
private theorem exists_range_symm_comp_val_comp_val_eq {S : Set X}
    (hS : ∀ a ∈ φ.source, a ∈ S ↔ φ a ∈ ℋ) (h0 : 0 ∈ φ.source) (hφ0 : φ 0 = 0) (U : Opens ℋ)
    (hU0 : 0 ∈ U) (hUt : ∀ y ∈ (U : Set ℋ), (y : X) ∈ φ.target) :
    ∃ N ∈ 𝓝 (0 : X), range (φ.symm ∘ Subtype.val ∘ (Subtype.val : U → ℋ)) = N ∩ S := by
  obtain ⟨N, hN, hrange⟩ := φ.exists_isOpen_range_symm_comp_val_comp_val_eq (S := ℋ) U.isOpen hUt
  have h0N : (0 : X) ∈ range (φ.symm ∘ Subtype.val ∘ (Subtype.val : U → ℋ)) :=
    ⟨⟨0, hU0⟩, by simpa [hφ0] using φ.left_inv h0⟩
  refine ⟨N ∩ φ.source, inter_mem (hN.mem_nhds (hrange.le h0N).1) (φ.open_source.mem_nhds h0), ?_⟩
  ext a
  refine ⟨?_, fun ⟨⟨haN, ha⟩, haS⟩ ↦ hrange ▸ ⟨haN, (hS a ha).1 haS⟩⟩
  rintro ⟨y, rfl⟩
  have hy := φ.map_target (hUt y y.property)
  have h := hrange.le ⟨y, rfl⟩
  exact ⟨⟨h.1, hy⟩, (hS _ hy).2 h.2⟩

/-- **Existence of small symplectic charts.** Let `φ` be a smooth local homeomorphism of `X`,
tangent to the identity at `0`, and let the continuous alternating form `Ω` be nondegenerate on the
finite-dimensional subspace `ℋ`. If a subset `S` of `X` is `φ⁻¹(ℋ)` in the domain of `φ`, then `S`
has a symplectic chart at `0` by `ℋ` with range in any given neighbourhood of `0`. -/
theorem exists_range_subset_of_openPartialHomeomorph [FiniteDimensional ℝ ℋ] {S : Set X}
    (hS : ∀ a ∈ φ.source, a ∈ S ↔ φ a ∈ ℋ) {Ω : X →L[ℝ] X →L[ℝ] ℝ}
    (hΩ : ∀ a, Ω a a = 0) (hnd : ∀ v : ℋ, (∀ w : ℋ, Ω v w = 0) → v = 0) (h0 : 0 ∈ φ.source)
    (hφ0 : φ 0 = 0) (hφ' : HasFDerivAt φ (.id ℝ X) 0) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφs : ContDiffOn ℝ ∞ φ.symm φ.target) {V : Set X} (hV : V ∈ 𝓝 0) :
    ∃ D : SymplecticSubspaceChart Ω ℋ S, range D.toFun ⊆ V := by
  have hψ0 : φ.symm 0 = 0 := by simpa [hφ0] using φ.left_inv h0
  -- The part of `ℋ` in the target of `φ` whose preimage is in `V`.
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' interior V) :=
    φ.symm.isOpen_inter_preimage isOpen_interior
  have hW : IsOpen (ℋ.subtypeL ⁻¹' (φ.target ∩ φ.symm ⁻¹' interior V)) :=
    hO.preimage ℋ.subtypeL.continuous
  have hψ : ContDiffOn ℝ ∞ (φ.symm ∘ ℋ.subtypeL)
      (ℋ.subtypeL ⁻¹' (φ.target ∩ φ.symm ⁻¹' interior V)) :=
    hφs.comp ℋ.subtypeL.contDiff.contDiffOn fun _ h ↦ h.1
  have h0' : ((0 : ℋ) : X) ∈ φ.target := by simpa [hφ0] using φ.map_source h0
  have h0V : ((0 : ℋ) : X) ∈ φ.symm ⁻¹' interior V := by
    simpa [hψ0] using mem_interior_iff_mem_nhds.2 hV
  have hψ' : HasFDerivAt (φ.symm ∘ ℋ.subtypeL) ℋ.subtypeL 0 :=
    (φ.hasFDerivAt_symm h0' (f' := .refl ℝ X) (by simpa [hψ0] using hφ')).comp _
      ℋ.subtypeL.hasFDerivAt
  obtain ⟨U, hU0, hUW, hj, hsymp⟩ := SmoothTwoForm.exists_opens_isSymplectic_mpullback_const hΩ hW
    hψ (y₀ := 0) ⟨h0', h0V⟩ fun v hv ↦ hnd v fun w ↦ by
      have h := hv w
      rwa [hψ'.fderiv] at h
  have hmf (y : U) (v : TangentSpace 𝓘(ℝ, ℋ) y) : mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X)
      ((φ.symm ∘ ℋ.subtypeL) ∘ (Subtype.val : U → ℋ)) y v =
        fderiv ℝ (φ.symm ∘ ℋ.subtypeL) y v :=
    Manifold.mfderiv_comp_subtype_val_apply_eq_fderiv _ y v
  have hUt (y : ℋ) (hy : y ∈ (U : Set ℋ)) : (y : X) ∈ φ.target := (hUW hy).1
  refine ⟨{
    source := U
    zero_mem_source := hU0
    toFun := (φ.symm ∘ ℋ.subtypeL) ∘ Subtype.val
    form := SmoothForm.mpullback _ hj (SmoothTwoForm.const Ω)
    contMDiff_toFun := hj
    isEmbedding_toFun := φ.isEmbedding_symm_comp_val_comp_val (S := ℋ) hUt
    exists_range_eq := exists_range_symm_comp_val_comp_val_eq hS h0 hφ0 U hU0 hUt
    map_zero' := by simp [hψ0]
    mfderiv_zero_apply := fun v ↦ (hmf _ v).trans (by
      rw [hψ'.fderiv, Submodule.subtypeL_apply])
    isSymplectic_form := hsymp
    eval₂_form := fun y v w ↦ by rw [SmoothTwoForm.eval₂_mpullback_const hΩ, hmf, hmf]
    exists_mfderiv_eq := fun y c v hc hc0 hcS ↦ ?_ }, ?_⟩
  · have hy : ((y : ℋ) : X) ∈ φ.target := hUt y y.property
    obtain ⟨w, hw⟩ := φ.exists_fderiv_symm_comp_subtypeL_apply_eq ℋ
      ℋ.isClosed_of_finiteDimensional hy
      ((hφ.contDiffAt (φ.open_source.mem_nhds (φ.map_target hy))).differentiableAt (by simp))
      ((hφs.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)) hc hc0 <| by
        have hsrc : c 0 ∈ φ.source := hc0 ▸ φ.map_target hy
        filter_upwards [hc.continuousAt.eventually_mem (φ.open_source.mem_nhds hsrc)] with t ht
        exact (hS _ ht).1 (hcS t)
    exact ⟨w, (hmf y w).trans hw⟩
  · rintro _ ⟨y, rfl⟩
    exact interior_subset (hUW y.property).2

/-- **Existence of symplectic charts.** Let `φ` be a smooth local homeomorphism of `X`, tangent to
the identity at `0`, and let the continuous alternating form `Ω` be nondegenerate on the
finite-dimensional subspace `ℋ`. If a subset `S` of `X` is `φ⁻¹(ℋ)` in the domain of `φ`, then `S`
has a symplectic chart at `0` by `ℋ`. -/
theorem nonempty_of_openPartialHomeomorph [FiniteDimensional ℝ ℋ] {S : Set X}
    (hS : ∀ a ∈ φ.source, a ∈ S ↔ φ a ∈ ℋ) {Ω : X →L[ℝ] X →L[ℝ] ℝ}
    (hΩ : ∀ a, Ω a a = 0) (hnd : ∀ v : ℋ, (∀ w : ℋ, Ω v w = 0) → v = 0) (h0 : 0 ∈ φ.source)
    (hφ0 : φ 0 = 0) (hφ' : HasFDerivAt φ (.id ℝ X) 0) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφs : ContDiffOn ℝ ∞ φ.symm φ.target) :
    Nonempty (SymplecticSubspaceChart Ω ℋ S) :=
  have ⟨D, _⟩ := exists_range_subset_of_openPartialHomeomorph ℋ φ hS hΩ hnd h0 hφ0 hφ' hφ hφs
    univ_mem
  ⟨D⟩

end Slice

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : X →L[ℝ] X →L[ℝ] ℝ}
  {ℋ : Submodule ℝ X} {S : Set X} (D : SymplecticSubspaceChart Ω ℋ S)

instance : CoeFun (SymplecticSubspaceChart Ω ℋ S) fun D ↦ D.source → X := ⟨toFun⟩

/-- A symplectic chart is determined by its domain and its embedding: the form is the restriction
of `Ω`. -/
@[ext]
theorem ext {D D' : SymplecticSubspaceChart Ω ℋ S} (hsource : D.source = D'.source)
    (h : ∀ (y : ℋ) (hy : y ∈ D.source) (hy' : y ∈ D'.source), D ⟨y, hy⟩ = D' ⟨y, hy'⟩) :
    D = D' := by
  -- Record the facts used by name, so that the proof does not depend on the order of the fields.
  have hσ := D.eval₂_form
  have hσ' := D'.eval₂_form
  cases D
  cases D'
  dsimp only at hsource h hσ hσ'
  subst hsource
  simp only [mk.injEq, heq_eq_eq, true_and]
  refine (fun hj ↦ ⟨hj, ?_⟩) (funext fun y : ↥(_ : Opens ℋ) ↦ h y y.property y.property)
  simp only [Subtype.coe_eta] at hj
  eta_reduce at hj
  subst hj
  exact SmoothBundleForm.ext_eval₂ fun y v w ↦ (hσ y v w).trans (hσ' y v w).symm

/-- The points of the chart are in the subset. -/
theorem apply_mem (y : D.source) : D y ∈ S := by
  obtain ⟨N, -, hN⟩ := D.exists_range_eq
  exact (hN.le ⟨y, rfl⟩).2

/-- The chart covers a neighbourhood of `0` in the subset. -/
theorem range_mem_nhdsWithin : range D ∈ 𝓝[S] 0 := by
  obtain ⟨N, hN, hrange⟩ := D.exists_range_eq
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨N, hN, hrange.ge⟩

/-- The chart sends `0` to `0`. -/
@[simp]
theorem map_zero : D ⟨0, D.zero_mem_source⟩ = 0 :=
  D.map_zero'

/-- At `0`, the form of the chart is the form `Ω` on the subspace. -/
theorem eval₂_form_zero (v w : ℋ) :
    SmoothBundleForm.eval₂ D.form ⟨0, D.zero_mem_source⟩ v w = Ω v w := by
  refine (D.eval₂_form _ v w).trans ?_
  exact congrArg₂ (fun a b ↦ Ω a b) (D.mfderiv_zero_apply v) (D.mfderiv_zero_apply w)

/-- The chart is an immersion: a tangent vector killed by its derivative is in the kernel of the
symplectic form. In particular a vector field on the chart is determined by its velocity in `X`. -/
theorem mfderiv_injective (y : D.source) : Injective (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  refine SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 D.isSymplectic_form.isNondegenerate y v
    fun w ↦ (D.eval₂_form y v w).trans ?_
  rw [hv]
  exact Ω.map_zero₂ _

/-- A smooth function on the normed space is smooth in the chart. -/
theorem contMDiff_comp {m : X → ℝ} (hm : ContDiff ℝ ∞ m) :
    ContMDiff 𝓘(ℝ, ℋ) 𝓘(ℝ) ∞ fun y ↦ m (D y) :=
  hm.contMDiff.comp D.contMDiff_toFun

/-- **Hamiltonian vector fields in a symplectic chart.** Let `m` be a function on `X` with the
derivative `Ω (T a)` at every point `a` of the chart, where `T a` is the velocity at `a` of a curve
in `S`. Then `T` restricts to a Hamiltonian vector field of `m` on the chart. -/
theorem exists_isHamiltonianVectorField {m : X → ℝ} {T : X → X}
    (hm : ∀ y : D.source, HasFDerivAt m (Ω (T (D y))) (D y))
    (hT : ∀ y : D.source, ∃ c : ℝ → X, HasDerivAt c (T (D y)) 0 ∧ c 0 = D y ∧ ∀ t, c t ∈ S) :
    ∃ Y : ∀ y : D.source, TangentSpace 𝓘(ℝ, ℋ) y,
      D.form.IsHamiltonianVectorField (fun y ↦ m (D y)) Y ∧
        ∀ y, mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D y (Y y) = T (D y) := by
  have h (y : D.source) : ∃ w : TangentSpace 𝓘(ℝ, ℋ) y,
      mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D y w = T (D y) := by
    obtain ⟨c, hc, hc0, hcS⟩ := hT y
    exact D.exists_mfderiv_eq y hc hc0 hcS
  choose Y hY using h
  refine ⟨Y, SmoothTwoForm.isHamiltonianVectorField_iff.2 fun y v ↦ ?_, hY⟩
  have hD := (D.contMDiff_toFun y).mdifferentiableAt (by simp)
  rw [D.eval₂_form, hY]
  refine Eq.symm <|
    (mvfderiv_comp_apply_of_differentiableAt (hm y).differentiableAt hD v).trans ?_
  rw [(hm y).fderiv, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]

/-- The **velocity in `X` of the Hamiltonian vector field** of a function `f` on the chart: the
image of the Hamiltonian vector field of `f` under the derivative of the embedding. -/
def hamiltonianVelocity (f : D.source → ℝ) (y : D.source) : X :=
  mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D y (D.form.hamiltonianVectorField f y)

/-- The velocity of the Hamiltonian vector field unfolds as its image under the derivative. -/
theorem hamiltonianVelocity_def (f : D.source → ℝ) (y : D.source) :
    D.hamiltonianVelocity f y =
      mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D y (D.form.hamiltonianVectorField f y) :=
  (rfl)

/-- **Hamilton's equation in `X`.** The contraction of `Ω` with the velocity of the Hamiltonian
vector field of `f` is the differential of `f`, on the tangent vectors of the chart. -/
theorem apply_hamiltonianVelocity [FiniteDimensional ℝ ℋ] (f : D.source → ℝ) (y : D.source)
    (v : TangentSpace 𝓘(ℝ, ℋ) y) :
    Ω (D.hamiltonianVelocity f y) (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D y v) =
      mvfderiv 𝓘(ℝ, ℋ) f y v := by
  rw [hamiltonianVelocity_def, ← D.eval₂_form]
  exact D.isSymplectic_form.isNondegenerate.eval₂_hamiltonianVectorField f y v

/-- If the function `m` on `X` has the derivative `Ω (T a)` at every point `a` of the chart, and
`T a` is the velocity at `a` of a curve in `S`, then the Hamiltonian vector field of `m` on the
chart has the velocity `T a` at `a`. -/
theorem hamiltonianVelocity_comp [FiniteDimensional ℝ ℋ] {m : X → ℝ} {T : X → X}
    (hm : ∀ y : D.source, HasFDerivAt m (Ω (T (D y))) (D y))
    (hT : ∀ y : D.source, ∃ c : ℝ → X, HasDerivAt c (T (D y)) 0 ∧ c 0 = D y ∧ ∀ t, c t ∈ S)
    (y : D.source) : D.hamiltonianVelocity (fun y ↦ m (D y)) y = T (D y) := by
  obtain ⟨Y, hY, hYT⟩ := D.exists_isHamiltonianVectorField hm hT
  rw [hamiltonianVelocity_def, ← hYT y,
    D.isSymplectic_form.isNondegenerate.isHamiltonianVectorField_iff_eq.1 hY]

end SymplecticSubspaceChart

end TauCeti
