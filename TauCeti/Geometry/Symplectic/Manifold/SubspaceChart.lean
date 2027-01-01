/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.Equiv.SubmodulePreimage
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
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
`S = φ⁻¹(ℋ)` for a finite-dimensional subspace `ℋ`, such as the finite-dimensional models of the
solutions of an elliptic equation. If `φ` is tangent to the identity at `0` and `Ω` is nondegenerate
on `ℋ`, then `S` is symplectic near `0`, with a chart by an open subset of `ℋ`. If the derivative of
a function `m` on `X` is `Ω(T a, ·)` for a vector field `T` that is tangent to `S`, then `T`
restricts to the Hamiltonian vector field of `m` on `S`, although `Ω` need not be nondegenerate on
`X` in any sense.

## Main definitions

* `TauCeti.SymplecticSubspaceChart`: a symplectic chart at `0` of a subset of `X` by a subspace.
* `TauCeti.SymplecticSubspaceChart.compDiffeomorph`: the change of coordinates by a diffeomorphism
  of the subspace that is tangent to the identity at `0`.
* `TauCeti.SymplecticSubspaceChart.hamiltonianVelocity`: the Hamiltonian vector field of a function
  on the chart, with values in `X`.

## Main results

* `TauCeti.SmoothTwoForm.exists_opens_isSymplectic_mpullback_const`: the pullback of a constant form
  is symplectic near a point where it is nondegenerate.
* `TauCeti.SymplecticSubspaceChart.exists_of_openPartialHomeomorph`: existence of charts.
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

/-- **Existence of symplectic charts.** Let `φ` be a smooth local homeomorphism of `X`, tangent to
the identity at `0`, and let the continuous alternating form `Ω` be nondegenerate on the
finite-dimensional subspace `ℋ`. Then `φ⁻¹(ℋ)` has a symplectic chart at `0` by `ℋ`, given by the
inverse of `φ`. -/
theorem exists_of_openPartialHomeomorph [FiniteDimensional ℝ ℋ] {Ω : X →L[ℝ] X →L[ℝ] ℝ}
    (hΩ : ∀ a, Ω a a = 0) (hnd : ∀ v : ℋ, (∀ w : ℋ, Ω v w = 0) → v = 0) (h0 : 0 ∈ φ.source)
    (hφ0 : φ 0 = 0) (hφ' : HasFDerivAt φ (.id ℝ X) 0) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφs : ContDiffOn ℝ ∞ φ.symm φ.target) :
    ∃ D : SymplecticSubspaceChart Ω ℋ (φ ⁻¹' ℋ), ∀ y, D.toFun y ∈ φ.source ∧ φ (D.toFun y) = y := by
  have hψ0 : φ.symm 0 = 0 := by simpa [hφ0] using φ.left_inv h0
  have hW : IsOpen (ℋ.subtypeL ⁻¹' φ.target) := φ.open_target.preimage ℋ.subtypeL.continuous
  have hψ : ContDiffOn ℝ ∞ (φ.symm ∘ ℋ.subtypeL) (ℋ.subtypeL ⁻¹' φ.target) :=
    hφs.comp ℋ.subtypeL.contDiff.contDiffOn fun _ h ↦ h
  have h0' : ((0 : ℋ) : X) ∈ φ.target := by simpa [hφ0] using φ.map_source h0
  have hψ' : HasFDerivAt (φ.symm ∘ ℋ.subtypeL) ℋ.subtypeL 0 :=
    (φ.hasFDerivAt_symm h0' (f' := .refl ℝ X) (by simpa [hψ0] using hφ')).comp _
      ℋ.subtypeL.hasFDerivAt
  obtain ⟨U, hU0, hUW, hj, hsymp⟩ := SmoothTwoForm.exists_opens_isSymplectic_mpullback_const hΩ hW
    hψ (y₀ := 0) h0' fun v hv ↦ hnd v fun w ↦ by
      have h := hv w
      rwa [hψ'.fderiv] at h
  have hmf (y : U) (v : TangentSpace 𝓘(ℝ, ℋ) y) : mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X)
      ((φ.symm ∘ ℋ.subtypeL) ∘ (Subtype.val : U → ℋ)) y v =
        fderiv ℝ (φ.symm ∘ ℋ.subtypeL) y v :=
    Manifold.mfderiv_comp_subtype_val_apply_eq_fderiv _ y v
  have hUt (y : ℋ) (hy : y ∈ (U : Set ℋ)) : (y : X) ∈ φ.target := hUW hy
  obtain ⟨N, hN, hrange⟩ :=
    φ.exists_isOpen_range_symm_comp_val_comp_val_eq (S := ℋ) U.isOpen hUt
  have hN0 : N ∈ 𝓝 (0 : X) := by
    refine hN.mem_nhds ?_
    have h : (φ.symm ∘ ℋ.subtypeL) ((⟨0, hU0⟩ : U) : ℋ) ∈ N ∩ φ ⁻¹' ℋ := hrange ▸ ⟨⟨0, hU0⟩, rfl⟩
    simpa [hψ0] using h.1
  exact ⟨{
    source := U
    zero_mem_source := hU0
    toFun := (φ.symm ∘ ℋ.subtypeL) ∘ Subtype.val
    form := SmoothForm.mpullback _ hj (SmoothTwoForm.const Ω)
    contMDiff_toFun := hj
    isEmbedding_toFun := φ.isEmbedding_symm_comp_val_comp_val (S := ℋ) hUt
    exists_range_eq := ⟨N, hN0, hrange⟩
    map_zero' := by simp [hψ0]
    mfderiv_zero_apply := fun v ↦ (hmf _ v).trans (by
      rw [hψ'.fderiv, Submodule.subtypeL_apply])
    isSymplectic_form := hsymp
    eval₂_form := fun y v w ↦ by rw [SmoothTwoForm.eval₂_mpullback_const hΩ, hmf, hmf]
    exists_mfderiv_eq := fun y c v hc hc0 hcS ↦ by
      have hy : ((y : ℋ) : X) ∈ φ.target := hUW y.property
      obtain ⟨w, hw⟩ := φ.exists_fderiv_symm_comp_subtypeL_apply_eq ℋ
        ℋ.isClosed_of_finiteDimensional hy
        ((hφ.contDiffAt (φ.open_source.mem_nhds (φ.map_target hy))).differentiableAt (by simp))
        ((hφs.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)) hc hc0 hcS
      exact ⟨w, (hmf y w).trans hw⟩ },
    fun y ↦ ⟨φ.map_target (hUt y y.property), φ.right_inv (hUt y y.property)⟩⟩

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

section CompDiffeomorph

variable (θ : ℋ ≃ₘ⟮𝓘(ℝ, ℋ), 𝓘(ℝ, ℋ)⟯ ℋ) {U : Opens ℋ}

/-- The image under the chart of an open neighbourhood of `0` is the subset `S` near `0`. -/
private theorem exists_range_comp_eq {j : U → D.source} (hj : IsOpen (range j))
    (h0 : ⟨0, D.zero_mem_source⟩ ∈ range j) : ∃ N ∈ 𝓝 (0 : X), range (D ∘ j) = N ∩ S := by
  obtain ⟨N, hN, hDN⟩ := D.exists_range_eq
  obtain ⟨O, hO, hOj⟩ := D.isEmbedding_toFun.isOpen_iff.1 hj
  refine ⟨O ∩ N, inter_mem (hO.mem_nhds ?_) hN, ?_⟩
  · rwa [← hOj, mem_preimage, D.map_zero'] at h0
  · rw [range_comp, ← hOj, image_preimage_eq_inter_range, hDN, inter_assoc]

/-- The change of coordinates `θ` as a map of open subsets, from `U` to the domain of the chart. -/
private def compDiffeomorphMap (hU : ∀ y ∈ U, θ y ∈ D.source) (y : U) : D.source :=
  ⟨θ y, hU y y.property⟩

private theorem coe_compDiffeomorphMap (hU : ∀ y ∈ U, θ y ∈ D.source) (y : U) :
    (D.compDiffeomorphMap θ hU y : ℋ) = θ y :=
  rfl

private theorem contMDiff_compDiffeomorphMap (hU : ∀ y ∈ U, θ y ∈ D.source) :
    ContMDiff 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) ∞ (D.compDiffeomorphMap θ hU) :=
  ContMDiff.restrict_of_val_eq θ.contMDiff (D.coe_compDiffeomorphMap θ hU)

private theorem mfderiv_compDiffeomorphMap_apply (hU : ∀ y ∈ U, θ y ∈ D.source) (y : U) (v : ℋ) :
    mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) (D.compDiffeomorphMap θ hU) y v = fderiv ℝ θ y v :=
  (Manifold.mfderiv_apply_of_subtype_val_comp_eq
    (funext (D.coe_compDiffeomorphMap θ hU)) v).trans (DFunLike.congr_fun mfderiv_eq_fderiv v)

private theorem isOpenEmbedding_compDiffeomorphMap (hU : ∀ y ∈ U, θ y ∈ D.source) :
    Topology.IsOpenEmbedding (D.compDiffeomorphMap θ hU) := by
  refine .of_comp _ D.source.isOpenEmbedding' ?_
  rw [show Subtype.val ∘ D.compDiffeomorphMap θ hU = θ ∘ Subtype.val from
    funext (D.coe_compDiffeomorphMap θ hU)]
  exact θ.toHomeomorph.isOpenEmbedding.comp U.isOpenEmbedding'

/-- **Change of coordinates in a symplectic chart.** The composition of a chart `D` with a
diffeomorphism `θ` of the subspace that fixes `0` and is tangent to the identity there, on an open
neighbourhood `U` of `0` that `θ` maps into the domain of `D`. -/
def compDiffeomorph (h0 : 0 ∈ U) (hθ0 : θ 0 = 0) (hθ' : HasFDerivAt θ (.id ℝ ℋ) 0)
    (hU : ∀ y ∈ U, θ y ∈ D.source) : SymplecticSubspaceChart Ω ℋ S :=
  let j := D.compDiffeomorphMap θ hU
  have hj := D.contMDiff_compDiffeomorphMap θ hU
  have hjo := D.isOpenEmbedding_compDiffeomorphMap θ hU
  have hb (y : U) : Bijective (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) j y) :=
    (((θ.isLocalDiffeomorph y).restrict_of_val_eq
      (D.coe_compDiffeomorphMap θ hU)).isInvertible_mfderiv (by simp)).bijective
  have hj0 : j ⟨0, h0⟩ = ⟨0, D.zero_mem_source⟩ := Subtype.ext hθ0
  have hd (y : U) (v : TangentSpace 𝓘(ℝ, ℋ) y) : mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) (D ∘ j) y v =
      mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D (j y) (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) j y v) :=
    mfderiv_comp_apply y ((D.contMDiff_toFun _).mdifferentiableAt (by simp))
      ((hj y).mdifferentiableAt (by simp)) v
  { source := U
    zero_mem_source := h0
    toFun := D ∘ j
    form := SmoothForm.mpullback j hj D.form
    contMDiff_toFun := D.contMDiff_toFun.comp hj
    isEmbedding_toFun := D.isEmbedding_toFun.comp hjo.isEmbedding
    exists_range_eq := D.exists_range_comp_eq hjo.isOpen_range ⟨_, hj0⟩
    map_zero' := (congrArg D hj0).trans D.map_zero'
    mfderiv_zero_apply := fun v ↦ by
      have h : mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) j ⟨0, h0⟩ v = v :=
        (D.mfderiv_compDiffeomorphMap_apply θ hU _ v).trans (DFunLike.congr_fun hθ'.fderiv v)
      refine (hd _ v).trans ((congrArg _ h).trans ?_)
      rw [hj0]
      exact D.mfderiv_zero_apply v
    isSymplectic_form := ⟨D.isSymplectic_form.isClosed.mpullback _ hj,
      D.isSymplectic_form.isNondegenerate.isNondegenerate_mpullback_of_bijective hj hb⟩
    eval₂_form := fun y v w ↦ by rw [SmoothForm.eval₂_mpullback, D.eval₂_form, hd, hd]
    exists_mfderiv_eq := fun y c v hc hc0 hcS ↦ by
      obtain ⟨w, hw⟩ := D.exists_mfderiv_eq (j y) hc hc0 hcS
      obtain ⟨u, rfl⟩ := (hb y).2 w
      exact ⟨u, (hd y u).trans hw⟩ }

variable (h0 : 0 ∈ U) (hθ0 : θ 0 = 0) (hθ' : HasFDerivAt θ (.id ℝ ℋ) 0)
  (hU : ∀ y ∈ U, θ y ∈ D.source)

@[simp]
theorem source_compDiffeomorph : (D.compDiffeomorph θ h0 hθ0 hθ' hU).source = U :=
  (rfl)

@[simp]
theorem compDiffeomorph_apply {y : ℋ} (hy : y ∈ (D.compDiffeomorph θ h0 hθ0 hθ' hU).source) :
    D.compDiffeomorph θ h0 hθ0 hθ' hU ⟨y, hy⟩ =
      D ⟨θ y, hU y (D.source_compDiffeomorph θ h0 hθ0 hθ' hU ▸ hy)⟩ :=
  (rfl)

/-- The form of `compDiffeomorph` is by definition the pullback along `compDiffeomorphMap`, and its
domain is by definition `U`. This lemma isolates the unfolding of the definitions. -/
private theorem eval₂_form_compDiffeomorph_eq_mfderiv {y : ℋ} (hy : y ∈ U) (v w : ℋ) :
    SmoothBundleForm.eval₂ (D.compDiffeomorph θ h0 hθ0 hθ' hU).form ⟨y, hy⟩ v w =
      SmoothBundleForm.eval₂ D.form ⟨θ y, hU y hy⟩
        (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) (D.compDiffeomorphMap θ hU) ⟨y, hy⟩ v)
        (mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) (D.compDiffeomorphMap θ hU) ⟨y, hy⟩ w) :=
  SmoothForm.eval₂_mpullback _ (D.contMDiff_compDiffeomorphMap θ hU) D.form ⟨y, hy⟩ v w

/-- The form of a chart in new coordinates is the pullback of the form. -/
theorem eval₂_form_compDiffeomorph {y : ℋ} (hy : y ∈ (D.compDiffeomorph θ h0 hθ0 hθ' hU).source)
    (v w : ℋ) :
    SmoothBundleForm.eval₂ (D.compDiffeomorph θ h0 hθ0 hθ' hU).form ⟨y, hy⟩ v w =
      SmoothBundleForm.eval₂ D.form
        ⟨θ y, hU y (D.source_compDiffeomorph θ h0 hθ0 hθ' hU ▸ hy)⟩
        (fderiv ℝ θ y v) (fderiv ℝ θ y w) := by
  have hy' : y ∈ U := D.source_compDiffeomorph θ h0 hθ0 hθ' hU ▸ hy
  exact (D.eval₂_form_compDiffeomorph_eq_mfderiv θ h0 hθ0 hθ' hU hy' v w).trans <|
    congrArg₂ (SmoothBundleForm.eval₂ D.form _) (D.mfderiv_compDiffeomorphMap_apply θ hU _ v)
      (D.mfderiv_compDiffeomorphMap_apply θ hU _ w)

end CompDiffeomorph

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
