/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Basic

/-!
# Sobolev sections of the bundles of covariant tensors

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre over a manifold
modelled on a finite-dimensional real inner product space, with a finite bundle atlas `A`. The
bundle `Mult^j(TM, V)` of `V`-valued covariant tensors of rank `j` has the atlas
`TauCeti.FiniteBundleAtlas.tangentMultilinear` on the charts of `A`, and hence the Sobolev spaces
`W^{k,p}(Mult^j(TM, V))`. This file identifies them for consecutive ranks:

* tensors of rank `0` are sections of `V`, which gives an isomorphism of Banach spaces
  `W^{k,p}(V) ≃ W^{k,p}(Mult^0(TM, V))` (`TauCeti.SobolevSection.tangentMultilinearZeroEquivL`);
* tensors of rank `j + 1` are one-forms with values in the tensors of rank `j`, by
  `φ(u₀, u₁, …, u_j) = θ(u₀)(u₁, …, u_j)`, which gives an isomorphism of Banach spaces
  `W^{k,p}(T*M ⊗ Mult^j(TM, V)) ≃ W^{k,p}(Mult^(j+1)(TM, V))`
  (`TauCeti.SobolevSection.tangentMultilinearSuccEquivL`).

Both are characterized by the sections which represent an element and its image. In the charts they
are constant isometries of the model fibres
(`TauCeti.FiniteBundleAtlas.coord_tangentMultilinear_zero`,
`TauCeti.FiniteBundleAtlas.coord_tangentMultilinear_succ`), so they act on Sobolev sections of
every order and exponent (`TauCeti.SectionChartData.IsCoeffMap.mapEquivL`). They are not isometries
in general, because the norm of `W^{k,p}` is computed from the components in a chosen basis of the
model fibre.

## Main definitions

* `TauCeti.SobolevSection.tangentMultilinearZeroEquivL`: Sobolev sections of `V` as Sobolev tensor
  fields of rank `0`.
* `TauCeti.SobolevSection.tangentMultilinearSuccEquivL`: Sobolev one-forms with values in the
  tensors of rank `j` as Sobolev tensor fields of rank `j + 1`.

## Main results

* `TauCeti.SobolevSection.represents_tangentMultilinearZeroEquivL_iff`,
  `TauCeti.SobolevSection.represents_tangentMultilinearSuccEquivL_iff`: the sections representing
  the images.
* `TauCeti.SobolevSection.lowerOrderL_tangentMultilinearZeroEquivL`,
  `TauCeti.SobolevSection.lowerOrderL_tangentMultilinearSuccEquivL`: the isomorphisms commute with
  forgetting the highest weak derivative.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Appendix B (tensors and tensor fields).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal

universe u

namespace TauCeti

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-! ### Currying tensor fields

The fibres carry no norms, so Mathlib's `ContinuousLinearMap.uncurryLeft` and
`ContinuousMultilinearMap.curryLeft` do not apply. Continuity holds because the tangent spaces are
finite-dimensional. -/

variable [FiniteDimensional ℝ E] in
/-- The tensor field of rank `j + 1` of a one-form with values in the tensors of rank `j`. -/
private def uncurryTangent {j : ℕ}
    (θ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace 𝓘(ℝ, E) x) (V x) :=
  ⟨LinearMap.uncurryLeft <| ContinuousMultilinearMap.toMultilinearMapLinear ∘ₗ (θ x).toLinearMap,
    MultilinearMap.continuous_of_finiteDimensional _⟩

variable [FiniteDimensional ℝ E] in
private theorem uncurryTangent_apply {j : ℕ}
    (θ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)) (x : M)
    (u : Fin (j + 1) → TangentSpace 𝓘(ℝ, E) x) :
    uncurryTangent θ x u = θ x (u 0) (Fin.tail u) :=
  LinearMap.uncurryLeft_apply _ u

variable [FiniteDimensional ℝ E] in
/-- The one-form with values in the tensors of rank `j` of a tensor field of rank `j + 1`. -/
private def curryTangent {j : ℕ}
    (φ : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨(φ x).toMultilinearMap.curryLeft u,
        MultilinearMap.continuous_of_finiteDimensional _⟩
      map_add' := fun u v ↦ by
        ext w
        exact (φ x).toMultilinearMap.cons_add w u v
      map_smul' := fun c u ↦ by
        ext w
        exact (φ x).toMultilinearMap.cons_smul w c u }

variable [FiniteDimensional ℝ E] in
private theorem curryTangent_apply {j : ℕ}
    (φ : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (v : Fin j → TangentSpace 𝓘(ℝ, E) x) :
    curryTangent φ x u v = φ x (Fin.cons u v) :=
  (rfl)

variable [FiniteDimensional ℝ E] in
private theorem uncurryTangent_curryTangent {j : ℕ}
    (φ : ∀ x : M,
      ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace 𝓘(ℝ, E) x) (V x)) :
    uncurryTangent (curryTangent φ) = φ := by
  funext x
  ext u
  rw [uncurryTangent_apply, curryTangent_apply, Fin.cons_self_tail]

variable [FiniteDimensional ℝ E] in
private theorem curryTangent_uncurryTangent {j : ℕ}
    (θ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)) :
    curryTangent (uncurryTangent θ) = θ := by
  funext x
  ext u v
  rw [curryTangent_apply, uncurryTangent_apply, Fin.cons_zero, Fin.tail_cons]

variable [IsManifold 𝓘(ℝ, E) 1 M] (A : FiniteBundleAtlas E M F V)

private theorem isCoeffMap_zero :
    A.sectionChartData.IsCoeffMap (A.tangentMultilinear 0).sectionChartData
      fun s x ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 ↦ TangentSpace 𝓘(ℝ, E) x) (s x) :=
  SectionChartData.isCoeffMap_of_coord_eq_clm_apply (fun i : Fin A.n ↦ i)
    (fun _ ↦ ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] _))
    (fun i : Fin A.n ↦ (A.image_tangentMultilinear 0 i).le)
    (A.tangentMultilinear 0).isCompact_closure_image
    fun (i : Fin A.n) s y hy ↦ by
      have hy' : y ∈ A.image i := (A.image_tangentMultilinear 0 i).le hy
      rw [(A.tangentMultilinear 0).sectionChartData_coord_of_mem _ hy,
        A.sectionChartData_coord_of_mem _ hy', A.coord_tangentMultilinear_zero i s hy']
      rfl

private theorem isCoeffMap_zero_symm :
    (A.tangentMultilinear 0).sectionChartData.IsCoeffMap A.sectionChartData
      fun φ x ↦ φ x 0 :=
  SectionChartData.isCoeffMap_of_coord_eq_clm_apply (fun i : Fin A.n ↦ i)
    (fun _ ↦ (continuousMultilinearCurryFin0 ℝ E F : _ →L[ℝ] F))
    (fun i : Fin A.n ↦ (A.image_tangentMultilinear 0 i).ge) A.isCompact_closure_image
    fun (i : Fin A.n) φ y hy ↦ by
      have hφ : φ = fun x ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 ↦ TangentSpace 𝓘(ℝ, E) x) (φ x 0) := by
        funext x
        ext u
        simp [Subsingleton.elim u 0]
      have h := A.coord_tangentMultilinear_zero i (fun x ↦ φ x 0) hy
      rw [← hφ] at h
      rw [(A.tangentMultilinear 0).sectionChartData_coord_of_mem _
        ((A.image_tangentMultilinear 0 i).ge hy), A.sectionChartData_coord_of_mem _ hy, h]
      exact ((continuousMultilinearCurryFin0 ℝ E F).apply_symm_apply _).symm

/-- The chart images of the one-forms with values in the tensors of rank `j` are those of the
tensors of rank `j + 1`. -/
private theorem image_tangentHom_tangentMultilinear (j : ℕ) (i : Fin A.n) :
    (A.tangentMultilinear j).tangentHom.image i = (A.tangentMultilinear (j + 1)).image i :=
  ((A.tangentMultilinear j).image_tangentHom i).trans
    ((A.image_tangentMultilinear j i).trans (A.image_tangentMultilinear (j + 1) i).symm)

variable [FiniteDimensional ℝ E] in
private theorem isCoeffMap_uncurryTangent (j : ℕ) :
    (A.tangentMultilinear j).tangentHom.sectionChartData.IsCoeffMap
      (A.tangentMultilinear (j + 1)).sectionChartData uncurryTangent :=
  SectionChartData.isCoeffMap_of_coord_eq_clm_apply (fun i : Fin A.n ↦ i)
    (fun _ ↦ ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm :
      (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) →L[ℝ] _))
    (fun i : Fin A.n ↦ (image_tangentHom_tangentMultilinear A j i).ge)
    (A.tangentMultilinear (j + 1)).isCompact_closure_image
    fun (i : Fin A.n) θ y hy ↦ by
      rw [(A.tangentMultilinear (j + 1)).sectionChartData_coord_of_mem _ hy,
        (A.tangentMultilinear j).tangentHom.sectionChartData_coord_of_mem _
          ((image_tangentHom_tangentMultilinear A j i).ge hy)]
      exact A.coord_tangentMultilinear_succ i (uncurryTangent_apply θ)
        ((A.image_tangentMultilinear (j + 1) i).le hy)

variable [FiniteDimensional ℝ E] in
private theorem isCoeffMap_curryTangent (j : ℕ) :
    (A.tangentMultilinear (j + 1)).sectionChartData.IsCoeffMap
      (A.tangentMultilinear j).tangentHom.sectionChartData curryTangent :=
  SectionChartData.isCoeffMap_of_coord_eq_clm_apply (fun i : Fin A.n ↦ i)
    (fun _ ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F :
      _ →L[ℝ] (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)))
    (fun i : Fin A.n ↦ (image_tangentHom_tangentMultilinear A j i).le)
    (A.tangentMultilinear j).tangentHom.isCompact_closure_image
    fun (i : Fin A.n) φ y hy ↦ by
      have hy' := (image_tangentHom_tangentMultilinear A j i).le hy
      have h := A.coord_tangentMultilinear_succ i (uncurryTangent_apply (curryTangent φ))
        ((A.image_tangentMultilinear (j + 1) i).le hy')
      rw [uncurryTangent_curryTangent] at h
      rw [(A.tangentMultilinear (j + 1)).sectionChartData_coord_of_mem _ hy',
        (A.tangentMultilinear j).tangentHom.sectionChartData_coord_of_mem _ hy, h]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E)
        F).apply_symm_apply _).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (j k : ℕ)

/-! ### Tensor fields of rank zero -/

/-- **Sobolev tensor fields of rank zero.** The isomorphism `W^{k,p}(V) ≃ W^{k,p}(Mult^0(TM, V))`
which regards a section of `V` as a tensor field of rank `0`: `s` represents `w` exactly when
the tensor field with value `s x` at `x` represents the image of `w`
(`TauCeti.SobolevSection.represents_tangentMultilinearZeroEquivL_iff`). -/
def tangentMultilinearZeroEquivL :
    SobolevSection A μ p k ≃L[ℝ] SobolevSection (A.tangentMultilinear 0) μ p k :=
  (isCoeffMap_zero A).mapEquivL μ p k (isCoeffMap_zero_symm A) (fun s ↦ by simp)
    fun φ ↦ by
      funext x
      ext u
      simp [Subsingleton.elim u 0]

variable {A μ p j k}

/-- A tensor field `φ` of rank `0` represents the image of `w ∈ W^{k,p}(V)` exactly when the
section of its values represents `w`. -/
theorem represents_tangentMultilinearZeroEquivL_iff {w : SobolevSection A μ p k} {s : ∀ x, V x}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hφ : ∀ x u, φ x u = s x) :
    (tangentMultilinearZeroEquivL A μ p k w).Represents φ ↔ w.Represents s := by
  obtain rfl : s = fun x ↦ φ x 0 := funext fun x ↦ (hφ x 0).symm
  have hφ' : (fun x ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 ↦ TangentSpace 𝓘(ℝ, E) x) (φ x 0)) = φ := by
    funext x
    ext u
    simp [Subsingleton.elim u 0]
  conv_lhs => rw [← hφ']
  exact represents_mapEquivL_iff (isCoeffMap_zero A) (isCoeffMap_zero_symm A) _ _

/-- Regarding sections as tensor fields of rank `0` commutes with forgetting the highest weak
derivative. -/
@[simp]
theorem lowerOrderL_tangentMultilinearZeroEquivL (w : SobolevSection A μ p (k + 1)) :
    (A.tangentMultilinear 0).sectionChartData.lowerOrderL μ p k
        (tangentMultilinearZeroEquivL A μ p (k + 1) w) =
      tangentMultilinearZeroEquivL A μ p k (A.sectionChartData.lowerOrderL μ p k w) := by
  have hφ (x : M) (u : Fin 0 → TangentSpace 𝓘(ℝ, E) x) :
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ TangentSpace 𝓘(ℝ, E) x)
        (w.representative x) u = w.representative x := by simp
  exact eq_of_ae_eq_coord
    (((represents_tangentMultilinearZeroEquivL_iff hφ).2 w.represents_representative).lowerOrderL)
    ((represents_tangentMultilinearZeroEquivL_iff hφ).2 w.represents_representative.lowerOrderL)

/-! ### Separating the first variable -/

variable (A μ p j k) in
/-- **Separating the first variable of Sobolev tensor fields.** The isomorphism
`W^{k,p}(T*M ⊗ Mult^j(TM, V)) ≃ W^{k,p}(Mult^(j+1)(TM, V))` which regards a one-form `θ` with
values in the tensors of rank `j` as the tensor field `φ(u₀, u₁, …, u_j) = θ(u₀)(u₁, …, u_j)` of
rank `j + 1`: `θ` represents `w` exactly when `φ` represents the image of `w`
(`TauCeti.SobolevSection.represents_tangentMultilinearSuccEquivL_iff`). -/
def tangentMultilinearSuccEquivL :
    SobolevSection (A.tangentMultilinear j).tangentHom μ p k ≃L[ℝ]
      SobolevSection (A.tangentMultilinear (j + 1)) μ p k :=
  (isCoeffMap_uncurryTangent A j).mapEquivL μ p k (isCoeffMap_curryTangent A j)
    curryTangent_uncurryTangent uncurryTangent_curryTangent

/-- A tensor field `φ` of rank `j + 1` represents the image of a Sobolev one-form `w` with values
in the tensors of rank `j` exactly when the one-form `u₀ ↦ φ(u₀, …)` represents `w`. -/
theorem represents_tangentMultilinearSuccEquivL_iff
    {w : SobolevSection (A.tangentMultilinear j).tangentHom μ p k}
    {θ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hφ : ∀ x u, φ x u = θ x (u 0) (Fin.tail u)) :
    (tangentMultilinearSuccEquivL A μ p j k w).Represents φ ↔ w.Represents θ := by
  obtain rfl : uncurryTangent θ = φ := by
    funext x
    ext u
    rw [uncurryTangent_apply, hφ]
  exact represents_mapEquivL_iff (isCoeffMap_uncurryTangent A j) (isCoeffMap_curryTangent A j) _ _

/-- Separating the first variable commutes with forgetting the highest weak derivative. -/
@[simp]
theorem lowerOrderL_tangentMultilinearSuccEquivL
    (w : SobolevSection (A.tangentMultilinear j).tangentHom μ p (k + 1)) :
    (A.tangentMultilinear (j + 1)).sectionChartData.lowerOrderL μ p k
        (tangentMultilinearSuccEquivL A μ p j (k + 1) w) =
      tangentMultilinearSuccEquivL A μ p j k
        ((A.tangentMultilinear j).tangentHom.sectionChartData.lowerOrderL μ p k w) :=
  have hφ := uncurryTangent_apply w.representative
  eq_of_ae_eq_coord
    (((represents_tangentMultilinearSuccEquivL_iff hφ).2 w.represents_representative).lowerOrderL)
    ((represents_tangentMultilinearSuccEquivL_iff hφ).2 w.represents_representative.lowerOrderL)

end SobolevSection

end TauCeti
