/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Path.LpBundle
public import TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothZero
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The trajectory section of the bundle of `Lᵖ` vector fields along Sobolev paths

Let `x` and `y` be points of a manifold `N` modelled on a finite-dimensional normed space `E`, and
let `X s` be a vector field on `N` depending on the time `s`, equal near `-∞` to a fixed field `X⁻`
vanishing at `x` and near `+∞` to a fixed field `X⁺` vanishing at `y`. For instance `X` can be minus
the gradient of a function with critical points `x` and `y`. The **trajectory section** of `X`,

`σ(β) = β' - X(β)`,

is a section of the Banach bundle of `Lᵖ` vector fields along the Sobolev paths from `x` to `y`
(`TauCeti.SobolevPathSpace.lpBundleCore`), over the Banach manifold `P^{1,p}(x, y)` of these paths
(`TauCeti.SobolevPathSpace`). The file
`TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection.Basic` studies its coordinate expression
in one tube. Here these expressions are assembled into one section of the bundle,
`TauCeti.SobolevPathSpace.trajectorySection`. For `X` of class `C¹`:

* almost everywhere, a Sobolev path `β` is differentiable with velocity `σ(β) s + X s (β s)`, which
  describes `σ(β)` without coordinates. So the zeros of `σ` are the trajectories of `X` in
  `P^{1,p}(x, y)`;
* if `X` is `C^n`, `n ≥ 1`, then `σ` is a `C^n` section;
* at every path `β` the intrinsic linearization of `σ` (`TauCeti.sectionLinearization`), a map from
  the tangent space of `P^{1,p}(x, y)` to the `Lᵖ` vector fields along `β`, is in the preferred tube
  of `β` the trajectory operator `η ↦ η' - ∂ᵥY(·, ξ) η`, where `Y` is the field in the tube and `ξ`
  gives `β`. At a zero of `σ` this holds in every tube;
* if `p = 2`, `E` is an inner product space, `N` has no boundary, and the linearizations `DX⁻(x)`
  and `DX⁺(y)` are hyperbolic, the linearization of `σ` at every path is a Fredholm operator of
  index `dim Eᵘ(DX⁻(x)) - dim Eᵘ(DX⁺(y))`, with `Eᵘ` the unstable subspace;
* if moreover `X` is `C^n`, `n ≥ 1`, this index is a natural number `d`, and the linearization is
  surjective at every zero, the trajectories in `P^{1,2}(x, y)` form a `C^n` manifold of dimension
  `d`, immersed in the path space, whose tangent spaces are the kernels of the linearizations.

## Main definitions

* `TauCeti.SobolevPathSpace.trajectorySection`: the trajectory section.

## Main results

* `TauCeti.SobolevPathSpace.localTriv_trajectorySection`: its expression in every tube.
* `TauCeti.SobolevPathSpace.ae_hasMFDerivAt_lpField_trajectorySection_add`: its value at a path is
  the velocity of the path minus the field.
* `TauCeti.SobolevPathSpace.trajectorySection_eq_zero_iff`,
  `TauCeti.SobolevPathSpace.trajectorySection_const_eq_zero_iff`: its zeros are the trajectories.
* `TauCeti.SobolevPathSpace.contMDiff_trajectorySection`: it is as regular as the field.
* `TauCeti.SobolevPathSpace.sectionLinearization_trajectorySection_eq_fderiv`,
  `TauCeti.SobolevPathSpace.sectionLinearization_trajectorySection_apply`: its linearization at
  every path, in the preferred tube.
* `TauCeti.SobolevPathSpace.localTriv_sectionLinearization_trajectorySection`: its linearization at
  a trajectory, in every tube.
* `TauCeti.SobolevPathSpace.isFredholm_sectionLinearization_trajectorySection`,
  `TauCeti.SobolevPathSpace.index_sectionLinearization_trajectorySection`: the linearization is
  Fredholm, with the stated index.
* `TauCeti.SobolevPathSpace.exists_isManifold_trajectorySection_eq_zero`: the manifold of
  trajectories when all of them are regular.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1,
  Section 2.2 and Appendix A.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix A.3, for
  Fredholm sections of Banach bundles.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti.WeakDerivStep
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

namespace SobolevPathSpace

section TrajectorySection

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {x y : N} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ (⊤ : ℝ≥0∞)}

/-- The **trajectory section** `β ↦ β' - X(β)` of a time-dependent vector field `X` on the space of
Sobolev paths from `x` to `y`, a section of the bundle of `Lᵖ` vector fields along these paths. Its
value at `β` is defined by its coordinate expression `TauCeti.IsPathTube.trajectorySection` in the
preferred tube of `β`. For a `C¹` field stationary near `±∞`, and vanishing at `x` and `y` there,
the same formula holds in every tube (`TauCeti.SobolevPathSpace.localTriv_trajectorySection`), and
the value is the velocity of `β` minus `X` along `β`
(`TauCeti.SobolevPathSpace.ae_hasMFDerivAt_lpField_trajectorySection_add`). -/
def trajectorySection (X : ℝ → (n : N) → TangentSpace J n) (β : SobolevPathSpace J hp x y) :
    (lpBundleCore J hp x y).Fiber β :=
  β.isPathTube_pathTubeAt.trajectorySection hp X β

/-- The trajectory section is its coordinate expression in the preferred tube of the path. -/
theorem trajectorySection_def (X : ℝ → (n : N) → TangentSpace J n)
    (β : SobolevPathSpace J hp x y) :
    trajectorySection X β = β.isPathTube_pathTubeAt.trajectorySection hp X β :=
  (rfl)

section Regularity

variable [IsManifold J 1 N] {X : ℝ → (n : N) → TangentSpace J n}
  {Xminus Xplus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
  (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0)
include hbot htop hx hy

/-! ### The values of the section -/

/-- **The trivialization of a tube reads the trajectory section as its coordinate expression in the
tube**, `ξ ↦ ξ' - Y(·, ξ)`. -/
theorem localTriv_trajectorySection
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩ ⟨β, trajectorySection X β⟩).2 =
      h.trajectorySection hp X β := by
  have h₀ := β.isPathTube_pathTubeAt
  have hβ₀ := β.mem_sobolevChart_pathTubeAt_source
  rw [VectorBundleCore.localTriv_apply, lpBundleCore_indexAt, trajectorySection_def]
  refine Lp.ext ?_
  filter_upwards [coeFn_lpBundleCore_coordChange ⟨β.pathTubeAt, h₀⟩ ⟨Θ, h⟩ hβ₀ hβ
      (h₀.trajectorySection hp X β),
    h₀.trajectorySection_ae_eq_fderiv_apply hbot htop hx hy h hX hβ₀ hβ] with s h₁ h₂
  have hmem := h₀.mk_toZeroAtInfty_sobolevChart_mem_trans_symm_source h hβ₀ hβ s
  rw [h₀.toZeroAtInfty_sobolevChart_apply hβ₀] at hmem
  have hd := ((h₀.contDiffOn_pathTubeTransition h).contDiffAt
    ((β.pathTubeAt.trans Θ.symm).open_source.mem_nhds hmem)).differentiableAt (by simp)
  refine h₁.trans (Eq.symm (h₂.trans ?_))
  rw [h₀.toZeroAtInfty_sobolevChart_apply hβ₀, fderiv_slice_right hd,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- **The value of the trajectory section at a path is the velocity of the path minus the field.**
At almost every time `s` the Sobolev path `β` is differentiable, with velocity the sum of the value
at `s` of the vector field `β' - X(β)` along `β` and of `X s (β s)`. By
`TauCeti.SobolevPathSpace.lpField_ae_eq_iff` this determines the section. -/
theorem ae_hasMFDerivAt_lpField_trajectorySection_add
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    (β : SobolevPathSpace J hp x y) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), HasMFDerivAt 𝓘(ℝ, ℝ) J β s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (lpField (trajectorySection X β) s + X s (β s))) := by
  have h := β.isPathTube_pathTubeAt
  have hβ := β.mem_sobolevChart_pathTubeAt_source
  filter_upwards [pathTubeTangentCoord_lpField_ae h hβ (trajectorySection X β),
    h.trajectorySection_apply_ae hbot htop hx hy hX hβ,
    ae_restrict_of_ae (ae_hasDerivAt_toZeroAtInfty hp (h.sobolevChart hp β))] with s h₁ h₂ h₃
  rw [localTriv_trajectorySection hbot htop hx hy hX h hβ, h₂] at h₁
  rw [h.hasMFDerivAt_iff_hasDerivAt_symm X (.of_forall (h.mem_sobolevChart_source.1 hβ)),
    add_sub_cancel_right, h₁, ← h.toZeroAtInfty_sobolevChart_apply hβ, add_sub_cancel]
  exact h₃.congr_of_eventuallyEq (.of_forall fun t ↦ (h.toZeroAtInfty_sobolevChart_apply hβ t).symm)

/-- **The zeros of the trajectory section are the trajectories**: a Sobolev path `β` from `x` to
`y` is a zero exactly when it is differentiable with velocity `X s (β s)` at every time `s`. -/
theorem trajectorySection_eq_zero_iff
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} :
    trajectorySection X β = 0 ↔
      ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s))) :=
  β.isPathTube_pathTubeAt.trajectorySection_eq_zero_iff hbot htop hx hy hX
    β.mem_sobolevChart_pathTubeAt_source

omit hbot htop hx hy in
/-- **The zeros of the trajectory section of an autonomous field are its integral curves**: for a
`C¹` vector field `V` vanishing at `x` and `y`, a Sobolev path from `x` to `y` is a zero of the
section exactly when it is an integral curve of `V`. -/
theorem trajectorySection_const_eq_zero_iff {V : (n : N) → TangentSpace J n}
    (hV : ContMDiff J J.tangent 1 fun n ↦ (⟨n, V n⟩ : TangentBundle J N)) (hx : V x = 0)
    (hy : V y = 0) {β : SobolevPathSpace J hp x y} :
    trajectorySection (fun _ ↦ V) β = 0 ↔ IsMIntegralCurve β V :=
  β.isPathTube_pathTubeAt.trajectorySection_const_eq_zero_iff hV hx hy
    β.mem_sobolevChart_pathTubeAt_source

/-! ### Regularity -/

/-- Near a path in the domain of the chart of a tube, the fibre coordinates of the trajectory
section in the trivialization of the tube are the trajectory section read in the tube. -/
private theorem localTriv_trajectorySection_eventuallyEq
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    (fun γ : SobolevPathSpace J hp x y ↦
        ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩ ⟨id γ, trajectorySection X γ⟩).2) =ᶠ[𝓝 β]
      h.trajectorySection hp X := by
  filter_upwards [h.isOpen_sobolevChart_source.mem_nhds hβ] with γ hγ
  exact localTriv_trajectorySection hbot htop hx hy hX h hγ

/-- In the trivialization of a tube, the trajectory section of a `C^n` field is `C^n` near a path in
the domain of the chart of the tube. -/
private theorem contMDiffAt_localTriv_trajectorySection {n : ℕ∞} (hn : 1 ≤ n)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    ContMDiffAt 𝓘(ℝ, SobolevPath p E) 𝓘(ℝ, Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) n
      (fun γ : SobolevPathSpace J hp x y ↦
        ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩ ⟨id γ, trajectorySection X γ⟩).2) β :=
  ((h.contMDiffOn_trajectorySection hbot htop hx hy hn hX).contMDiffAt
    (h.isOpen_sobolevChart_source.mem_nhds hβ)).congr_of_eventuallyEq
      (localTriv_trajectorySection_eventuallyEq hbot htop hx hy
        (hX.of_le (by exact_mod_cast hn)) h hβ)

/-- **The trajectory section is as regular as the field**: for a `C^n` field, `n ≥ 1`, it is a `C^n`
section of the bundle of `Lᵖ` vector fields along Sobolev paths. -/
theorem contMDiff_trajectorySection {n : ℕ∞} (hn : 1 ≤ n)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) :
    ContMDiff 𝓘(ℝ, SobolevPath p E)
      (𝓘(ℝ, SobolevPath p E).prod 𝓘(ℝ, Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) n
      fun β : SobolevPathSpace J hp x y ↦
        TotalSpace.mk' (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (E := (lpBundleCore J hp x y).Fiber) β (trajectorySection X β) := by
  intro β
  rw [contMDiffAt_section_iff, VectorBundleCore.trivializationAt,
    ← VectorBundleCore.localTrivAt_def, lpBundleCore_indexAt]
  exact contMDiffAt_localTriv_trajectorySection hbot htop hx hy hn hX β.isPathTube_pathTubeAt
    β.mem_sobolevChart_pathTubeAt_source

/-! ### The linearization -/

/-- **The linearization of the trajectory section at an arbitrary path** is the derivative of the
section in the chart of the preferred tube of the path. At a path which is not a trajectory the
intrinsic linearization depends on the trivialization, and it is taken in the preferred one. -/
theorem sectionLinearization_trajectorySection_eq_fderiv
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) (β : SobolevPathSpace J hp x y) :
    sectionLinearization (F := Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      (E := (lpBundleCore J hp x y).Fiber) 𝓘(ℝ, SobolevPath p E) id (trajectorySection X) β =
      fderiv ℝ (β.isPathTube_pathTubeAt.trajectorySection hp X ∘
        (β.isPathTube_pathTubeAt.sobolevChart hp).symm)
          (β.isPathTube_pathTubeAt.sobolevChart hp β) := by
  have hself : (lpBundleCore J hp x y).coordChange ((lpBundleCore J hp x y).indexAt β)
      ((lpBundleCore J hp x y).indexAt β) β = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext
      ((lpBundleCore J hp x y).coordChange_self _ β ((lpBundleCore J hp x y).mem_baseSet_at β))
  have hloc := (localTriv_trajectorySection_eventuallyEq hbot htop hx hy hX β.isPathTube_pathTubeAt
    β.mem_sobolevChart_pathTubeAt_source).mvfderiv_eq (I := 𝓘(ℝ, SobolevPath p E))
  rw [sectionLinearization_def, id,
    VectorBundleCore.trivializationAt_symmL _ (mem_baseSet_trivializationAt _ _ β), hself,
    VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def, lpBundleCore_indexAt,
    ← toPartialEquiv_chartAt]
  -- The coercions to functions of an open partial homeomorphism and of its inverse are by
  -- definition those of the underlying partial equivalence, and the fibre at `β` is by definition
  -- the model fibre.
  exact (ContinuousLinearMap.id_comp _).trans (hloc.trans fderiv_comp_chartAt_symm.symm)

/-- **The linearization of the trajectory section at an arbitrary path is a trajectory operator.**
It sends a tangent vector `v` of the path space at `β` to `η' + A η`, where `η ∈ W^{1,p}(ℝ, E)`
consists of the coordinates of `v` in the preferred tube of `β`, and `A s = -∂ᵥY (s, ξ s)`, for the
field `Y` in this tube and the path `ξ` which gives `β` in it. At a trajectory the same formula
holds in every tube
(`TauCeti.SobolevPathSpace.localTriv_sectionLinearization_trajectorySection`). -/
theorem sectionLinearization_trajectorySection_apply
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) (β : SobolevPathSpace J hp x y)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      -fderiv ℝ (fun v ↦ pathTubeField J β.pathTubeAt X (s, v)) (β.pathTubeAt.symm (s, β s)).2)
    (v : TangentSpace 𝓘(ℝ, SobolevPath p E) β) :
    sectionLinearization (F := Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      (E := (lpBundleCore J hp x y).Fiber) 𝓘(ℝ, SobolevPath p E) id (trajectorySection X) β v =
      trajectoryOperator AL
        (mvfderiv 𝓘(ℝ, SobolevPath p E) (β.isPathTube_pathTubeAt.sobolevChart hp) β v) := by
  have h := β.isPathTube_pathTubeAt
  have hβ := β.mem_sobolevChart_pathTubeAt_source
  have hd := (h.hasStrictFDerivAt_trajectorySection_comp_symm hbot htop hx hy hX
    ((h.sobolevChart hp).map_source hβ) (AL := AL) (by
      simpa only [h.toZeroAtInfty_sobolevChart_apply hβ] using hAL)).hasFDerivAt
  have : IsManifold 𝓘(ℝ, SobolevPath p E) 1 (SobolevPathSpace J hp x y) :=
    .of_le (n := ∞) (by simp)
  have hpref := fderiv_comp_chartAt_symm (𝕜 := ℝ) (E := SobolevPath p E)
    (g := h.trajectorySection hp X) (z := β)
  have hchart := mvfderiv_apply_eq_fderiv_comp_symm (g := h.trajectorySection hp X)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, SobolevPath p E)) (n := 1) β)
    (mem_chart_source _ β) v
  rw [sectionLinearization_trajectorySection_eq_fderiv hbot htop hx hy hX]
  rw [← toPartialEquiv_chartAt] at hd ⊢
  exact (DFunLike.congr_fun hpref v).trans
    (hchart.trans (DFunLike.congr_fun hd.fderiv _))

/-- **The linearization of the trajectory section at a trajectory.** Let `β` be a zero of the
section with graph in the image of a tube, and let `v` be a tangent vector of the path space at `β`.
The trivialization of the tube reads the intrinsic linearization of the section at `v` as `η' + A
η`, where `η ∈ W^{1,p}(ℝ, E)` consists of the coordinates of `v` in the tube, and the coefficient is
`A s = -∂ᵥY (s, ξ s)`, for the field `Y` in the tube and the path `ξ` which gives `β` in it. -/
theorem localTriv_sectionLinearization_trajectorySection
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hzero : trajectorySection X β = 0)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      -fderiv ℝ (fun v ↦ pathTubeField J Θ X (s, v)) (Θ.symm (s, β s)).2)
    (v : TangentSpace 𝓘(ℝ, SobolevPath p E) β) :
    ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩ ⟨β, sectionLinearization
      (F := Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) (E := (lpBundleCore J hp x y).Fiber)
        𝓘(ℝ, SobolevPath p E) id (trajectorySection X) β v⟩).2 =
      trajectoryOperator AL (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.sobolevChart hp) β v) := by
  have hmem : β ∈ ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩).baseSet := by
    rwa [lpBundleCore_localTriv_baseSet]
  have key := DFunLike.congr_fun (continuousLinearMapAt_comp_sectionLinearization continuousAt_id
    hmem ((contMDiffAt_localTriv_trajectorySection hbot htop hx hy le_rfl hX h
      hβ).mdifferentiableAt (by simp)) hzero) v
  have hd := (h.hasStrictFDerivAt_trajectorySection_comp_symm hbot htop hx hy hX
    ((h.sobolevChart hp).map_source hβ) (AL := AL) (by
      simpa only [h.toZeroAtInfty_sobolevChart_apply hβ] using hAL)).hasFDerivAt
  obtain ⟨e, he, heq⟩ := h.exists_mem_atlas_toPartialEquiv_eq (hp := hp)
  have hβe : β ∈ e.source := by rwa [heq]
  have : IsManifold 𝓘(ℝ, SobolevPath p E) 1 (SobolevPathSpace J hp x y) :=
    .of_le (n := ∞) (by simp)
  rw [(localTriv_trajectorySection_eventuallyEq hbot htop hx hy hX h hβ).mvfderiv_eq,
    mvfderiv_apply_eq_fderiv_comp_symm (IsManifold.subset_maximalAtlas he) hβe] at key
  rw [← heq] at hd ⊢
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hmem _).symm.trans
    (key.trans (DFunLike.congr_fun hd.fderiv _))

end Regularity

end TrajectorySection

/-! ### Hyperbolic ends -/

section Fredholm

variable {E H N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J 1 N] {x y : N} {hp : (2 : ℝ≥0∞) ≠ ⊤}
  {X : ℝ → (n : N) → TangentSpace J n}
  {Xminus Xplus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
  (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0)
include hbot htop hx hy

variable (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
    fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
  (hminus : (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.HasLyapunovForm)
  (hplus : (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.HasLyapunovForm)
include hX hminus hplus

/-- **The linearization of the trajectory section is Fredholm when the ends are hyperbolic.** Let
`X` be a `C¹` time-dependent vector field on a finite-dimensional manifold without boundary, equal
near `-∞` to a field `X⁻` vanishing at `x` and near `+∞` to a field `X⁺` vanishing at `y`, whose
linearizations at `x` and at `y` have Lyapunov forms, that is, are hyperbolic. Then at every path in
`P^{1,2}(x, y)` the linearization of the section, from the tangent space of the path space to the
`L²` vector fields along the path, is a Fredholm operator. It is the trajectory operator of
`TauCeti.SobolevPathSpace.sectionLinearization_trajectorySection_apply`. -/
theorem isFredholm_sectionLinearization_trajectorySection (β : SobolevPathSpace J hp x y) :
    (sectionLinearization (F := Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      (E := (lpBundleCore J hp x y).Fiber) 𝓘(ℝ, SobolevPath 2 E) id
        (trajectorySection X) β).IsFredholm := by
  have h := β.isPathTube_pathTubeAt
  rw [sectionLinearization_trajectorySection_eq_fderiv hbot htop hx hy hX]
  exact h.isFredholm_fderiv_trajectorySection_comp_symm hX hbot htop hx hy hminus hplus
    ((h.sobolevChart hp).map_source β.mem_sobolevChart_pathTubeAt_source)

/-- **The index of the linearization of the trajectory section** at a path in `P^{1,2}(x, y)` is
`dim Eᵘ(DX⁻(x)) - dim Eᵘ(DX⁺(y))`, the difference of the dimensions of the unstable subspaces of
the linearizations of the limit fields at the two ends, which are assumed hyperbolic. For minus the
gradient of a Morse function it is the difference of the Morse indices of `x` and `y`. The
linearization is the trajectory operator of
`TauCeti.SobolevPathSpace.sectionLinearization_trajectorySection_apply`. -/
theorem index_sectionLinearization_trajectorySection (β : SobolevPathSpace J hp x y) :
    (sectionLinearization (F := Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      (E := (lpBundleCore J hp x y).Fiber) 𝓘(ℝ, SobolevPath 2 E) id
        (trajectorySection X) β).index =
      (Module.finrank ℝ
        (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.unstableSubspace : ℤ) -
        Module.finrank ℝ
          (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.unstableSubspace := by
  have h := β.isPathTube_pathTubeAt
  rw [sectionLinearization_trajectorySection_eq_fderiv hbot htop hx hy hX]
  exact h.index_fderiv_trajectorySection_comp_symm hX hbot htop hx hy hminus hplus
    ((h.sobolevChart hp).map_source β.mem_sobolevChart_pathTubeAt_source)

omit hX in
/-- **The manifold of trajectories.** Let `X` be a `C^n` time-dependent vector field, `n ≥ 1`, with
hyperbolic ends as in `TauCeti.SobolevPathSpace.isFredholm_sectionLinearization_trajectorySection`,
and suppose that the linearization of the trajectory section is surjective at every trajectory in
`P^{1,2}(x, y)`. Suppose also that the index `dim Eᵘ(DX⁻(x)) - dim Eᵘ(DX⁺(y))` is a natural number
`d`. This has to be assumed, since surjectivity says nothing if there are no trajectories. Then the
trajectories form a `C^n` manifold of dimension `d`. Its inclusion into the path space is a `C^n`
immersion, whose tangent image at a trajectory is the kernel of the linearization.

The charted-space structure is supplied as a witness, so it can be installed locally with `letI`. -/
theorem exists_isManifold_trajectorySection_eq_zero {n : ℕ∞} (hn : 1 ≤ n)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) {d : ℕ}
    (hd : (Module.finrank ℝ
      (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.unstableSubspace : ℤ) -
        Module.finrank ℝ
          (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.unstableSubspace = d)
    (hreg : ∀ β : SobolevPathSpace J hp x y, trajectorySection X β = 0 → Function.Surjective
      (sectionLinearization (F := Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
        (E := (lpBundleCore J hp x y).Fiber) 𝓘(ℝ, SobolevPath 2 E) id (trajectorySection X) β)) :
    ∃ cs : ChartedSpace (Fin d → ℝ) {β : SobolevPathSpace J hp x y | trajectorySection X β = 0},
      letI := cs
      IsManifold 𝓘(ℝ, Fin d → ℝ) n
          {β : SobolevPathSpace J hp x y | trajectorySection X β = 0} ∧
        Manifold.IsImmersionOfComplement (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
          𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, SobolevPath 2 E) n
          (Subtype.val : {β : SobolevPathSpace J hp x y | trajectorySection X β = 0} → _) ∧
        ∀ β : {β : SobolevPathSpace J hp x y | trajectorySection X β = 0},
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, SobolevPath 2 E) Subtype.val β).range =
            (sectionLinearization (F := Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
              (E := (lpBundleCore J hp x y).Fiber) 𝓘(ℝ, SobolevPath 2 E) id
                (trajectorySection X) β.val).ker := by
  have hX₁ := hX.of_le (m := 1) (by exact_mod_cast hn)
  have : IsManifold 𝓘(ℝ, SobolevPath 2 E) n (SobolevPathSpace J hp x y) :=
    .of_le (n := ∞) (by exact_mod_cast le_top)
  have : ContMDiffVectorBundle n (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      (lpBundleCore J hp x y).Fiber 𝓘(ℝ, SobolevPath 2 E) :=
    .of_le (n := ∞) (by exact_mod_cast le_top)
  exact exists_isManifold_sectionZero_of_contMDiff (b := id)
    (E := (lpBundleCore J hp x y).Fiber) (I := 𝓘(ℝ, SobolevPath 2 E))
    (by exact_mod_cast (one_pos.trans_le hn).ne')
    (fun β _ ↦ contMDiff_trajectorySection hbot htop hx hy hn hX β)
    (fun β _ ↦ isFredholm_sectionLinearization_trajectorySection hbot htop hx hy hX₁ hminus
      hplus β) hreg
    fun β _ ↦ (ContinuousLinearMap.index_def _).symm.trans
      ((index_sectionLinearization_trajectorySection hbot htop hx hy hX₁ hminus hplus β).trans hd)

end Fredholm

end SobolevPathSpace

end TauCeti
