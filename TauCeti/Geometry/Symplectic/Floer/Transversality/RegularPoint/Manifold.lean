/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.RegularPoint.Coordinate
public import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Manifold
import TauCeti.Dynamics.Flow.Translation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Vanishing
import TauCeti.Geometry.Manifold.MFDeriv.Slice
import TauCeti.Topology.Codiscrete

/-!
# Regular points of Floer cylinders in a manifold

Let `M` be a boundaryless manifold with a two-form `ω`, such as a closed symplectic manifold, and
let `u : ℝ × ℝ → M` be a Floer cylinder: a solution of `∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0` for a
time-dependent family `J_t` of almost complex structures and a time-dependent Hamiltonian `H_t`,
with `u(s, t) → xm(t)` as `s → -∞` and `u(s, t) → xp(t)` as `s → +∞`. Its *regular points*, in the
sense of Floer, Hofer and Salamon, are the points `(s, t)` with

* `∂ₛu(s, t) ≠ 0`,
* `u(s, t) ≠ xm(t)` and `u(s, t) ≠ xp(t)`, and
* `u(s', t) ≠ u(s, t)` for every `s' ≠ s`

(`TauCeti.Floer.mregularPoints`). Transversality for the moduli spaces of Floer cylinders, with
respect to variations of `J_t`, is proved at these points, and rests on the theorem that the
regular points of a nonstationary cylinder form an open dense set. This file proves it for
cylinders in a manifold; `TauCeti.Floer.isOpen_regularPoints` and
`TauCeti.Floer.dense_regularPoints` are the statements for a symplectic vector space.

* **Openness** (`TauCeti.Floer.isOpen_mregularPoints`). For a `C¹` map `u` whose ends converge
  locally uniformly in `t`, in the sense that `u(s, t') → xm(t)` as `s → -∞` and `t' → t`, and
  similarly at `+∞`, the regular points form an open set. This is the topological argument of
  `TauCeti.eventually_forall_slice_eq_imp_eq_of_tendsto`, which needs only a Hausdorff target; the
  local injectivity of `(s, t) ↦ (u(s, t), t)` near a point where `∂ₛu ≠ 0` is read in a chart.
* **The zeros of `∂ₛu`** (`TauCeti.Floer.setOf_mfderiv_apply_ne_zero_mem_codiscrete`). In the
  chart at a point of `M`, the coordinate expression of `u` solves the cylindrical coordinate
  Floer equation `∂ₜv - X(t, v) = J(t, v) ∂ₛv`, whose data are `J` and the Hamiltonian vector field
  read in the chart; its derivative `∂ₛv` obeys a Cauchy–Riemann inequality, so its zeros are
  isolated unless it vanishes identically near the point
  (`Floer.setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub`).
  The points near which `∂ₛu` vanishes identically therefore form an open and closed subset of the
  plane. So if `u` is not stationary, the zeros of `∂ₛu` are isolated in the plane.
* **Density** (`TauCeti.Floer.dense_mregularPoints`). The argument of Floer, Hofer and Salamon, as
  for `TauCeti.Floer.dense_regularPoints`. If an open set contains no regular point, Baire's
  theorem chooses the competitors `s'` continuously, as a function `φ(s, t)`, on a smaller open set
  where `∂ₛu ≠ 0` (`TauCeti.exists_continuousOn_slice_eq_of_forall_exists_ne`). Read in the chart
  at the common value `u(φ(s, t), t) = u(s, t)`, the Floer equation at the two points has the same
  data, so `φ(s, t) = s + c` (`TauCeti.Floer.hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub`).
  Then `u` agrees with its translate by `c` on an open set, hence everywhere by unique continuation
  (`TauCeti.SmoothTwoForm.periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn`), and a periodic
  slice with limits at both ends only takes the values of the asymptotic orbits.

The regularity of the data is stated in the charts of `M`: the family `J_t` and the Hamiltonian
vector field of `H_t`, read in the chart at every point
(`TauCeti.Floer.almostComplexInChartAt`, `TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt`),
are `C¹` in `t` and the chart coordinate, as for the unique continuation theorem
`TauCeti.SmoothTwoForm.eqOn_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn`. No closedness or
nondegeneracy of `ω` is used.

## Main definitions

* `TauCeti.Floer.mregularPoints`: the regular points of a map `u : ℝ × ℝ → M` relative to two
  loops.

## Main results

* `TauCeti.Floer.isOpen_mregularPoints`: the regular points of a `C¹` map with converging ends form
  an open set.
* `TauCeti.Floer.interior_setOf_eq_subset_setOf_mfderiv_apply_eq_zero`: `∂ₛu` vanishes where `u`
  follows a loop.
* `TauCeti.Floer.setOf_mfderiv_apply_ne_zero_mem_codiscrete`: the zeros of `∂ₛu` of a nonstationary
  Floer cylinder in a manifold are isolated.
* `TauCeti.Floer.eq_or_eq_of_eqOn_comp_add_of_isComplexLinearMap_perturbedMFDeriv`: a Floer
  cylinder agreeing with a translate on an open set takes only the values of its asymptotic orbits.
* `TauCeti.Floer.dense_mregularPoints`: the regular points of a nonstationary Floer cylinder in a
  manifold are dense.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. **80** (1995), 251–292 (the regular points of a Floer trajectory and the
  proof of their density followed here).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229.
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {u : ℝ × ℝ → M}
  {xm xp : ℝ → M}

variable (I) in
/-- The regular points of Floer, Hofer and Salamon of a map `u : ℝ × ℝ → M` into a manifold,
relative to loops `xm` and `xp`: the points `(s, t)` with `∂ₛu(s, t) ≠ 0`, `u(s, t) ≠ xm(t)`,
`u(s, t) ≠ xp(t)` and `u(s', t) ≠ u(s, t)` for all `s' ≠ s`. For a Floer cylinder, `xm` and `xp` are
its asymptotic orbits. For a map into a normed space this is `TauCeti.Floer.regularPoints`. -/
def mregularPoints (u : ℝ × ℝ → M) (xm xp : ℝ → M) : Set (ℝ × ℝ) :=
  {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0 ∧ u z ≠ xm z.2 ∧ u z ≠ xp z.2 ∧
    ∀ s, u (s, z.2) = u z → s = z.1}

@[simp]
theorem mem_mregularPoints {z : ℝ × ℝ} :
    z ∈ mregularPoints I u xm xp ↔ mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0 ∧
      u z ≠ xm z.2 ∧ u z ≠ xp z.2 ∧ ∀ s, u (s, z.2) = u z → s = z.1 :=
  Iff.rfl

/-! ### Reading `∂ₛu` in a chart -/

variable [IsManifold I (⊤ : ℕ∞) M]

/-- **A nonvanishing `∂ₛu` makes `(s, t) ↦ (u(s, t), t)` injective nearby.** If `u` is `C¹` with
`∂ₛu(z) ≠ 0`, then two points near `z` on one horizontal line `t = const` have different images
under `u`. -/
theorem exists_mem_nhds_injOn_of_mfderiv_apply_ne_zero
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {z : ℝ × ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0) :
    ∃ N ∈ 𝓝 z, InjOn (fun w ↦ (u w, w.2)) N := by
  have hU : IsOpen (u ⁻¹' (extChartAt I (u z)).source) :=
    (isOpen_extChartAt_source (u z)).preimage hu.continuous
  have hzU : z ∈ u ⁻¹' (extChartAt I (u z)).source := mem_extChartAt_source (u z)
  obtain ⟨N, hN, hinj⟩ := exists_mem_nhds_injOn_of_fderiv_apply_ne_zero
    ((hu.contDiffOn_extChartAt_comp (u z)).contDiffAt (hU.mem_nhds hzU))
    ((hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff hzU _).not.2 h)
  refine ⟨N ∩ u ⁻¹' (extChartAt I (u z)).source, inter_mem hN (hU.mem_nhds hzU),
    fun w hw w' hw' hww' ↦ hinj hw.1 hw'.1 ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hww'
  simp only [comp_apply, h₁, h₂]

/-! ### Openness -/

/-- **The regular points form an open set.** Let `u : ℝ × ℝ → M` be a `C¹` map into a Hausdorff
manifold, and `xm`, `xp` continuous loops such that `u(s, t') → xm(t)` as `s → -∞` and `t' → t`,
and `u(s, t') → xp(t)` as `s → +∞` and `t' → t`, for every `t`. Then the regular points of `u`
form an open subset of `ℝ × ℝ`. -/
theorem isOpen_mregularPoints [T2Space M] (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hxm : Continuous xm) (hxp : Continuous xp)
    (hm : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (xm t)))
    (hp : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (xp t))) :
    IsOpen (mregularPoints I u xm xp) := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  obtain ⟨hd, hmz, hpz, hinj⟩ := hz
  have huc := hu.continuous
  filter_upwards [(hu.isOpen_setOf_mfderiv_apply_ne_zero stdComplexLineReal).mem_nhds hd,
    (huc.continuousAt.ne_iff_eventually_ne (hxm.comp continuous_snd).continuousAt).1 hmz,
    (huc.continuousAt.ne_iff_eventually_ne (hxp.comp continuous_snd).continuousAt).1 hpz,
    eventually_forall_slice_eq_imp_eq_of_tendsto (fun _ ↦ huc.continuousAt) (hm z.2) (hp z.2)
      (exists_mem_nhds_injOn_of_mfderiv_apply_ne_zero hu hd) hmz hpz hinj]
    with w h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **`∂ₛu` vanishes where `u` follows a loop.** On the interior of the set of points where
`u(s, t) = x(t)`, the map `u` does not depend on `s`, so `∂ₛu = 0` there. -/
theorem interior_setOf_eq_subset_setOf_mfderiv_apply_eq_zero {x : ℝ → M} :
    interior {z : ℝ × ℝ | u z = x z.2} ⊆
      {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal = 0} := by
  intro z hz
  -- `u` is constant along the horizontal line through `z`, whose velocity is `(1, 0)`.
  have h0 : u ∘ (fun s : ℝ ↦ (s, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ x z.2 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.1 hz)
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (s, z.2)) z.1 (1 : ℝ) =
      stdComplexLineReal := by
    have hl : HasFDerivAt (fun s : ℝ ↦ (s, z.2)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    -- The tangent spaces of `ℝ` and `ℝ × ℝ` are the spaces themselves.
    rw [hl.hasMFDerivAt.mfderiv]
    rfl
  have h := TauCeti.mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const
    (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ)) (K := I) h0 (1 : ℝ)
  rwa [hd] at h

/-! ### Floer cylinders in a chart -/

section Floer

variable [FiniteDimensional ℝ E] {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

variable {ω : SmoothTwoForm I M} {Hm : ℝ → M → ℝ}

/-- **A Floer cylinder in a chart.** At a point `z` with `u z` in the source of the chart at `α`,
the coordinate expression `v = extChartAt I α ∘ u` of a solution of the Floer equation
`∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0` solves the cylindrical coordinate Floer equation
`∂ₜv - X(t, v) = J(t, v) ∂ₛv` at `z`, for `J` and the Hamiltonian vector field read in the
chart. -/
private theorem fderiv_extChartAt_comp_stdComplexLineImag_sub {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)
    {α : M} (hz : u z ∈ (extChartAt I α).source) :
    fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineImag -
        ω.hamiltonianVectorFieldInChartAt α Hm (z.2, (extChartAt I α ∘ u) z) =
      almostComplexInChartAt I α J (z.2, (extChartAt I α ∘ u) z)
        (fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal) := by
  have h := (ω.isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
    (J := fun z : ℝ × ℝ ↦ J z.2) hu hz).1 hF
  simp only [SmoothTwoForm.hamiltonianVectorFieldInChartAt_zero, Pi.zero_apply, sub_zero] at h
  rwa [SmoothTwoForm.hamiltonianVectorFieldInChartAt_comp ω α Hm Prod.snd,
    almostComplexInChartAt_comp Prod.snd] at h

/-- **A continuous competitor on the slices of a Floer cylinder is a translate to first order.**
Let `u` be a `C¹` solution of the Floer equation `∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0`, and let `φ`
be continuous on an open set `W`, with `u(φ(w), w.2) = u(w)` for `w ∈ W`. At a point `z ∈ W` with
`∂ₛu(φ(z), z.2) ≠ 0`, the function `w ↦ φ(w) - w.1` has derivative zero. -/
private theorem hasFDerivAt_sub_fst_of_forall_slice_eq (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)
    {φ : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hφc : ContinuousOn φ W)
    (hφu : ∀ w ∈ W, u (φ w, w.2) = u w) {z : ℝ × ℝ} (hz : z ∈ W)
    (hφG : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ z, z.2) stdComplexLineReal ≠ 0) :
    HasFDerivAt (fun w ↦ φ w - w.1) (0 : ℝ × ℝ →L[ℝ] ℝ) z := by
  -- Both `z` and `(φ z, z.2)` lie in the preimage `U` of the source of the chart at `u z`.
  have hU : IsOpen (u ⁻¹' (extChartAt I (u z)).source) :=
    (isOpen_extChartAt_source (u z)).preimage hu.continuous
  have hzU : z ∈ u ⁻¹' (extChartAt I (u z)).source := mem_extChartAt_source (u z)
  have hφU : (φ z, z.2) ∈ u ⁻¹' (extChartAt I (u z)).source := by
    rw [mem_preimage, hφu z hz]
    exact mem_extChartAt_source (u z)
  have hv := hu.contDiffOn_extChartAt_comp (u z)
  have h := hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub
    (J := almostComplexInChartAt I (u z) J) (X := ω.hamiltonianVectorFieldInChartAt (u z) Hm)
    (ContinuousLinearMap.ext fun w ↦ by
      simpa using almostComplexInChartAt_apply_apply (J := J) ((extChartAt I (u z)).map_source hzU)
        z.2 w)
    ((hv.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero)
    ((hv.contDiffAt (hU.mem_nhds hφU)).differentiableAt one_ne_zero)
    (fderiv_extChartAt_comp_stdComplexLineImag_sub (hu.mdifferentiable one_ne_zero z) (hF z) hzU)
    (fderiv_extChartAt_comp_stdComplexLineImag_sub (hu.mdifferentiable one_ne_zero _)
      (hF (φ z, z.2)) hφU)
    ((hφc z hz).continuousAt (hW.mem_nhds hz))
    (eventually_of_mem (hW.mem_nhds hz) fun w hw ↦ by simp only [comp_apply, hφu w hw])
    ((hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff hφU _).not.2 hφG)
  have h' := h.sub (hasFDerivAt_fst (p := z))
  rwa [sub_self] at h'

variable [I.Boundaryless]

/-- **A Floer cylinder agreeing with a translate takes only asymptotic values.** Let `u` be a `C¹`
solution of the Floer equation `∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0` in a boundaryless Hausdorff
manifold, where `J_t` and the Hamiltonian vector field of `H_t`, read in every chart, are `C¹` in
`t` and the chart coordinate, with `u(s, t) → xm(t)` as `s → -∞` and `u(s, t) → xp(t)` as
`s → +∞` for every `t`. If `u(s + c, t) = u(s, t)` on a nonempty open set, for some `c ≠ 0`, then
`u(s, t)` is `xm(t)` or `xp(t)` at every point. -/
theorem eq_or_eq_of_eqOn_comp_add_of_isComplexLinearMap_perturbedMFDeriv [T2Space M]
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hH : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α Hm)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)
    (hm : ∀ t, Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (xm t)))
    (hp : ∀ t, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (xp t))) {c : ℝ} (hc : c ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUc : EqOn u (fun z ↦ u (z + (c, 0))) U) (z : ℝ × ℝ) : u z = xm z.2 ∨ u z = xp z.2 := by
  -- The data read in the chart, as functions of `(s, t)` and the chart coordinate, are `C¹`.
  have hmaps (α : M) : MapsTo (fun p : (ℝ × ℝ) × E ↦ (p.1.2, p.2))
      (univ ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hsnd : ContDiff ℝ 1 fun p : (ℝ × ℝ) × E ↦ (p.1.2, p.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hJ' (α : M) : ContDiffOn ℝ 1 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target) := by
    have h : (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2) =
        almostComplexInChartAt I α J ∘ fun p ↦ (p.1.2, p.2) :=
      funext fun p ↦ almostComplexInChartAt_comp Prod.snd p
    exact h ▸ (hJ α).comp hsnd.contDiffOn (hmaps α)
  have hH' (α : M) : ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ Hm z.2)
      (univ ×ˢ (extChartAt I α).target) := by
    have h : (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ Hm z.2) =
        ω.hamiltonianVectorFieldInChartAt α Hm ∘ fun p ↦ (p.1.2, p.2) :=
      funext fun p ↦ SmoothTwoForm.hamiltonianVectorFieldInChartAt_comp ω α Hm Prod.snd p
    exact h ▸ (hH α).comp hsnd.contDiffOn (hmaps α)
  -- By unique continuation `u` is `(c, 0)`-periodic, and a periodic slice with limits at both
  -- ends takes only these values.
  have hper := SmoothTwoForm.periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn hJ' hH' hu hF
    hU hUne hUc
  have hslice : Periodic (fun s ↦ u (s, z.2)) c := fun s ↦ by simpa using hper (s, z.2)
  exact hslice.eq_or_eq_of_tendsto hc (hm _) (hp _) z.1

variable
  (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
  (hH : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α Hm)
    (univ ×ˢ (extChartAt I α).target))
  (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
  (hF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)

include hJ hH hu hF

/-- **The local alternative for `∂ₛu`.** Around every point there is a disc on which `∂ₛu` either
vanishes identically or has isolated zeros. -/
private theorem exists_forall_mfderiv_eq_zero_or_mem_codiscreteWithin (z₀ : ℝ × ℝ) :
    ∃ r > 0, (∀ w ∈ Metric.ball z₀ r, mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal = 0) ∨
      {w | mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal ≠ 0} ∈
        codiscreteWithin (Metric.ball z₀ r) := by
  set α := u z₀
  set U := u ⁻¹' (extChartAt I α).source
  have hU : IsOpen U := (isOpen_extChartAt_source α).preimage hu.continuous
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ (mem_extChartAt_source α)
  set v := extChartAt I α ∘ u
  have hT {w : ℝ × ℝ} (hw : w ∈ U) : univ ×ˢ (extChartAt I α).target ∈ 𝓝 (w.2, v w) :=
    (isOpen_univ.prod (isOpen_extChartAt_target α)).mem_nhds
      ⟨mem_univ _, (extChartAt I α).map_source hw⟩
  have hv : ContDiffOn ℝ 2 v (Metric.ball z₀ r) :=
    (hu.contDiffOn_extChartAt_comp α).mono hrU
  have hFv (w) (hw : w ∈ Metric.ball z₀ r) := fderiv_extChartAt_comp_stdComplexLineImag_sub
    ((hu.mdifferentiable (by norm_num)) w) (hF w) (hrU hw)
  refine ⟨r, hr, ?_⟩
  by_cases hne : ∃ w ∈ Metric.ball z₀ r, fderiv ℝ v w stdComplexLineReal ≠ 0
  · refine .inr (mem_of_superset (inter_mem
      (setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub
        Metric.isOpen_ball (convex_ball z₀ r).isPreconnected
        (fun w hw ↦ (hJ α).contDiffAt (hT (hrU hw))) (fun w hw ↦ (hH α).contDiffAt (hT (hrU hw)))
        (fun w hw ↦ ContinuousLinearMap.ext fun y ↦ by
          simpa [v] using almostComplexInChartAt_apply_apply (J := J)
            ((extChartAt I α).map_source (hrU hw)) w.2 y)
        hv hFv hne)
      (self_mem_codiscreteWithin _)) fun w hw ↦ ?_)
    exact (hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff (hrU hw.2) _).not.1
      hw.1
  · simp only [not_exists, not_and, not_not] at hne
    exact .inl fun w hw ↦
      (hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff (hrU hw) _).1 (hne w hw)

/-- **The zeros of `∂ₛu` are isolated.** Let `u : ℝ × ℝ → M` be a `C²` solution of the Floer
equation `∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0` in a boundaryless manifold, where `J_t` and the
Hamiltonian vector field of `H_t`, read in every chart, are `C¹` in `t` and the chart coordinate.
If `u` is not stationary, that is `∂ₛu` does not vanish identically, then its zeros form a discrete
subset of `ℝ × ℝ`. -/
theorem setOf_mfderiv_apply_ne_zero_mem_codiscrete
    (hne : ∃ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0) :
    {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0} ∈ codiscrete (ℝ × ℝ) := by
  -- The points near which `∂ₛu` vanishes identically form an open and closed set `Z`.
  set Z := {z : ℝ × ℝ | ∀ᶠ w in 𝓝 z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal = 0}
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hZc : IsClosed Z := by
    refine closure_subset_iff_isClosed.1 fun z₀ hz₀ ↦ ?_
    obtain ⟨r, hr, h | h⟩ := exists_forall_mfderiv_eq_zero_or_mem_codiscreteWithin hJ hH hu hF z₀
    · exact eventually_of_mem (Metric.ball_mem_nhds z₀ hr) h
    -- On a disc where the zeros are isolated, no point of `Z` can lie.
    obtain ⟨w, hwB, hwZ⟩ := mem_closure_iff.1 hz₀ _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    have h' : _ ∈ 𝓝[≠] w := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h w hwB
    obtain ⟨w', hw', hw'Z, hw'B⟩ := Filter.nonempty_of_mem (inter_mem h'
      (mem_nhdsWithin_of_mem_nhds (inter_mem hwZ (Metric.isOpen_ball.mem_nhds hwB))))
    rcases hw' with hw' | hw'
    exacts [(hw' hw'Z).elim, (hw' hw'B).elim]
  -- Since `u` is not stationary, `Z` is empty.
  have hZ : Z = ∅ := by
    refine (isClopen_iff.1 ⟨hZc, hZo⟩).resolve_right fun hZ ↦ ?_
    obtain ⟨z, hz⟩ := hne
    exact hz (show z ∈ Z from hZ ▸ mem_univ z).self_of_nhds
  refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun z₀ _ ↦ ?_
  obtain ⟨r, hr, h | h⟩ := exists_forall_mfderiv_eq_zero_or_mem_codiscreteWithin hJ hH hu hF z₀
  · exact absurd (show z₀ ∈ Z from eventually_of_mem (Metric.ball_mem_nhds z₀ hr) h)
      (hZ ▸ notMem_empty z₀)
  filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h z₀ (Metric.mem_ball_self hr),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hr)] with w hw hwB
  exact .inl (hw.resolve_right (not_not.2 hwB))

/-- **The regular points of a nonstationary Floer cylinder in a manifold are dense** (Floer, Hofer
and Salamon). Let `M` be a boundaryless Hausdorff manifold with a two-form `ω`, and let
`u : ℝ × ℝ → M` be a `C²` solution of the Floer equation `∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0`,
where `J_t` and the Hamiltonian vector field of `H_t`, read in every chart, are `C¹` in `t` and the
chart coordinate. Suppose `u(s, t)` tends to `xm(t)` as `s → -∞` and to `xp(t)` as `s → +∞`, for
continuous loops `xm` and `xp`. If `u` is not stationary, that is `∂ₛu` does not vanish
identically, then its regular points are dense in `ℝ × ℝ`. -/
theorem dense_mregularPoints [T2Space M]
    (hne : ∃ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0) (hxm : Continuous xm)
    (hxp : Continuous xp) (hm : ∀ t, Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (xm t)))
    (hp : ∀ t, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (xp t))) :
    Dense (mregularPoints I u xm xp) := by
  have hu1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le one_le_two
  have huc := hu.continuous
  set G := {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0}
  have hG : IsOpen G := hu1.isOpen_setOf_mfderiv_apply_ne_zero _
  have hcod : G ∈ codiscreteWithin univ :=
    setOf_mfderiv_apply_ne_zero_mem_codiscrete hJ hH hu hF hne
  -- The zeros of `∂ₛu` are isolated, so they are countably many and every open set meets `G`.
  have hGc : (univ \ G).Countable := by
    simpa using (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := univ \ G)
        (mem_of_superset hcod fun w hw ↦ by simp [hw]))
  have hGd : Dense G := by
    simpa [dense_iff_closure_eq, ← univ_subset_iff] using
      isOpen_univ.subset_closure_inter_of_mem_codiscreteWithin hcod
  -- An open set meeting `G` meets it away from an asymptotic orbit, where `∂ₛu` would vanish.
  have hloop (x : ℝ → M) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
      (hOne : (O ∩ G).Nonempty) : (O ∩ G ∩ {z | u z ≠ x z.2}).Nonempty := by
    refine not_not.1 fun h ↦ ?_
    obtain ⟨z, hz⟩ := hOne
    have hsub : O ∩ G ⊆ {z | u z = x z.2} := fun w hw ↦ not_not.1 fun h' ↦ h ⟨w, hw, h'⟩
    exact hz.2 (interior_setOf_eq_subset_setOf_mfderiv_apply_eq_zero (interior_maximal hsub
      (hO.inter hG) hz))
  have hne' {x : ℝ → M} (hx : Continuous x) : IsOpen {z : ℝ × ℝ | u z ≠ x z.2} :=
    isOpen_ne_fun huc (hx.comp continuous_snd)
  -- Suppose an open set `U` contains no regular point. On an open `W ⊆ U` where `∂ₛu ≠ 0` and `u`
  -- avoids the asymptotic orbits, competitors `φ` are chosen continuously, in `G`.
  refine dense_iff_inter_open.2 fun U hU hUne ↦ not_not.1 fun hR ↦ ?_
  have hO := ((hU.inter (hne' hxm)).inter hG).inter (hne' hxp)
  have hOne : (U ∩ {z | u z ≠ xm z.2} ∩ G ∩ {z | u z ≠ xp z.2}).Nonempty :=
    hloop xp (hU.inter (hne' hxm))
      (inter_right_comm U G {z | u z ≠ xm z.2} ▸ hloop xm hU (hGd.inter_open_nonempty U hU hUne))
  obtain ⟨W, hWU, hWo, ⟨z₀, hz₀⟩, φ, hφc, hφ⟩ := exists_continuousOn_slice_eq_of_forall_exists_ne
    huc.continuousOn isOpen_univ hG (subset_univ _)
    (fun p hp ↦ exists_mem_nhds_injOn_of_mfderiv_apply_ne_zero hu1 hp) hGc hO (subset_univ _)
    hOne fun w hw ↦ by
      have hwR : w ∉ mregularPoints I u xm xp := fun h ↦ hR ⟨w, hw.1.1.1, h⟩
      simp only [mem_mregularPoints, not_and, not_forall] at hwR
      obtain ⟨s, hs, hsw⟩ := hwR hw.1.2 hw.1.1.2 hw.2
      exact ⟨s, hsw, mem_univ _, hs⟩
  -- Read in the chart at the common value, `φ - fst` has derivative zero on `W`, so
  -- `φ(s, t) = s + c` on a ball around `z₀`, with `c ≠ 0`.
  have hd (z : ℝ × ℝ) (hz : z ∈ W) := hasFDerivAt_sub_fst_of_forall_slice_eq hu1 hF hWo hφc
    (fun w hw ↦ (hφ w hw).2.1) hz (hφ z hz).2.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo z₀ hz₀
  have hconst (w : ℝ × ℝ) (hw : w ∈ Metric.ball z₀ ε) : φ w - w.1 = φ z₀ - z₀.1 :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₀ ε).isPreconnected
      (fun w hw ↦ (hd w (hball hw)).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hd w (hball hw)).fderiv) hw (Metric.mem_ball_self hε)
  -- So `u` agrees with its translate by `c` on the ball, and `u(z₀)` is an asymptotic value.
  obtain ⟨⟨⟨-, hzm⟩, -⟩, hzp⟩ := hWU hz₀
  refine (eq_or_eq_of_eqOn_comp_add_of_isComplexLinearMap_perturbedMFDeriv hJ hH hu1 hF hm hp
    (sub_ne_zero.2 (hφ z₀ hz₀).1) Metric.isOpen_ball ⟨z₀, Metric.mem_ball_self hε⟩
    (fun w hw ↦ ?_) z₀).elim hzm hzp
  have hw' : (φ w, w.2) = w + (φ z₀ - z₀.1, 0) :=
    Prod.ext (by simp only [Prod.fst_add]; linarith [hconst w hw]) (by simp)
  exact (hφ w (hball hw)).2.1.symm.trans (congrArg u hw')

end Floer

end TauCeti.Floer
