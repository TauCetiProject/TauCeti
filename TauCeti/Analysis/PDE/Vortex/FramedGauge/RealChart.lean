/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.EquationMap
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.FieldTopology
public import TauCeti.Analysis.PDE.Vortex.Gauge.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Real
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# The real chart of the framed vortex fields and the real vortex equation map

The continuous framed degree-`m` plane vortex fields of `A_m^s = x_m + H^s(ℂ; ℝ⁴)` form the
topological space `TauCeti.Vortex.SobolevFieldSpace f m s`, topologized by the four coordinates
of `x - x_m` in the complex Bessel-potential space `H^s(ℂ)`
(`TauCeti.Vortex.SobolevFieldSpace.subRef`). These coordinates are complexifications of real
functions, so they lie in the closed real subspace `BesselPotentialSpace.realSubmodule ℂ h` of
real elements of `H^s(ℂ)`, a real Hilbert space. This file shows that, for `s > 1`, the real
coordinates identify the field space with the real Hilbert space `(H^s_ℝ)⁴`, and that in these
coordinates the vortex equation is a real-analytic map between real Hilbert spaces.

**The real chart.** For `s > 1` every real element of `H^s(ℂ)` has a continuous representative
(`BesselPotentialSpace.continuousRep`), so real coordinates `u` define the continuous field
`continuousRepField u = (continuousRep (u j))ⱼ`, real-linear in `u`, and the field
`x_m + continuousRepField u` of `A_m^s` (`SobolevFieldSpace.ofRealSubRef`). This inverts the
real coordinates `SobolevFieldSpace.realSubRef`, and both maps are continuous, so they form a
homeomorphism `SobolevFieldSpace.realSubRefHomeomorph`. Above the threshold `s > n + 1`
every field of `A_m^s` is moreover a `Cⁿ` map (`SobolevFieldSpace.contDiff`), and the derivatives
of order at most `n` of `continuousRepField u` are bounded by a constant times `‖u‖`
(`exists_norm_iteratedFDeriv_continuousRepField_apply_le`). The section of a
field is the reference section `α_m` plus a continuous real-linear function of its real coordinates
with values in the bounded continuous functions (`SobolevFieldSpace.sectionBCF`), so it is
Lipschitz in the real coordinates, uniformly on the plane
(`SobolevFieldSpace.exists_forall_norm_sectionValue_sub_le_mul`). Likewise the whole field of real
coordinates is a continuous real-linear function of them, with values in the bounded continuous
functions (`continuousRepFieldBCF`) and, through its `L²` class, in `L²(ℂ; ℝ⁴)`
(`continuousRepFieldLp`), which determines the coordinates (`continuousRepFieldLp_injective`).

**The real equation map.** The vortex equation `∂bar_a α = 0`, `*iF_a = (1 - |α|²) / 8` is
realized on complexified coordinates by the analytic map
`TauCeti.Vortex.sobolevEquation f m hk : H^(k+1)(ℂ)⁴ → H^k(ℂ)³`, which may vanish at non-real
coordinates that correspond to no field. For an integer `k ≥ 2`, the space `A_m^(k+1)` lies above
the threshold for `C¹` fields, and this file shows:

* `sobolevEquation` maps real coordinates to real values
  (`sobolevEquation_mem_realSubmodule`), and so does the linearized equation
  `sobolevLinearizedEquation` at real coordinates (`sobolevLinearizedEquation_mem_realSubmodule`),
  because on real coordinates they compute the pointwise equation and its linearization at the
  `C¹` field they represent;
* their restrictions `realSobolevEquation f m hk : (H^(k+1)_ℝ)⁴ → (H^k_ℝ)³` and
  `realSobolevLinearizedEquation f m hk u` are a real-analytic map
  (`contDiff_realSobolevEquation`) and its derivative (`hasFDerivAt_realSobolevEquation`), so the
  linearized equation is real-analytic in `u` (`contDiff_realSobolevLinearizedEquation`);
* the zeros of `realSobolevEquation` in the real chart are exactly the vortices of `A_m^(k+1)`
  (`realSobolevEquation_realSubRef_eq_zero_iff`);
* the gauge-fixing row `sobolevGaugeAdjoint` also maps real coordinates to real values
  (`sobolevGaugeAdjoint_mem_realSubmodule`), with restriction
  `realSobolevGaugeAdjoint f m hk u : (H^(k+1)_ℝ)⁴ → H^k_ℝ`, real-analytic in `u`
  (`contDiff_realSobolevGaugeAdjoint`);
* at the real coordinates of a field `x`, the continuous representatives of the real gauge-fixing
  row and of the real linearized equation applied to `v` are `d₀*` and `d₁` at `x` of the field
  `continuousRepField v` of continuous representatives of `v`
  (`continuousRep_realSobolevGaugeAdjoint`, `continuousRep_realSobolevLinearizedEquation`).

Real-analyticity uses the bounded real-linear projection `BesselPotentialSpace.realPartCLM` of
`H^s(ℂ)` onto its real elements: the real map is this projection, applied coordinatewise
(`BesselPotentialSpace.realPartPi`), composed with the complexified map and the inclusion
`BesselPotentialSpace.coordInclusion` of real coordinates into complexified ones. The vortex
moduli space near a vortex is the zero set of this map in a slice of the gauge action, so these
are the nonlinear smoothness statements on which the implicit function theorem for the moduli space
rests. The Coulomb slice and the implicit
function theorem are in `TauCeti.Analysis.PDE.Vortex.FramedGauge.LocalModuli`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open BesselPotentialSpace MeasureTheory Module TemperedDistribution
open scoped BesselPotentialSpace ContDiff

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ} {s : ℝ}

/-! ### Fields from real coordinates -/

/-- **The field of real coordinates.** The field whose coordinates are the continuous
representatives (`BesselPotentialSpace.continuousRep`) of real coordinates `u ∈ (H^s_ℝ)⁴`, as a
real-linear map. For `s > 1` its coordinates agree almost everywhere with `u`
(`coeFn_inclusionLp_ae_eq_continuousRepField`), and `x_m + continuousRepField u` is the field of
`A_m^s` with real coordinates `u` (`SobolevFieldSpace.ofRealSubRef`). -/
def continuousRepField {h : 0 ≤ s} :
    (Fin 4 → realSubmodule ℂ h) →ₗ[ℝ] ℂ → EuclideanSpace ℝ (Fin 4) where
  toFun u z := WithLp.toLp 2 fun j ↦ continuousRep (u j) z
  map_add' u v := by
    funext z
    ext j
    simp
  map_smul' c u := by
    funext z
    ext j
    simp

@[simp]
theorem continuousRepField_apply {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) (z : ℂ)
    (j : Fin 4) : continuousRepField u z j = continuousRep (u j) z :=
  (rfl)

/-- For `s ≤ 1`, the field of real coordinates is `0`, because `continuousRep` is then the junk
value `0`. -/
theorem continuousRepField_eq_zero_of_le_one (hs : s ≤ 1) {h : 0 ≤ s}
    (u : Fin 4 → realSubmodule ℂ h) : continuousRepField u = 0 := by
  have hd : ¬(finrank ℝ ℂ : ℝ) < 2 * s := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  ext z j
  simp [continuousRep_eq_zero_of_not_lt hd]

/-- The field of real coordinates `u ∈ (H^s_ℝ)⁴` is continuous. -/
@[fun_prop]
theorem continuous_continuousRepField {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) :
    Continuous (continuousRepField u) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_continuousRep (u j))

/-- For `s > 1`, the coordinates of `continuousRepField u` are almost everywhere the `L²`
functions of the coordinates `u j`. -/
theorem coeFn_inclusionLp_ae_eq_continuousRepField (hs : 1 < s) {h : 0 ≤ s}
    (u : Fin 4 → realSubmodule ℂ h) (j : Fin 4) :
    ⇑(inclusionLp h (u j : H^{s}(ℂ))) =ᵐ[volume] fun z ↦ (continuousRepField u z j : ℂ) := by
  simpa only [continuousRepField_apply] using
    coeFn_inclusionLp_ae_eq_continuousRep (finrank_real_complex_lt_two_mul hs) (u j)

/-- Above the threshold `s > n + 1`, the continuous representatives of real `H^s` coordinates
form a `Cⁿ` field. -/
theorem contDiff_continuousRepField {n : ℕ} (hs : n + 1 < s) {h : 0 ≤ s}
    (u : Fin 4 → realSubmodule ℂ h) : ContDiff ℝ n (continuousRepField u) := by
  exact contDiff_piLp' (p := 2) fun j ↦ by
    simpa only [continuousRepField_apply] using
      contDiff_continuousRep (finrank_real_complex_add_two_mul_lt_two_mul hs) (u j)

/-- **The quantitative Sobolev embedding of real coordinates into `Cᵏ`.** Above the threshold
`s > k + 1` there is a constant `C` such that the derivatives of order at most `k` of every
coordinate of the field of continuous representatives of `u ∈ (H^s_ℝ)⁴` are bounded by
`C ‖u‖`. -/
theorem exists_norm_iteratedFDeriv_continuousRepField_apply_le {k : ℕ} (hs : k + 1 < s)
    {h : 0 ≤ s} :
    ∃ C, 0 ≤ C ∧ ∀ (u : Fin 4 → realSubmodule ℂ h) (i : Fin 4) (l : ℕ), l ≤ k → ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ continuousRepField u z i) z‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_continuousRep_le (h := h)
    (finrank_real_complex_add_two_mul_lt_two_mul hs)
  refine ⟨C, hC, fun u i l hl z ↦ ?_⟩
  simp only [continuousRepField_apply]
  exact (hbound (u i) l hl z).trans (by gcongr; exact norm_le_pi_norm u i)

/-- For `s > 1`, real coordinates are determined by their field of continuous representatives. -/
theorem continuousRepField_injective (hs : 1 < s) {h : 0 ≤ s} :
    Function.Injective (continuousRepField (h := h)) := by
  intro u v huv
  funext j
  refine continuousRep_injective (finrank_real_complex_lt_two_mul hs) (funext fun z ↦ ?_)
  simpa only [continuousRepField_apply] using congrArg (fun w ↦ w z j) huv

private theorem natCast_one_add_one_lt (hk : 2 ≤ k) : ((1 : ℕ) : ℝ) + 1 < k + 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith

private theorem one_lt_natCast_add_one (hk : 2 ≤ k) : 1 < (k : ℝ) + 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private theorem finrank_real_complex_lt_two_mul_natCast (hk : 2 ≤ k) :
    (finrank ℝ ℂ : ℝ) < 2 * k :=
  finrank_real_complex_lt_two_mul ((Nat.one_lt_cast (α := ℝ)).2 hk)

/-- The field of real coordinates `u ∈ (H^s_ℝ)⁴` lies in `H^s`. -/
theorem continuousRepField_mem_sobolevFields {h : 0 ≤ s}
    (u : Fin 4 → realSubmodule ℂ h) : continuousRepField u ∈ sobolevFields s :=
  mem_sobolevFields.2 fun j ↦
    continuousRep_mem_realSobolevFunctions (u j)

section Bounded

open BoundedContinuousFunction Complex
open scoped BoundedContinuousFunction

variable {h : 0 ≤ s}

/-- The field of real coordinates `u ∈ (H^s_ℝ)⁴`, `s > 1`, as a bounded continuous function,
real-linear and continuous in `u` (`continuousRepFieldBCF_apply`). -/
def continuousRepFieldBCF (hs : 1 < s) :
    (Fin 4 → realSubmodule ℂ h) →L[ℝ] ℂ →ᵇ EuclideanSpace ℝ (Fin 4) :=
  ∑ j : Fin 4, ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single j (1 : ℝ))).compLeftContinuousBounded ℂ).comp
    ((reCLM.compLeftContinuousBounded ℂ).comp
      ((((toBCF (finrank_real_complex_lt_two_mul hs)).restrictScalars ℝ).comp
        (realSubmodule ℂ h).subtypeL).comp (ContinuousLinearMap.proj j)))

/-- `continuousRepFieldBCF hs u` is the field of continuous representatives of `u`. -/
@[simp]
theorem continuousRepFieldBCF_apply (hs : 1 < s) (u : Fin 4 → realSubmodule ℂ h) (z : ℂ) :
    continuousRepFieldBCF hs u z = continuousRepField u z := by
  ext j
  simp [continuousRepFieldBCF, toZeroAtInfty_coe_apply_eq_continuousRep, Pi.single_apply]

/-- The `L²` class of the field of real coordinates `u ∈ (H^s_ℝ)⁴`, real-linear and continuous in
`u`; for `s > 1` it is the class of `continuousRepField u` (`coeFn_continuousRepFieldLp`). -/
def continuousRepFieldLp (h : 0 ≤ s) :
    (Fin 4 → realSubmodule ℂ h) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 ↦ Lp ℝ 2 (volume : Measure ℂ)).symm.trans
      (Lp.piLpEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ) volume).symm.toContinuousLinearEquiv :
    (Fin 4 → Lp ℝ 2 (volume : Measure ℂ)) →L[ℝ] _).comp
    (ContinuousLinearMap.pi fun j ↦ (reCLM.compLpL 2 volume).comp
      ((((inclusionLp h).restrictScalars ℝ).comp (realSubmodule ℂ h).subtypeL).comp
        (ContinuousLinearMap.proj j)))

/-- The `j`-th coordinate of `continuousRepFieldLp h u` is the `L²` class of the real part of
`u j`. -/
@[simp]
theorem piLpEquiv_continuousRepFieldLp_apply (u : Fin 4 → realSubmodule ℂ h) (j : Fin 4) :
    Lp.piLpEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ) volume (continuousRepFieldLp h u) j =
      reCLM.compLpL 2 volume (inclusionLp h (u j : H^{s}(ℂ))) := by
  simp [continuousRepFieldLp]

/-- For `s > 1`, the `L²` class `continuousRepFieldLp h u` is represented by the field of
continuous representatives of `u`. -/
theorem coeFn_continuousRepFieldLp (hs : 1 < s) (u : Fin 4 → realSubmodule ℂ h) :
    continuousRepFieldLp h u =ᵐ[volume] continuousRepField u := by
  filter_upwards [ae_all_iff.2 fun j ↦ Lp.coeFn_piLpEquiv_apply (𝕜 := ℝ)
      (continuousRepFieldLp h u) j,
    ae_all_iff.2 fun j ↦ (reCLM.coeFn_compLpL (μ := volume) (p := 2)
      (inclusionLp h (u j : H^{s}(ℂ)))).and (coeFn_inclusionLp_ae_eq_continuousRepField hs u j)]
    with z h₁ h₂
  ext j
  simp [← h₁ j, (h₂ j).1, (h₂ j).2]

/-- Real coordinates are determined by the `L²` class of their field of continuous
representatives: `continuousRepFieldLp h` is injective, so the `L²` pairing it induces on
`(H^s_ℝ)⁴` is an inner product. -/
theorem continuousRepFieldLp_injective : Function.Injective (continuousRepFieldLp h) := by
  intro u v huv
  funext j
  have hj : reCLM.compLpL 2 volume (inclusionLp h (u j : H^{s}(ℂ))) =
      reCLM.compLpL 2 volume (inclusionLp h (v j : H^{s}(ℂ))) := by
    simpa only [piLpEquiv_continuousRepFieldLp_apply] using
      congrArg (fun F ↦ Lp.piLpEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ) volume F j) huv
  have h₁ := reCLM.coeFn_compLpL (p := 2) (μ := volume) (inclusionLp h (u j : H^{s}(ℂ)))
  rw [hj] at h₁
  refine Subtype.ext (ext_of_ae_eq_inclusionLp h ?_)
  filter_upwards [h₁, reCLM.coeFn_compLpL (p := 2) (μ := volume) (inclusionLp h (v j : H^{s}(ℂ))),
    (mem_realSubmodule_iff h).1 (u j).property, (mem_realSubmodule_iff h).1 (v j).property]
    with z h₁ h₂ hu hv
  exact Complex.ext (by simpa using h₁.symm.trans h₂) (hu.trans hv.symm)

end Bounded

namespace SobolevFieldSpace

/-! ### The real chart -/

/-- The coordinates of `x - x_m` in `H^s(ℂ)` are real. -/
theorem subRef_mem_realSubmodule (h : 0 ≤ s) (x : SobolevFieldSpace f m s) (j : Fin 4) :
    subRef x j ∈ realSubmodule ℂ h := by
  rw [mem_realSubmodule_iff]
  filter_upwards [coeFn_inclusionLp_subRef h x j] with z hz
  rw [hz, Complex.ofReal_im]

/-- **The real coordinates of a field** `x` of `A_m^s`, `s ≥ 0`: the coordinates of `x - x_m` as
real elements of `H^s(ℂ)`. -/
def realSubRef (h : 0 ≤ s) (x : SobolevFieldSpace f m s) (j : Fin 4) : realSubmodule ℂ h :=
  ⟨subRef x j, subRef_mem_realSubmodule h x j⟩

@[simp]
theorem coe_realSubRef (h : 0 ≤ s) (x : SobolevFieldSpace f m s) (j : Fin 4) :
    (realSubRef h x j : H^{s}(ℂ)) = subRef x j :=
  (rfl)

/-- The real coordinates of a field are the real parts of its coordinates in `H^s(ℂ)⁴`. -/
theorem realSubRef_eq_realPartCLM_subRef (h : 0 ≤ s) (x : SobolevFieldSpace f m s) :
    x.realSubRef h = fun j ↦ realPartCLM ℂ h (subRef x j) :=
  funext fun j ↦ by rw [← coe_realSubRef h, realPartCLM_coe]

/-- The real coordinates of a field depend continuously on the field. -/
theorem continuous_realSubRef (h : 0 ≤ s) : Continuous (realSubRef (f := f) (m := m) h) :=
  continuous_pi fun j ↦ ((continuous_apply j).comp continuous_subRef).subtype_mk _

/-- **The real coordinates for two expressions of the same order** `s = s'` correspond under
`BesselPotentialSpace.realSubmoduleCongr`. -/
theorem realSubRef_congrOrder {s' : ℝ} (hss' : s = s') (h : 0 ≤ s) (h' : 0 ≤ s')
    (x : SobolevFieldSpace f m s) (j : Fin 4) :
    realSubRef h' (congrOrder hss' x) j = realSubmoduleCongr ℂ hss' h h' (realSubRef h x j) := by
  subst hss'
  have hx : congrOrder rfl x = x := by ext z i; simp
  ext1
  rw [coe_realSubmoduleCongr, inclusion_self, hx]

/-- The `L²` function of a real coordinate of `x` is the complexification of the coordinate of
`x - x_m`. -/
theorem coeFn_inclusionLp_realSubRef (h : 0 ≤ s) (x : SobolevFieldSpace f m s) (j : Fin 4) :
    ⇑(inclusionLp h (realSubRef h x j : H^{s}(ℂ))) =ᵐ[volume]
      fun z ↦ ((x z j - referenceField f m z j : ℝ) : ℂ) := by
  rw [coe_realSubRef]
  exact coeFn_inclusionLp_subRef h x j

/-- **The field with real coordinates `u`**: the continuous field `x_m + (continuousRep (u j))ⱼ`
of `A_m^s`. For `s > 1` its real coordinates are `u` (`realSubRef_ofRealSubRef`); for `s ≤ 1` it is
the reference field `x_m` (`coe_ofRealSubRef_of_le_one`), because `continuousRep` is then the junk
value `0`. -/
def ofRealSubRef {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) :
    SobolevFieldSpace f m s where
  toFun := referenceField f m + continuousRepField u
  mem_framedFieldSpace' := by
    rw [TauCeti.Vortex.mem_framedFieldSpace, add_sub_cancel_left]
    exact continuousRepField_mem_sobolevFields u
  continuous' := (contDiff_referenceField f m).continuous.add (continuous_continuousRepField u)

/-- The field with real coordinates `u` is `x_m` plus the field of continuous representatives of
`u`. -/
theorem coe_ofRealSubRef {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) :
    ⇑(ofRealSubRef (f := f) (m := m) u) = referenceField f m + continuousRepField u :=
  (rfl)

/-- For `s ≤ 1`, the field `ofRealSubRef u` is the reference field `x_m` for every `u`. -/
theorem coe_ofRealSubRef_of_le_one (hs : s ≤ 1) {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) :
    ⇑(ofRealSubRef (f := f) (m := m) u) = referenceField f m := by
  rw [coe_ofRealSubRef, continuousRepField_eq_zero_of_le_one hs, add_zero]

/-- The `j`-th coordinate of `ofRealSubRef u` at `z` is `x_m(z)ⱼ` plus the continuous
representative of `u j` at `z`. -/
@[simp]
theorem ofRealSubRef_apply {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) (z : ℂ)
    (j : Fin 4) :
    ofRealSubRef (f := f) (m := m) u z j = referenceField f m z j + continuousRep (u j) z :=
  (rfl)

@[simp]
theorem realSubRef_ofRealSubRef (hs : 1 < s) {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) :
    realSubRef h (ofRealSubRef (f := f) (m := m) u) = u := by
  funext j
  refine Subtype.ext ?_
  rw [coe_realSubRef, subRef_eq_toBesselPotentialSpace _ j (memSobolev_inclusionLp h _) ?_,
    toBesselPotentialSpace_memSobolev_inclusionLp]
  filter_upwards [coeFn_inclusionLp_ae_eq_continuousRepField hs u j] with z hz
  rw [hz, ofRealSubRef_apply, add_sub_cancel_left, continuousRepField_apply]

@[simp]
theorem ofRealSubRef_realSubRef (hs : 1 < s) {h : 0 ≤ s} (x : SobolevFieldSpace f m s) :
    ofRealSubRef (realSubRef h x) = x :=
  subRef_injective h <| funext fun j ↦ by
    rw [← coe_realSubRef h, realSubRef_ofRealSubRef hs, coe_realSubRef]

/-- The complexified coordinates of the field with real coordinates `u` are the coordinates `u`
included into `H^s(ℂ)⁴`. -/
@[simp]
theorem subRef_ofRealSubRef (hs : 1 < s) {h : 0 ≤ s} (u : Fin 4 → realSubmodule ℂ h) :
    subRef (ofRealSubRef (f := f) (m := m) u) = coordInclusion ℂ h u :=
  funext fun j ↦ by rw [← coe_realSubRef h, realSubRef_ofRealSubRef hs, coordInclusion_apply]

/-- The field of real coordinates of a field `x` of `A_m^s`, `s > 1`, is `x - x_m`. -/
theorem continuousRepField_realSubRef (hs : 1 < s) {h : 0 ≤ s} (x : SobolevFieldSpace f m s) :
    continuousRepField (realSubRef h x) = ⇑x - referenceField f m := by
  conv_rhs => rw [← ofRealSubRef_realSubRef hs (h := h) x, coe_ofRealSubRef]
  exact (add_sub_cancel_left _ _).symm

/-- The field with real coordinates `u` depends continuously on `u`. -/
@[fun_prop]
theorem continuous_ofRealSubRef {h : 0 ≤ s} :
    Continuous (ofRealSubRef (f := f) (m := m) (h := h)) := by
  rcases le_or_gt s 1 with hs | hs
  · exact continuous_of_const fun u v ↦ by
      ext1
      rw [coe_ofRealSubRef_of_le_one hs, coe_ofRealSubRef_of_le_one hs]
  refine (isEmbedding_subRef h).continuous_iff.2 ?_
  simp_rw [Function.comp_def, subRef_ofRealSubRef hs]
  exact (coordInclusion ℂ h).continuous

/-- **The real chart of `A_m^s`**, `s > 1`: the real coordinates of `x - x_m` identify the
continuous fields of `A_m^s` with the real Hilbert space `(H^s_ℝ)⁴`, as topological spaces. -/
def realSubRefHomeomorph (hs : 1 < s) {h : 0 ≤ s} :
    SobolevFieldSpace f m s ≃ₜ (Fin 4 → realSubmodule ℂ h) where
  toFun := realSubRef h
  invFun := ofRealSubRef
  left_inv := ofRealSubRef_realSubRef hs
  right_inv := realSubRef_ofRealSubRef hs
  continuous_toFun := continuous_realSubRef h
  continuous_invFun := continuous_ofRealSubRef

@[simp]
theorem coe_realSubRefHomeomorph (hs : 1 < s) {h : 0 ≤ s} :
    ⇑(realSubRefHomeomorph (f := f) (m := m) hs (h := h)) = realSubRef h :=
  (rfl)

@[simp]
theorem coe_realSubRefHomeomorph_symm (hs : 1 < s) {h : 0 ≤ s} :
    ⇑(realSubRefHomeomorph (f := f) (m := m) hs (h := h)).symm = ofRealSubRef :=
  (rfl)

/-- **Fields of `A_m^s` are `Cⁿ` above the threshold** `s > n + 1`. -/
theorem contDiff {n : ℕ} (hs : n + 1 < s) (x : SobolevFieldSpace f m s) : ContDiff ℝ n x :=
  contDiff_of_mem_framedFieldSpace hs x.continuous x.mem_framedFieldSpace

/-! ### The section in the real chart -/

section Section

open BoundedContinuousFunction Complex

variable {h : 0 ≤ s}

/-- The section of the field of real coordinates `u ∈ (H^s_ℝ)⁴`, `s > 1`, as a bounded continuous
function, real-linear and continuous in `u` (`sectionCLM_apply`). -/
def sectionCLM (hs : 1 < s) : (Fin 4 → realSubmodule ℂ h) →L[ℝ] ℂ →ᵇ ℂ :=
  -- The section `2 (p + i q)` of a field value, as a real-linear map.
  let S : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ := (2 : ℂ) •
    ((EuclideanSpace.proj 2).smulRight (1 : ℂ) + (EuclideanSpace.proj 3).smulRight I)
  (S.compLeftContinuousBounded ℂ).comp (continuousRepFieldBCF hs)

/-- `sectionCLM hs u` is the section of the field of continuous representatives of `u`. -/
@[simp]
theorem sectionCLM_apply (hs : 1 < s) (u : Fin 4 → realSubmodule ℂ h) (z : ℂ) :
    sectionCLM hs u z = sectionValue (continuousRepField u) z := by
  simp [sectionCLM, sectionValue_apply, mul_add]

/-- The reference section `α_m`, as a bounded continuous function. -/
def referenceSectionBCF (f : ContDiffBump (0 : ℝ)) (m : ℕ) : ℂ →ᵇ ℂ :=
  .ofNormedAddCommGroup (referenceSection f m) (contDiff_referenceSection f m).continuous 1
    (norm_referenceSection_le_one f m)

/-- `referenceSectionBCF f m` is the reference section `α_m`. -/
@[simp]
theorem coe_referenceSectionBCF (f : ContDiffBump (0 : ℝ)) (m : ℕ) :
    ⇑(referenceSectionBCF f m) = referenceSection f m :=
  (rfl)

/-- The section of the field of `A_m^s`, `s > 1`, with real coordinates `u ∈ (H^s_ℝ)⁴`, as a
bounded continuous function, smooth in `u` (`contDiff_sectionBCF`). -/
def sectionBCF (f : ContDiffBump (0 : ℝ)) (m : ℕ) (hs : 1 < s)
    (u : Fin 4 → realSubmodule ℂ h) : ℂ →ᵇ ℂ :=
  referenceSectionBCF f m + sectionCLM hs u

/-- The section is a smooth function of the real coordinates. -/
theorem contDiff_sectionBCF (hs : 1 < s) : ContDiff ℝ ∞ (sectionBCF (h := h) f m hs) :=
  contDiff_const.add (sectionCLM hs).contDiff

/-- `sectionBCF f m hs u` is `α_m` plus the section of the field of continuous representatives
of `u`. -/
theorem sectionBCF_apply (f : ContDiffBump (0 : ℝ)) (m : ℕ) (hs : 1 < s)
    (u : Fin 4 → realSubmodule ℂ h) (z : ℂ) :
    sectionBCF f m hs u z = referenceSection f m z + sectionValue (continuousRepField u) z := by
  rw [sectionBCF, add_apply, coe_referenceSectionBCF, sectionCLM_apply]

/-- `sectionBCF` of the real coordinates of a field of `A_m^s` is its section. -/
@[simp]
theorem coe_sectionBCF_realSubRef (hs : 1 < s) (x : SobolevFieldSpace f m s) :
    ⇑(sectionBCF f m hs (x.realSubRef h)) = sectionValue x := by
  funext z
  conv_rhs => rw [← ofRealSubRef_realSubRef hs (h := h) x]
  rw [sectionBCF_apply, coe_ofRealSubRef]
  simp only [← sectionValue_referenceField f m z, sectionValue_apply, Pi.add_apply,
    PiLp.add_apply]
  push_cast
  ring

/-- **The section is Lipschitz in the real coordinates.** For `s > 1` there is a constant `C ≥ 0`
such that, at every point, the sections of two continuous fields of `A_m^s` differ by at most `C`
times the distance of their real coordinates in `(H^s_ℝ)⁴`: the Sobolev embedding of `H^s(ℂ)` into
the bounded continuous functions. -/
theorem exists_forall_norm_sectionValue_sub_le_mul (hs : 1 < s) :
    ∃ C ≥ 0, ∀ (x y : SobolevFieldSpace f m s) (z : ℂ),
      ‖sectionValue x z - sectionValue y z‖ ≤ C * ‖x.realSubRef h - y.realSubRef h‖ := by
  refine ⟨‖sectionCLM (h := h) hs‖, by positivity, fun x y z ↦ ?_⟩
  have hxy : sectionBCF f m hs (x.realSubRef h) - sectionBCF f m hs (y.realSubRef h) =
      sectionCLM hs (x.realSubRef h - y.realSubRef h) := by
    simp only [sectionBCF, map_sub, add_sub_add_left_eq_sub]
  have hxz : sectionValue x z - sectionValue y z =
      sectionCLM hs (x.realSubRef h - y.realSubRef h) z := by
    rw [← hxy, ← coe_sectionBCF_realSubRef (h := h) hs x, ← coe_sectionBCF_realSubRef (h := h) hs y,
      FunLike.coe_sub, Pi.sub_apply]
  rw [hxz]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ z).trans ((sectionCLM hs).le_opNorm _)

end Section

end SobolevFieldSpace

/-! ### The real vortex equation map -/

/-- For `k ≥ 2`, the complexified vortex equation map sends real coordinates to real values: on
real coordinates `u` it computes the vortex defect of the `C¹` field they represent. -/
theorem sobolevEquation_mem_realSubmodule (hk : 2 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) (i : Fin 3) :
    sobolevEquation f m (one_le_two.trans hk) (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ))) i ∈
      realSubmodule ℂ k.cast_nonneg := by
  have hs := one_lt_natCast_add_one hk
  rw [mem_realSubmodule_iff]
  filter_upwards [coeFn_inclusionLp_sobolevEquation_ae_eq (f := f) (m := m)
    (one_le_two.trans hk) (coeFn_inclusionLp_ae_eq_continuousRepField hs u)
    (contDiff_continuousRepField (natCast_one_add_one_lt hk) u) i] with z hz
  rw [hz, Complex.ofReal_im]

/-- For `k ≥ 2`, at real coordinates `u` the complexified linearized vortex equation sends real
variations to real values: it computes the pointwise linearization at the `C¹` field `u`
represents. -/
theorem sobolevLinearizedEquation_mem_realSubmodule (hk : 2 ≤ k)
    (u v : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) (i : Fin 3) :
    sobolevLinearizedEquation f m (one_le_two.trans hk) (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ)))
      (fun a ↦ (v a : H^{(k : ℝ) + 1}(ℂ))) i ∈ realSubmodule ℂ k.cast_nonneg := by
  have hs := one_lt_natCast_add_one hk
  rw [mem_realSubmodule_iff]
  filter_upwards [coeFn_inclusionLp_sobolevLinearizedEquation_ae_eq (f := f) (m := m)
    (one_le_two.trans hk) (coeFn_inclusionLp_ae_eq_continuousRepField hs u)
    (coeFn_inclusionLp_ae_eq_continuousRepField hs v)
    (contDiff_continuousRepField (natCast_one_add_one_lt hk) v) i] with z hz
  rw [hz, Complex.ofReal_im]

variable (f m) in
/-- **The real vortex equation map.** For an integer `k ≥ 2`, the vortex equation in the real
chart of `A_m^(k+1)` centred at the reference field: the map `(H^(k+1)_ℝ)⁴ → (H^k_ℝ)³` sending
the real coordinates of `x - x_m` to the three components of the vortex defect of `x`
(`realSobolevEquation_realSubRef_eq_zero_iff`). It is the restriction of the complexified map
`sobolevEquation` to real coordinates (`coe_realSobolevEquation_apply`), and it is real-analytic
(`contDiff_realSobolevEquation`). -/
def realSobolevEquation (hk : 2 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) (i : Fin 3) :
    realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k) :=
  ⟨_, sobolevEquation_mem_realSubmodule (f := f) (m := m) hk u i⟩

@[simp]
theorem coe_realSobolevEquation_apply (hk : 2 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) (i : Fin 3) :
    (realSobolevEquation f m hk u i : H^{(k : ℝ)}(ℂ)) =
      sobolevEquation f m (one_le_two.trans hk) (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ))) i :=
  (rfl)

variable (f m) in
/-- **The real linearized vortex equation.** For an integer `k ≥ 2` and real coordinates `u` of a
field `x ∈ A_m^(k+1)`, the linearized vortex equation `d₁` at `x` as a bounded real-linear
operator `(H^(k+1)_ℝ)⁴ → (H^k_ℝ)³`: the restriction of `sobolevLinearizedEquation` to real
coordinates (`coe_realSobolevLinearizedEquation_apply`). It is the derivative of
`realSobolevEquation f m hk` at `u` (`hasFDerivAt_realSobolevEquation`). -/
def realSobolevLinearizedEquation (hk : 2 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) :
    (Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) →L[ℝ]
      (Fin 3 → realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k)) :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.proj i).comp
      (((sobolevLinearizedEquation f m (one_le_two.trans hk)
        (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ)))).restrictScalars ℝ).comp
        (coordInclusion ℂ _))).codRestrict
      (realSubmodule ℂ k.cast_nonneg) fun v ↦ by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.proj_apply, coe_coordInclusion] using
          sobolevLinearizedEquation_mem_realSubmodule (f := f) (m := m) hk u v i

@[simp]
theorem coe_realSobolevLinearizedEquation_apply (hk : 2 ≤ k)
    (u v : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) (i : Fin 3) :
    (realSobolevLinearizedEquation f m hk u v i : H^{(k : ℝ)}(ℂ)) =
      sobolevLinearizedEquation f m (one_le_two.trans hk) (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ)))
        (fun a ↦ (v a : H^{(k : ℝ) + 1}(ℂ))) i := by
  simp only [realSobolevLinearizedEquation, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply, coe_coordInclusion]

/-- For `k ≥ 2`, at real coordinates `u` the complexified gauge-fixing row sends real variations
to real values: it computes `d₀*` at the `C¹` field `u` represents. -/
theorem sobolevGaugeAdjoint_mem_realSubmodule (hk : 2 ≤ k)
    (u v : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) :
    sobolevGaugeAdjoint f m (one_le_two.trans hk) (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ)))
      (fun a ↦ (v a : H^{(k : ℝ) + 1}(ℂ))) ∈ realSubmodule ℂ k.cast_nonneg := by
  have hs := one_lt_natCast_add_one hk
  rw [mem_realSubmodule_iff]
  filter_upwards [coeFn_inclusionLp_sobolevGaugeAdjoint_ae_eq (f := f) (m := m)
    (one_le_two.trans hk) (coeFn_inclusionLp_ae_eq_continuousRepField hs u)
    (coeFn_inclusionLp_ae_eq_continuousRepField hs v)
    (contDiff_euclidean.1 (contDiff_continuousRepField (natCast_one_add_one_lt hk) v) 0)
    (contDiff_euclidean.1 (contDiff_continuousRepField (natCast_one_add_one_lt hk) v) 1)] with z hz
  rw [hz, Complex.ofReal_im]

variable (f m) in
/-- **The real gauge-fixing row.** For an integer `k ≥ 2` and real coordinates `u` of a field
`x ∈ A_m^(k+1)`, the formal adjoint `d₀*` of the infinitesimal gauge action at `x` as a bounded
real-linear operator `(H^(k+1)_ℝ)⁴ → H^k_ℝ`: the restriction of `sobolevGaugeAdjoint` to real
coordinates (`coe_realSobolevGaugeAdjoint_apply`). -/
def realSobolevGaugeAdjoint (hk : 2 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) :
    (Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) →L[ℝ]
      realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k) :=
  (((sobolevGaugeAdjoint f m (one_le_two.trans hk)
    (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ)))).restrictScalars ℝ).comp
      (coordInclusion ℂ _)).codRestrict
      (realSubmodule ℂ k.cast_nonneg) fun v ↦ by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          coe_coordInclusion] using sobolevGaugeAdjoint_mem_realSubmodule (f := f) (m := m) hk u v

@[simp]
theorem coe_realSobolevGaugeAdjoint_apply (hk : 2 ≤ k)
    (u v : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) :
    (realSobolevGaugeAdjoint f m hk u v : H^{(k : ℝ)}(ℂ)) =
      sobolevGaugeAdjoint f m (one_le_two.trans hk) (fun a ↦ (u a : H^{(k : ℝ) + 1}(ℂ)))
        (fun a ↦ (v a : H^{(k : ℝ) + 1}(ℂ))) := by
  simp only [realSobolevGaugeAdjoint, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', coe_coordInclusion]

/-- The `L²` functions of the real coordinates of `x` are almost everywhere the complexified
coordinates of the field `x - x_m`. -/
private theorem coeFn_inclusionLp_realSubRef_ae_eq_sub (h : 0 ≤ s) (x : SobolevFieldSpace f m s)
    (a : Fin 4) : ⇑(inclusionLp h (x.realSubRef h a : H^{s}(ℂ))) =ᵐ[volume]
      fun z ↦ ((⇑x - referenceField f m) z a : ℂ) :=
  (SobolevFieldSpace.coeFn_inclusionLp_realSubRef h x a).trans (.of_forall fun z ↦ by simp)

/-- **The real gauge-fixing row computes `d₀*`.** At the real coordinates of a field `x` of
`A_m^(k+1)`, `k ≥ 2`, the continuous representative of the real gauge-fixing row applied to `v` is
`d₀*` at `x` of the field of real coordinates `v`. -/
theorem continuousRep_realSobolevGaugeAdjoint (hk : 2 ≤ k)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1))
    (v : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) :
    continuousRep (realSobolevGaugeAdjoint f m hk (x.realSubRef _) v) =
      gaugeAdjoint x (continuousRepField v) := by
  have hv := contDiff_continuousRepField (natCast_one_add_one_lt hk) v
  refine continuousRep_eq_of_ae_eq
    (finrank_real_complex_lt_two_mul_natCast hk)
    (continuous_gaugeAdjoint x.continuous hv) ?_
  rw [coe_realSobolevGaugeAdjoint_apply]
  simpa only [add_sub_cancel] using coeFn_inclusionLp_sobolevGaugeAdjoint_ae_eq (f := f) (m := m)
    (y := ⇑x - referenceField f m) (one_le_two.trans hk)
    (coeFn_inclusionLp_realSubRef_ae_eq_sub _ x)
    (coeFn_inclusionLp_ae_eq_continuousRepField (one_lt_natCast_add_one hk) v)
    (contDiff_euclidean.1 hv 0) (contDiff_euclidean.1 hv 1)

/-- **The real linearized equation computes `d₁`.** At the real coordinates of a field `x` of
`A_m^(k+1)`, `k ≥ 2`, the continuous representative of each row of the real linearized equation
applied to `v` is that row of `d₁` at `x` of the field of real coordinates `v`. -/
theorem continuousRep_realSobolevLinearizedEquation (hk : 2 ≤ k)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1))
    (v : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) (i : Fin 3) :
    continuousRep (realSobolevLinearizedEquation f m hk (x.realSubRef _) v i) =
      fun z ↦ linearizedEquation x (continuousRepField v) z i := by
  have hv := contDiff_continuousRepField (natCast_one_add_one_lt hk) v
  have hc : Continuous fun z ↦ linearizedEquation x (continuousRepField v) z i := by
    have h (j : Fin 4) : Continuous fun z ↦ gaugeFixedOperator x (continuousRepField v) z j :=
      (EuclideanSpace.proj j).continuous.comp (continuous_gaugeFixedOperator x.continuous hv)
    simpa only [gaugeFixedOperator_apply_succ] using h i.succ
  refine continuousRep_eq_of_ae_eq
    (finrank_real_complex_lt_two_mul_natCast hk) hc ?_
  rw [coe_realSobolevLinearizedEquation_apply]
  simpa only [add_sub_cancel] using coeFn_inclusionLp_sobolevLinearizedEquation_ae_eq
    (f := f) (m := m) (y := ⇑x - referenceField f m) (one_le_two.trans hk)
    (coeFn_inclusionLp_realSubRef_ae_eq_sub _ x)
    (coeFn_inclusionLp_ae_eq_continuousRepField (one_lt_natCast_add_one hk) v) hv i

/-- The real equation map is the real part of the complexified map on real coordinates. -/
private theorem realSobolevEquation_eq_comp (hk : 2 ≤ k) :
    realSobolevEquation f m hk = realPartPi ℂ k.cast_nonneg ∘
      sobolevEquation f m (one_le_two.trans hk) ∘ coordInclusion ℂ _ := by
  funext u i
  rw [Function.comp_apply, Function.comp_apply, realPartPi_apply,
    coe_coordInclusion, ← coe_realSobolevEquation_apply hk, realPartCLM_coe]

/-- **The real vortex equation map is real-analytic.** -/
theorem contDiff_realSobolevEquation (hk : 2 ≤ k) :
    ContDiff ℝ ω (realSobolevEquation f m hk) := by
  rw [realSobolevEquation_eq_comp]
  exact (realPartPi ℂ _).contDiff.comp
    (((contDiff_sobolevEquation (one_le_two.trans hk)).restrict_scalars ℝ).comp
      (coordInclusion ℂ _).contDiff)

/-- **The derivative of the real vortex equation map** at real coordinates `u` is the real
linearized equation `realSobolevLinearizedEquation f m hk u`. -/
theorem hasFDerivAt_realSobolevEquation (hk : 2 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) :
    HasFDerivAt (realSobolevEquation f m hk) (realSobolevLinearizedEquation f m hk u) u := by
  have hD := (realPartPi ℂ k.cast_nonneg).hasFDerivAt.comp u
    (((hasFDerivAt_sobolevEquation (f := f) (m := m) (one_le_two.trans hk)
      (coordInclusion ℂ _ u)).restrictScalars ℝ).comp u (coordInclusion ℂ _).hasFDerivAt)
  rw [← realSobolevEquation_eq_comp hk] at hD
  convert hD using 1
  ext v i : 2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    realPartPi_apply, coe_coordInclusion]
  rw [← coe_realSobolevLinearizedEquation_apply hk, realPartCLM_coe]

/-- **The real linearized equation depends analytically on the field.** For `k ≥ 2`, as a map from
the real coordinates `u ∈ (H^(k+1)_ℝ)⁴` of `x_m + u` to the bounded operators
`(H^(k+1)_ℝ)⁴ → (H^k_ℝ)³`, `realSobolevLinearizedEquation f m hk` is real-analytic: it is the
derivative of the real-analytic map `realSobolevEquation f m hk`. -/
theorem contDiff_realSobolevLinearizedEquation (hk : 2 ≤ k) :
    ContDiff ℝ ω (realSobolevLinearizedEquation f m hk) := by
  have h : realSobolevLinearizedEquation f m hk = fderiv ℝ (realSobolevEquation f m hk) :=
    funext fun u ↦ (hasFDerivAt_realSobolevEquation hk u).fderiv.symm
  rw [h]
  exact (contDiff_realSobolevEquation hk).fderiv_right le_rfl

/-- **The zeros of the real vortex equation map are the vortices.** For `k ≥ 2`, a continuous
field `x` of `A_m^(k+1)` solves the vortex equation exactly when its real coordinates are a zero
of `realSobolevEquation f m hk`. -/
theorem realSobolevEquation_realSubRef_eq_zero_iff (hk : 2 ≤ k)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) :
    realSobolevEquation f m hk (x.realSubRef _) = 0 ↔ equation x = 0 := by
  have hx : ContDiff ℝ 1 x := x.contDiff (natCast_one_add_one_lt hk)
  rw [← sobolevEquation_eq_zero_iff (f := f) (m := m) (one_le_two.trans hk)
    (fun a ↦ SobolevFieldSpace.coeFn_inclusionLp_realSubRef _ x a) hx]
  constructor
  · intro h0
    funext i
    simpa using congrArg (fun v ↦ (v i : H^{(k : ℝ)}(ℂ))) h0
  · intro h0
    funext i
    exact Subtype.ext (by simpa using congrFun h0 i)

/-- **The real gauge-fixing row depends analytically on the field.** For `k ≥ 2`, as a map from
the real coordinates `u ∈ (H^(k+1)_ℝ)⁴` of `x_m + u` to the bounded operators
`(H^(k+1)_ℝ)⁴ → H^k_ℝ`, `realSobolevGaugeAdjoint f m hk` is real-analytic. -/
theorem contDiff_realSobolevGaugeAdjoint (hk : 2 ≤ k) :
    ContDiff ℝ ω (realSobolevGaugeAdjoint f m hk) := by
  -- On real coordinates, the real gauge-fixing row is the real part of the complexified one.
  have h : realSobolevGaugeAdjoint f m hk = fun u ↦ (realPartCLM ℂ k.cast_nonneg).comp
      (((sobolevGaugeAdjoint f m (one_le_two.trans hk) (coordInclusion ℂ _ u)).restrictScalars
        ℝ).comp (coordInclusion ℂ _)) := by
    ext u v : 2
    rw [← realPartCLM_coe (realSobolevGaugeAdjoint f m hk u v), coe_realSobolevGaugeAdjoint_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      coe_coordInclusion]
  have hG : ContDiff ℝ ω fun y : Fin 4 → H^{(k : ℝ) + 1}(ℂ) ↦
      (sobolevGaugeAdjoint f m (one_le_two.trans hk) y).restrictScalars ℝ := by
    have h' := (ContinuousLinearMap.restrictScalarsL ℂ (Fin 4 → H^{(k : ℝ) + 1}(ℂ))
      H^{(k : ℝ)}(ℂ) ℝ ℝ).contDiff.comp
        ((contDiff_sobolevGaugeAdjoint (f := f) (m := m) (one_le_two.trans hk)).restrict_scalars ℝ)
    rwa [ContinuousLinearMap.coe_restrict_scalarsL'] at h'
  rw [h]
  exact contDiff_const.clm_comp ((hG.comp (coordInclusion ℂ _).contDiff).clm_comp contDiff_const)

end TauCeti.Vortex
