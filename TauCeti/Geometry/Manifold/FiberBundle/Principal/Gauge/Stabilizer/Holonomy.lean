/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Family
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# The stabilizer of a connection is the centralizer of its holonomy

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a connected
finite-dimensional base without boundary, and fix a point `x₀` of the total space over `b₀`. The
stabilizer of `A` in the gauge group (`TauCeti.PrincipalBundle.gaugeStabilizer A`) embeds in `G`
by evaluation at `x₀` (`TauCeti.PrincipalBundle.evalGaugeStabilizer`,
`TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`), and its values commute
with every holonomy `hol_(x₀)(γ)` of `A` along a `C²` loop `γ` at `b₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`). This file
proves the converse: every element of `G` commuting with all these holonomies is the value at `x₀`
of a gauge transformation fixing `A`. So the image of the stabilizer under evaluation at `x₀` is
exactly the centralizer of the set of holonomies based at `x₀`
(`TauCeti.PrincipalBundle.holonomySet`,
`TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`), and evaluation is an
isomorphism of the stabilizer onto that centralizer
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`).

**The gauge transformation.** Let `g` centralize the holonomies at `x₀`. For a point `y` of the
total space, transport `x₀` along a smooth path from `b₀` to the base point of `y`, resting at its
endpoints, to a point `z` over the base point of `y`, write `y = z · k` and put
`u(y) = k⁻¹ g k`. Two paths give transports differing by the holonomy of the loop that runs out
along the first and back along the second (`TauCeti.curveConcat`,
`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_curveConcat`), which commutes with `g`,
so `u(y)` does not depend on the path. Then `u(y · h) = h⁻¹ u(y) h`, and `u` is invariant under
parallel transport along every `C²` path. Near any point `y₀`, transporting `y₀` along smooth
paths gives a local section `σ` which is smooth at the base point of `y₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`), on
which `u` is constant; writing `y = σ(π y) · h(y)` with `h` smooth, `u(y) = h(y)⁻¹ u(y₀) h(y)` is
smooth. Finally `u` is constant along horizontal lifts, whose velocities exhaust the horizontal
vectors, so its derivative vanishes on horizontal vectors and `u` fixes `A`
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeStabilizer_iff_forall_mfderiv_apply_eq_zero`).

## Main definitions

* `TauCeti.PrincipalBundle.holonomySet A x₀`: the set of holonomies of `A` along `C²` loops,
  based at `x₀`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`: the values at `x₀` of the
  gauge transformations fixing `A` are exactly the elements of `G` commuting with every holonomy of
  `A` based at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`: evaluation at `x₀`
  is an isomorphism of the stabilizer of `A` onto that centralizer.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the stabilizer of a
  connection as the centralizer of its holonomy).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §7 (parallel sections and the centralizer of the holonomy group).
-/

public section

noncomputable section

open Bundle Function Manifold Metric MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The set of **based holonomies** of `A` at a point `x₀` of the total space: the holonomies
`hol_(x₀)(γ)` (`TauCeti.PrincipalBundle.holonomy`) of `A` along the `C²` loops `γ` of the base at
the base point of `x₀`, from any time `s` to any time `t` with `γ t = γ s`. Only the set is defined
here; no group structure on it is claimed. -/
def holonomySet (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) : Set G :=
  {h | ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ γ s = proj G P x₀ ∧
      γ t = γ s ∧ holonomy A γ s t x₀ = h}

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- An element of `G` is a based holonomy of `A` at `x₀` when it is the holonomy based at `x₀` of
a `C²` loop at the base point of `x₀`. -/
@[simp]
theorem mem_holonomySet {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x₀ : ManifoldTotalSpace G P} {h : G} :
    h ∈ holonomySet A x₀ ↔ ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧
      γ s = proj G P x₀ ∧ γ t = γ s ∧ holonomy A γ s t x₀ = h :=
  Iff.rfl

namespace IsConnectionForm

/-! ### The gauge function of an element centralizing the holonomy -/

section Extension

variable [PreconnectedSpace B]

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) in
/-- The candidate gauge function of `g`: at `y`, the conjugate `k⁻¹ g k`, where `y = z · k` and
`z` is the transport of `x₀` along a chosen smooth path from the base point of `x₀` to that of
`y`. -/
private def extendGauge (x₀ : ManifoldTotalSpace G P) (g : G) (y : ManifoldTotalSpace G P) : G :=
  let γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose
  let fc := ManifoldTotalSpace.fiberCoord G P (proj G P y)
  ((fc (horizontalLift A γ 0 x₀ 1))⁻¹ * fc y)⁻¹ * g * ((fc (horizontalLift A γ 0 x₀ 1))⁻¹ * fc y)

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}
  {g : G}

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The chosen path from the base point of `x₀` to that of `y`, its rests and its transport. -/
private theorem extendGauge_spec (y : ManifoldTotalSpace G P) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ (∀ t ≤ 0, γ t = proj G P x₀) ∧
      (∀ t, 1 ≤ t → γ t = proj G P y) ∧ ∃ k : G,
        k = (ManifoldTotalSpace.fiberCoord G P (proj G P y) (horizontalLift A γ 0 x₀ 1))⁻¹ *
          ManifoldTotalSpace.fiberCoord G P (proj G P y) y ∧
        extendGauge A x₀ g y = k⁻¹ * g * k :=
  have h := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose_spec
  ⟨_, h.1, h.2.1, h.2.2, _, rfl, rfl⟩

/-- **The value of the gauge function does not depend on the path.** If `y = z · k`, where `z` is
the transport of `x₀` along any `C²` path from the base point of `x₀` to that of `y` resting at its
endpoints, then the gauge function of `g` takes the value `k⁻¹ g k` at `y`. -/
private theorem extendGauge_eq (hA : IsConnectionForm A)
    (hg : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
      Commute (holonomy A γ s t x₀) g)
    {y : ManifoldTotalSpace G P} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (h₀ : ∀ t ≤ 0, γ t = proj G P x₀) (h₁ : ∀ t, 1 ≤ t → γ t = proj G P y) {k : G}
    (hk : op k • horizontalLift A γ 0 x₀ 1 = y) :
    extendGauge A x₀ g y = k⁻¹ * g * k := by
  obtain ⟨γ', hγ'i, h'₀, h'₁, k', hk'def, hdef⟩ := extendGauge_spec (A := A) (x₀ := x₀) (g := g) y
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ' := hγ'i.of_le (by norm_cast)
  have hx₀γ : proj G P x₀ = γ 0 := (h₀ 0 le_rfl).symm
  have hx₀γ' : proj G P x₀ = γ' 0 := (h'₀ 0 le_rfl).symm
  set z := horizontalLift A γ 0 x₀ 1 with hzdef
  set z' := horizontalLift A γ' 0 x₀ 1 with hz'def
  have hz : proj G P z = γ' 1 := by
    rw [hA.proj_horizontalLift hγ hx₀γ, h₁ 1 le_rfl, h'₁ 1 le_rfl]
  have hz' : proj G P z' = γ' 1 := hA.proj_horizontalLift hγ' hx₀γ' 1
  have hk' : op k' • z' = y := by
    rw [hk'def]
    exact op_inv_fiberCoord_mul_fiberCoord_smul (hz'.trans (h'₁ 1 le_rfl))
      (by rw [hz', h'₁ 1 le_rfl]; exact mem_baseSet_trivializationAt G P _)
  -- The loop `δ` runs out along `γ` and back along `γ'`.
  set rev : ℝ → B := fun t ↦ γ' (1 - t)
  have hrev : ContMDiff 𝓘(ℝ, ℝ) IB 2 rev :=
    hγ'.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 2 fun t : ℝ ↦ 1 - t))
  have hrev₀ : ∀ t ≤ 0, rev t = proj G P y := fun t ht ↦ h'₁ _ (by linarith)
  set δ := curveConcat γ rev with hδdef
  have hδ : ContMDiff 𝓘(ℝ, ℝ) IB 2 δ := hγ.curveConcat hrev h₁ hrev₀
  have hδ0 : δ 0 = proj G P x₀ := by
    rw [hδdef, curveConcat_of_le (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_zero, hx₀γ]
  have hδ1 : δ 1 = δ 0 := by
    rw [hδ0, hδdef, curveConcat_of_lt (by norm_num : (2⁻¹ : ℝ) < 1)]
    exact h'₀ _ (by norm_num)
  set hol := holonomy A δ 0 1 x₀
  -- Transport around `δ` is `x₀ ↦ x₀ · hol`, and also `x₀ ↦ x₀ · k' k⁻¹`.
  have h1 : horizontalLift A δ 0 x₀ 1 = op hol • x₀ :=
    hA.horizontalLift_eq_op_holonomy_smul hδ hδ0.symm hδ1
  have h2 : horizontalLift A δ 0 x₀ 1 = horizontalLift A γ' 1 z 0 := by
    rw [hA.horizontalLift_curveConcat hγ hrev h₁ hrev₀ hx₀γ, ← hzdef]
    have hc := hA.horizontalLift_comp hγ' (φ := fun t ↦ 1 - t) (by fun_prop) (s := 0)
      (by rw [sub_zero]; exact hz)
    have h := congrFun hc 1
    simp only [comp_apply, sub_zero, sub_self] at h
    exact h
  have h3 : z = op (k' * k⁻¹) • z' := by
    rw [op_mul, mul_smul, hk', ← hk, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  have h4 : horizontalLift A γ' 1 z 0 = op (k' * k⁻¹) • x₀ := by
    rw [h3, hA.horizontalLift_op_smul hγ' hz', hz'def,
      hA.horizontalLift_horizontalLift hγ' hx₀γ' 1]
    dsimp only
    rw [hA.horizontalLift_self hγ' hx₀γ']
  have hhol : hol = k' * k⁻¹ := op_smul_eq_op_smul_iff.1 (h1.symm.trans (h2.trans h4))
  have hcomm := hg δ 0 1 hδ hδ0 hδ1
  rw [hdef, show k' = hol * k by rw [hhol, inv_mul_cancel_right]]
  calc (hol * k)⁻¹ * g * (hol * k) = k⁻¹ * (hol⁻¹ * (g * hol)) * k := by group
    _ = k⁻¹ * g * k := by rw [← hcomm.eq, inv_mul_cancel_left]

variable (hA : IsConnectionForm A)
  (hg : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
    Commute (holonomy A γ s t x₀) g)

include hA hg

omit hg in
/-- The value of the gauge function at `y` is a conjugate of `g` by an element `k` with
`y = z · k`, for the transport `z` of `x₀` along a chosen path. -/
private theorem exists_extendGauge_eq (y : ManifoldTotalSpace G P) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ (∀ t ≤ 0, γ t = proj G P x₀) ∧
      (∀ t, 1 ≤ t → γ t = proj G P y) ∧ ∃ k : G, op k • horizontalLift A γ 0 x₀ 1 = y ∧
        extendGauge A x₀ g y = k⁻¹ * g * k := by
  obtain ⟨γ, hγ, h₀, h₁, k, hkdef, hdef⟩ := extendGauge_spec (A := A) (x₀ := x₀) (g := g) y
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_cast)
  have hz : proj G P (horizontalLift A γ 0 x₀ 1) = proj G P y := by
    rw [hA.proj_horizontalLift hγ2 (h₀ 0 le_rfl).symm, h₁ 1 le_rfl]
  refine ⟨γ, hγ2, h₀, h₁, k, ?_, hdef⟩
  rw [hkdef]
  exact op_inv_fiberCoord_mul_fiberCoord_smul hz
    (by rw [hz]; exact mem_baseSet_trivializationAt G P _)

/-- **Equivariance of the gauge function**: `u (y · h) = h⁻¹ u(y) h`. -/
private theorem extendGauge_op_smul (y : ManifoldTotalSpace G P) (h : G) :
    extendGauge A x₀ g (op h • y) = h⁻¹ * extendGauge A x₀ g y * h := by
  obtain ⟨γ, hγ, h₀, h₁, k, hk, hy⟩ := exists_extendGauge_eq hA y
  rw [extendGauge_eq hA hg hγ h₀ (fun t ht ↦ by rw [h₁ t ht, ManifoldTotalSpace.proj_smul])
    (k := k * h) (by rw [op_mul, mul_smul, hk]), hy]
  group

/-- The gauge function is invariant under transport along a `C²` path from time `0` to time `1`
which rests at its endpoints. -/
private theorem extendGauge_horizontalLift_of_rest {y : ManifoldTotalSpace G P} {c : ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) (hc₀ : ∀ t ≤ 0, c t = proj G P y) {b : B}
    (hc₁ : ∀ t, 1 ≤ t → c t = b) :
    extendGauge A x₀ g (horizontalLift A c 0 y 1) = extendGauge A x₀ g y := by
  obtain ⟨γ, hγ, h₀, h₁, k, hk, hy⟩ := exists_extendGauge_eq hA y
  have hx₀γ : proj G P x₀ = γ 0 := (h₀ 0 le_rfl).symm
  have hz : proj G P (horizontalLift A γ 0 x₀ 1) = c 0 := by
    rw [hA.proj_horizontalLift hγ hx₀γ, h₁ 1 le_rfl, hc₀ 0 le_rfl]
  -- Concatenate the chosen path of `y` with `c`.
  have hlift : op k • horizontalLift A (curveConcat γ c) 0 x₀ 1 = horizontalLift A c 0 y 1 := by
    rw [hA.horizontalLift_curveConcat hγ hc h₁ hc₀ hx₀γ, ← hk,
      hA.horizontalLift_op_smul hc hz]
  rw [extendGauge_eq hA hg (hγ.curveConcat hc h₁ hc₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hlift, hy]
  · rw [curveConcat_of_le (by linarith : t ≤ 2⁻¹)]
    exact h₀ _ (by linarith)
  · rw [curveConcat_of_lt (by linarith : 2⁻¹ < t), hA.proj_horizontalLift hc (hc₀ 0 le_rfl).symm,
      hc₁ 1 le_rfl]
    exact hc₁ _ (by linarith)

/-- **The gauge function is invariant under parallel transport** along every `C²` path, between
any two times. -/
private theorem extendGauge_horizontalLift {y : ManifoldTotalSpace G P} {c : ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s : ℝ} (hy : proj G P y = c s) (t : ℝ) :
    extendGauge A x₀ g (horizontalLift A c s y t) = extendGauge A x₀ g y := by
  -- Reparametrize `c` by a smooth transition from time `s` to time `t`, resting at both ends.
  set φ : ℝ → ℝ := fun τ ↦ s + Real.smoothTransition τ * (t - s)
  have hφ : ContDiff ℝ 2 φ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hφ0 : φ 0 = s := by simp [φ]
  have hφ1 : φ 1 = t := by simp [φ]
  have hy' : proj G P y = c (φ 0) := by rw [hφ0]; exact hy
  have hcomp := hA.horizontalLift_comp hc hφ hy' (s := 0)
  have h := extendGauge_horizontalLift_of_rest hA hg (y := y)
    (hc.comp (contMDiff_iff_contDiff.2 hφ))
    (fun τ hτ ↦ by simp [φ, Real.smoothTransition.zero_of_nonpos hτ, hy]) (b := c t)
    (fun τ hτ ↦ by simp [φ, Real.smoothTransition.one_of_one_le hτ])
  rwa [hcomp, comp_apply, hφ0, hφ1] at h

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **The gauge function is smooth.** Near `y₀`, write `y = σ(π y) · h(y)` for a local section
`σ` through transport of `y₀` along smooth paths, on which the gauge function is constant, and a
smooth `h`; then `u(y) = h(y)⁻¹ u(y₀) h(y)`. -/
private theorem contMDiff_extendGauge : ContMDiff (IB.prod IG) IG ∞ (extendGauge A x₀ g) := by
  intro y₀
  obtain ⟨σ, hσ, hev⟩ := hA.exists_contMDiffAt_section_eq_horizontalLift y₀
  set b₁ := proj G P y₀
  set fc := ManifoldTotalSpace.fiberCoord G P b₁
  -- Near `b₁`, `σ b` lies over `b` and the gauge function takes its value at `y₀` there.
  have hev' : ∀ᶠ b in 𝓝 b₁, proj G P (σ b) = b ∧
      extendGauge A x₀ g (σ b) = extendGauge A x₀ g y₀ := by
    filter_upwards [hev] with b ⟨γ, hγ, h₀, h₁, hσb⟩
    have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_cast)
    have hy₀ : proj G P y₀ = γ 0 := (h₀ 0 le_rfl).symm
    exact ⟨by rw [hσb, hA.proj_horizontalLift hγ2 hy₀, h₁ 1 le_rfl],
      by rw [hσb, extendGauge_horizontalLift hA hg hγ2 hy₀]⟩
  have hb₁ : b₁ ∈ (trivializationAt G P b₁).baseSet := mem_baseSet_trivializationAt G P b₁
  have hproj : ContMDiffAt (IB.prod IG) IB ∞ (proj G P) y₀ :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y₀
  have hσ₁ : proj G P (σ b₁) ∈ (trivializationAt G P b₁).baseSet := by
    rw [hev'.self_of_nhds.1]
    exact hb₁
  -- The element `h(y)` with `y = σ(π y) · h(y)`, read off the fibre coordinates, is smooth.
  set h : ManifoldTotalSpace G P → G := fun y ↦ (fc (σ (proj G P y)))⁻¹ * fc y
  have hh : ContMDiffAt (IB.prod IG) IG ∞ h y₀ :=
    ((ManifoldTotalSpace.contMDiffAt_fiberCoord hσ₁).comp y₀ (hσ.comp y₀ hproj)).inv.mul
      (ManifoldTotalSpace.contMDiffAt_fiberCoord hb₁)
  refine ((hh.inv.mul (contMDiffAt_const (c := extendGauge A x₀ g y₀))).mul hh
    ).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.tendsto.eventually
    (hev'.and ((trivializationAt G P b₁).open_baseSet.mem_nhds hb₁))] with y ⟨⟨hσy, hσu⟩, hyb⟩
  have hrep : op (h y) • σ (proj G P y) = y :=
    op_inv_fiberCoord_mul_fiberCoord_smul hσy (by rw [hσy]; exact hyb)
  simp only [Pi.mul_apply]
  conv_lhs => rw [← hrep]
  rw [extendGauge_op_smul hA hg, hσu]

/-- **The gauge function is constant along horizontal vectors**: its derivative vanishes on every
horizontal vector, the velocity at time `0` of a horizontal lift. -/
private theorem mfderiv_extendGauge_apply_eq_zero {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) IG (extendGauge A x₀ g) x v = 0 := by
  obtain ⟨c, hc0, hc, hvel⟩ := Manifold.exists_contMDiff_curveVelocity_eq (n := ∞) (proj G P x)
    BoundarylessManifold.isInteriorPoint (mfderiv (IB.prod IG) IB (proj G P) x v) 0
  rw [Manifold.curveVelocity_apply] at hvel
  have hc2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 c := hc.of_le (by norm_cast)
  have hx : proj G P x = c 0 := hc0.symm
  set L := horizontalLift A c 0 x
  have hLd := hA.mdifferentiable_horizontalLift hc2 hx
  have hL0 : L 0 = x := hA.horizontalLift_self hc2 hx
  -- The velocity of `L` at `0` is `v`, the horizontal vector over `dπ v`.
  have hLv : mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L 0 1 = v :=
    hA.mfderiv_horizontalLift_self_apply_one hc2 hx hv hvel
  -- Along `L` the gauge function is constant.
  have hconst : extendGauge A x₀ g ∘ L = fun _ ↦ extendGauge A x₀ g x :=
    funext fun t ↦ extendGauge_horizontalLift hA hg hc2 hx t
  have hud : MDifferentiableAt (IB.prod IG) IG (extendGauge A x₀ g) (L 0) :=
    (contMDiff_extendGauge hA hg (L 0)).mdifferentiableAt (by simp)
  have hchain : mfderiv 𝓘(ℝ, ℝ) IG (extendGauge A x₀ g ∘ L) 0 1 =
      mfderiv (IB.prod IG) IG (extendGauge A x₀ g) (L 0) (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L 0 1) :=
    mfderiv_comp_apply 0 hud (hLd 0) 1
  rw [hconst, mfderiv_const, hLv, hL0] at hchain
  exact hchain.symm

/-- **Every element centralizing the holonomy at `x₀` is the value at `x₀` of a gauge
transformation fixing `A`.** -/
private theorem exists_mem_gaugeStabilizer_apply_eq :
    ∃ u ∈ gaugeStabilizer A, (u : ManifoldTotalSpace G P → G) x₀ = g := by
  have hu : extendGauge A x₀ g ∈ gaugeGroup G P IB IG :=
    mem_gaugeGroup_iff.2 ⟨contMDiff_extendGauge hA hg, fun h y ↦ extendGauge_op_smul hA hg y h⟩
  refine ⟨⟨_, hu⟩, hA.mem_gaugeStabilizer_iff_forall_mfderiv_apply_eq_zero.2
    fun x v hv ↦ mfderiv_extendGauge_apply_eq_zero hA hg hv, ?_⟩
  -- At `x₀`, use the constant path, along which `x₀` is its own transport.
  have h := extendGauge_eq hA hg (y := x₀) (γ := fun _ ↦ proj G P x₀) contMDiff_const
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (k := 1)
    (by rw [hA.horizontalLift_const rfl, op_one, one_smul])
  rw [inv_one, one_mul, mul_one] at h
  exact h

end Extension

/-! ### The stabilizer and the centralizer of the holonomy -/

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [PreconnectedSpace B] [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **The stabilizer of a connection is the centralizer of its holonomy.** Over a connected
finite-dimensional base without boundary, the values at a point `x₀` of the total space of the
gauge transformations fixing a connection form `A` are exactly the elements of `G` commuting with
every holonomy of `A` along a `C²` loop based at the base point of `x₀`. -/
theorem range_evalGaugeStabilizer (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    (evalGaugeStabilizer A x₀).range = Subgroup.centralizer (holonomySet A x₀) := by
  ext g
  rw [MonoidHom.mem_range, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨u, rfl⟩ _ ⟨γ, s, t, hγ, hs, hts, rfl⟩
    rw [evalGaugeStabilizer_apply]
    exact (hA.commute_holonomy_of_mem_gaugeStabilizer u.property hγ hs.symm hts).eq.symm
  · intro hg
    obtain ⟨u, hu, hux₀⟩ := exists_mem_gaugeStabilizer_apply_eq hA
      (fun γ s t hγ hs hts ↦ hg _ ⟨γ, s, t, hγ, hs, hts, rfl⟩)
    exact ⟨⟨u, hu⟩, by rw [evalGaugeStabilizer_apply]; exact hux₀⟩

/-- **Evaluation identifies the stabilizer of a connection with the centralizer of its
holonomy.** Over a connected finite-dimensional base without boundary, evaluation at a point `x₀`
of the total space is an isomorphism from the stabilizer of a connection form `A` in the gauge
group onto the centralizer in `G` of the holonomies of `A` along `C²` loops based at the base point
of `x₀`. -/
def gaugeStabilizerEquivCentralizer (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    gaugeStabilizer A ≃* Subgroup.centralizer (holonomySet A x₀) :=
  (MonoidHom.ofInjective (hA.evalGaugeStabilizer_injective x₀)).trans
    (MulEquiv.subgroupCongr (hA.range_evalGaugeStabilizer x₀))

/-- The isomorphism of the stabilizer with the centralizer of the holonomy is evaluation at
`x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizer_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (u : gaugeStabilizer A) :
    (hA.gaugeStabilizerEquivCentralizer x₀ u : G) =
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ := by
  simp [gaugeStabilizerEquivCentralizer, MonoidHom.ofInjective_apply]

/-- The gauge transformation fixing `A` attached to an element `g` of the centralizer of the
holonomy takes the value `g` at `x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizer_symm_apply_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (g : Subgroup.centralizer (holonomySet A x₀)) :
    (((hA.gaugeStabilizerEquivCentralizer x₀).symm g : gaugeGroup G P IB IG) :
      ManifoldTotalSpace G P → G) x₀ = g := by
  rw [← gaugeStabilizerEquivCentralizer_apply hA, MulEquiv.apply_symm_apply]

end IsConnectionForm

end PrincipalBundle

end TauCeti
