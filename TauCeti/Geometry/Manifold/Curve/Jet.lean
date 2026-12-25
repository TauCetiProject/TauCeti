/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Calculus.Jet.Higher
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Jets of manifold-valued curves

Fix a time `t` and a point `x` in a charted space `Q`. The fibre
`TauCeti.Manifold.CurveJetAt I r t x` consists of order-`r` jets in the preferred
chart at `x` with value fixed to the coordinate of `x`. At an interior point every
such jet is represented by a curve `γ` with `γ t = x` that is smooth at `t`.
Here smoothness at a point means `ContMDiffAt` of order `∞`. The neighbourhoods
on which finite orders of differentiability hold may depend on the order.

At a boundary point the fibre may contain formal jets that no such curve realizes.
For example, a two-sided curve in the half-line through zero that is differentiable
there must have zero velocity, whereas the formal fibre admits velocity one.

A chart through `x` determines the jet uniquely. The formula
`TauCeti.Manifold.CurveJetAt.coordinates_map_inChart` gives the higher chain rule
under changes of chart and time. The map on ambient derivative tuples is smooth
at the given tuple even when the target is an arbitrary map smooth at `x`.

-/

public section

noncomputable section

open Filter Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- Prolong a map smooth at `γ (ρ s)` after a change of time smooth at `s`. -/
theorem chartJet_map_time (r : ℕ) {s : ℝ} {ρ : ℝ → ℝ} {γ : ℝ → Q}
    (hρ : ContDiffAt ℝ ∞ ρ s) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ (ρ s))
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞)
    (ψ : Q → Z) (hφ : γ (ρ s) ∈ φ.source)
    (hψ : ContMDiffAt I 𝓘(ℝ, Z) ∞ ψ (γ (ρ s))) :
    JetAt.map (x := s) ρ (fun z : ℝ × Y ↦ ψ (φ.symm z.2))
      (JetAt.mk (r := r) (φ ∘ γ)
        ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp (ρ s) hγ).contDiffAt) =
    JetAt.mk (r := r) ((ψ ∘ γ) ∘ ρ)
      ((hψ.comp (ρ s) hγ).contDiffAt.comp s hρ) := by
  have hg := (φ.contDiffAt_comp_symm le_rfl hφ hψ).snd' (x := s)
  rw [JetAt.map_mk _ _ _ _ hρ hg]
  apply JetAt.mk_eq_mk_of_eventuallyEq
  exact (φ.toOpenPartialHomeomorph.eventuallyEq_comp_symm_comp (f := ψ) hφ).symm.comp_tendsto
    (hγ.continuousAt.tendsto.comp hρ.continuousAt.tendsto)

variable (I) in
/-- The fibre of the order-`r` jet bundle of curves over time `t` and position `x`.
The fixed value is recorded in the preferred chart at `x`. -/
abbrev CurveJetAt (r : ℕ) (t : ℝ) (x : Q) :=
  {j : JetAt ℝ E r t // j.value = extChartAt I x x}

namespace CurveJetAt

variable {r m : ℕ} {t : ℝ} {x : Q}

/-- Read a jet in another chart. The geometric interpretation requires `x ∈ φ.source`. -/
def inChart (j : CurveJetAt I r t x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    JetAt ℝ Y r t :=
  JetAt.map (x := t) id (fun z : ℝ × E ↦ φ ((extChartAt I x).symm z.2)) j.val

/-- Expression of a jet by postcomposition in preferred coordinates. -/
theorem inChart_def (j : CurveJetAt I r t x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    j.inChart φ = JetAt.map (x := t) id
      (fun z : ℝ × E ↦ φ ((extChartAt I x).symm z.2)) j.val :=
  (rfl)

/-- The value of a chart jet is the coordinate of its base point. -/
@[simp] theorem value_inChart (j : CurveJetAt I r t x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    (j.inChart φ).value = φ x := by
  rw [inChart, JetAt.value_map, j.property, extChartAt_to_inv]

/-- Forget the higher derivatives of a curve jet. -/
def truncate (hm : m ≤ r) (j : CurveJetAt I r t x) : CurveJetAt I m t x :=
  ⟨j.val.truncate hm, (JetAt.value_truncate hm _).trans j.property⟩

/-- On the underlying jet this is ordinary truncation, even at boundary points. -/
@[simp] theorem val_truncate (hm : m ≤ r) (j : CurveJetAt I r t x) :
    (j.truncate hm).val = j.val.truncate hm :=
  (rfl)

/-- Truncation at the original order changes nothing. -/
@[simp] theorem truncate_self (j : CurveJetAt I r t x) : truncate le_rfl j = j :=
  Subtype.ext (JetAt.truncate_self j.val)

/-- Consecutive truncations retain exactly the lowest order. -/
@[simp] theorem truncate_truncate {l : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) (j : CurveJetAt I r t x) :
    (j.truncate hmr).truncate hlm = j.truncate (hlm.trans hmr) :=
  Subtype.ext (JetAt.truncate_truncate hlm hmr j.val)

/-- Every change of configuration chart commutes with truncation. -/
theorem inChart_truncate (hm : m ≤ r) (j : CurveJetAt I r t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    (j.truncate hm).inChart φ = (j.inChart φ).truncate hm :=
  (JetAt.truncate_map hm id _ j.val).symm

/-- Precompose the preferred-coordinate jet with a change of time.
If `ContDiffAt ℝ ∞ ρ s` fails, `JetAt.map` returns the constant jet at the same value. -/
def reparam {s : ℝ} (ρ : ℝ → ℝ) (j : CurveJetAt I r (ρ s) x) : CurveJetAt I r s x :=
  ⟨JetAt.map ρ Prod.snd j.val, (JetAt.value_map _ _ _).trans j.property⟩

/-- In preferred coordinates a time change acts by jet precomposition. -/
@[simp] theorem val_reparam (ρ : ℝ → ℝ) (j : CurveJetAt I r (ρ t) x) :
    (reparam (s := t) ρ j).val = JetAt.map ρ Prod.snd j.val :=
  (rfl)

/-- Reparametrization by the identity preserves every jet. -/
@[simp] theorem reparam_id (j : CurveJetAt I r t x) : reparam (s := t) id j = j :=
  Subtype.ext (JetAt.map_id j.val)

/-- Changes of time compose contravariantly. -/
theorem reparam_comp {ρ σ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ (σ t))
    (hσ : ContDiffAt ℝ ∞ σ t) (j : CurveJetAt I r (ρ (σ t)) x) :
    reparam (s := t) σ (reparam (s := σ t) ρ j) = reparam (s := t) (ρ ∘ σ) j :=
  Subtype.ext (JetAt.map_comp ρ σ Prod.snd Prod.snd j.val hρ hσ contDiffAt_snd contDiffAt_snd)

/-- Truncation commutes with changing the time parameter. -/
theorem truncate_reparam (hm : m ≤ r) (ρ : ℝ → ℝ) (j : CurveJetAt I r (ρ t) x) :
    (reparam (s := t) ρ j).truncate hm = reparam (s := t) ρ (j.truncate hm) :=
  Subtype.ext (JetAt.truncate_map hm ρ Prod.snd j.val)

/-- A map smooth at `x` induces a map smooth at the given ambient derivative tuple. -/
theorem contDiffAt_coordinates_change {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ t)
    (j : CurveJetAt I r (ρ t) x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞)
    (ψ : Q → Z) (hφ : x ∈ φ.source) (hψ : ContMDiffAt I 𝓘(ℝ, Z) ∞ ψ x) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × ((i : Fin (r + 1)) → ℝ [×i.val]→L[ℝ] Y) ↦
        jetCoordChange r ρ (fun z : ℝ × Y ↦ ψ (φ.symm z.2)) p.1 p.2)
      (t, (j.inChart φ).coordinates) := by
  apply contDiffAt_jetCoordChange hρ _ (by simp)
  dsimp only
  have hv : (j.inChart φ).coordinates 0 0 = φ x :=
    (JetAt.coordinates_zero_apply _ _).trans (value_inChart j φ)
  rw [hv]
  exact (φ.contDiffAt_comp_symm le_rfl hφ hψ).snd' (x := t)

/-- Jet of a curve with the indicated value. -/
def ofCurve (r : ℕ) {γ : ℝ → Q} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hx : γ t = x) : CurveJetAt I r t x :=
  have hq : ContDiffAt ℝ ∞ (extChartAt I x ∘ γ) t :=
    hx ▸ (contMDiffAt_iff_target.mp hγ).2.contDiffAt
  ⟨JetAt.mk _ hq, (JetAt.value_mk _ hq).trans (congrArg (extChartAt I x) hx)⟩

/-- The underlying jet of a prolonged curve uses its preferred coordinates. -/
@[simp] theorem val_ofCurve {γ : ℝ → Q} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hx : γ t = x) :
    (ofCurve r hγ hx).val = JetAt.mk (extChartAt I x ∘ γ)
      (hx ▸ (contMDiffAt_iff_target.mp hγ).2.contDiffAt) :=
  (rfl)

/-- Truncating a holonomic jet gives the lower prolongation of the same curve. -/
@[simp] theorem truncate_ofCurve (hm : m ≤ r) {γ : ℝ → Q} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hx : γ t = x) :
    (ofCurve r hγ hx).truncate hm = ofCurve m hγ hx := by
  apply Subtype.ext
  exact JetAt.truncate_mk hm _ _

/-- Prolonging the reparametrized curve realizes the reparametrized jet. -/
theorem reparam_ofCurve {ρ : ℝ → ℝ} {γ : ℝ → Q} (hρ : ContDiffAt ℝ ∞ ρ t)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ (ρ t)) (hx : γ (ρ t) = x) :
    reparam (s := t) ρ (ofCurve r hγ hx) =
      ofCurve r (hγ.comp t (contMDiffAt_iff_contDiffAt.mpr hρ)) hx := by
  apply Subtype.ext
  rw [val_reparam, val_ofCurve, val_ofCurve, JetAt.map_mk _ _ _ _ hρ contDiffAt_snd]
  rfl

/-- Every chart through the fixed position gives the jet of the coordinate curve. -/
theorem inChart_ofCurve {γ : ℝ → Q} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hx : γ t = x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) (hφ : γ t ∈ φ.source) :
    (ofCurve r hγ hx).inChart φ = JetAt.mk (φ ∘ γ)
      ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt := by
  subst x
  have hi := ((φ.isLocalDiffeomorphAt _ _ _ hφ).isInteriorPoint_iff (by simp)).mpr
    BoundarylessManifold.isInteriorPoint
  have hφ' := φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)
  have hg := hφ'.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hi
  rw [inChart_def, val_ofCurve, JetAt.map_mk _ _ _ _ contDiffAt_id (hg.snd' (x := t))]
  apply JetAt.mk_eq_mk_of_eventuallyEq
  exact (comp_extChartAt_symm_comp_extChartAt_eventuallyEq (I := I) φ (γ t)).comp_tendsto
    hγ.continuousAt.tendsto

/-- At an interior point every formal jet is represented by a curve smooth at `t`. -/
theorem exists_ofCurve (j : CurveJetAt I r t x) (hi : I.IsInteriorPoint x) :
    ∃ (γ : ℝ → Q) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) (hx : γ t = x),
      ofCurve r hγ hx = j := by
  let c := extChartAt I x
  have hc : c.target ∈ 𝓝 (c x) := mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hi)
  obtain ⟨q, hq, hj⟩ := j.val.mk_surjective
  have hv : q t = c x := by rw [← JetAt.value_mk (r := r) q hq, hj, j.property]
  have ht : c.target ∈ 𝓝 (q t) := hv.symm ▸ hc
  have hγ := ((contMDiffWithinAt_extChartAt_symm_target_self
    (I := I) (n := ∞) x).contMDiffAt hc).comp_of_eq (contMDiffAt_iff_contDiffAt.mpr hq) hv
  have hx : (c.symm ∘ q) t = x := (congrArg c.symm hv).trans (extChartAt_to_inv x)
  refine ⟨_, hγ, hx, Subtype.ext ?_⟩
  refine Eq.trans ?_ hj
  apply JetAt.mk_eq_mk_of_eventuallyEq
  filter_upwards [hq.continuousAt ht] with s hs
  exact c.right_inv hs

variable [IsManifold I ∞ Q] in
/-- At an interior point, preferred coordinates recover the underlying jet. -/
theorem inChart_preferred (hi : I.IsInteriorPoint x) (j : CurveJetAt I r t x) :
    j.inChart (extChartPartialDiffeomorph I ∞ x) = j.val := by
  obtain ⟨γ, hγ, hx, rfl⟩ := j.exists_ofCurve hi
  subst x
  rw [inChart_ofCurve hγ _ _ ((mem_extChartPartialDiffeomorph_source I ∞ _).mpr hi)]
  simp only [val_ofCurve, coe_extChartPartialDiffeomorph]

/-- Changing time and chart in the quotient gives the jet in the new coordinates. -/
theorem map_inChart {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ t)
    (j : CurveJetAt I r (ρ t) x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Z) Q Z ∞)
    (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) :
    JetAt.map (x := t) ρ (fun z : ℝ × Y ↦ ψ (φ.symm z.2)) (j.inChart φ) =
      (reparam (s := t) ρ j).inChart ψ := by
  have hi := ((φ.isLocalDiffeomorphAt _ _ _ hφ).isInteriorPoint_iff (by simp)).mpr
    BoundarylessManifold.isInteriorPoint
  obtain ⟨γ, hγ, hx, rfl⟩ := j.exists_ofCurve hi
  subst x
  rw [reparam_ofCurve hρ, inChart_ofCurve hγ _ _ hφ,
    inChart_ofCurve (γ := γ ∘ ρ) _ _ _ hψ]
  exact chartJet_map_time r hρ hγ φ ψ hφ
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ))

/-- A jet is determined by its expression in any chart containing its base point. -/
theorem inChart_injective (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) (hφ : x ∈ φ.source) :
    Function.Injective (fun j : CurveJetAt I r t x ↦ j.inChart φ) := by
  have hi := ((φ.isLocalDiffeomorphAt _ _ _ hφ).isInteriorPoint_iff (by simp)).mpr
    BoundarylessManifold.isInteriorPoint
  let recover : JetAt ℝ Y r t → JetAt ℝ E r t := JetAt.map (x := t) id
    (fun z : ℝ × Y ↦ extChartAt I x (φ.symm z.2))
  have left (j : CurveJetAt I r t x) : recover (j.inChart φ) = j.val := by
    obtain ⟨γ, hγ, hx, rfl⟩ := j.exists_ofCurve hi
    subst x
    rw [inChart_ofCurve hγ _ _ hφ, val_ofCurve]
    exact chartJet_map_time r (ρ := id) (s := t) contDiffAt_id hγ φ _
      hφ (contMDiffAt_extChartAt (I := I))
  intro j k h
  exact Subtype.ext ((left j).symm.trans ((congrArg recover h).trans (left k)))

/-- On overlaps, all derivative coordinates change by the smooth higher chain rule. -/
theorem coordinates_map_inChart {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ t)
    (j : CurveJetAt I r (ρ t) x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Z) Q Z ∞)
    (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) :
    ((reparam (s := t) ρ j).inChart ψ).coordinates =
      jetCoordChange r ρ (fun z : ℝ × Y ↦ ψ (φ.symm z.2)) t (j.inChart φ).coordinates := by
  rw [← map_inChart hρ j φ ψ hφ hψ]
  apply JetAt.coordinates_map _ _ _ hρ
  rw [value_inChart]
  exact (φ.contDiffAt_comp_symm le_rfl hφ
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ))).snd' (x := t)

end CurveJetAt

end TauCeti.Manifold
