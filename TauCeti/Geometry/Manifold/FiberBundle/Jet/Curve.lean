/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Jet.Trivial
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Jets of manifold-valued curves

For a curve in a configuration manifold `Q`, fix its value `x` at time `t`.
The fibre `TauCeti.Manifold.CurveJetAt I r t x` consists of order-`r` jets in the
preferred chart whose value is the coordinate of `x`. This uses the existing
quotient `TauCeti.JetAt` of smooth germs. At an interior point every such jet is
realized by a smooth curve germ. At the boundary the fibre may contain formal
jets. For example, a smooth two-sided curve in the half-line through zero has
zero velocity there, whereas the formal fibre admits velocity one.

In a chart `φ` through `x`, `CurveJetAt.sectionJet` gives the corresponding jet
of a section of the trivial bundle over time. For a prolonged curve this is the
section jet of its coordinate curve. The identification commutes with truncation.
Under a smooth change of time and a change of chart, `CurveJetAt.sectionJet_map`
transforms the entire symmetric derivative tuple by the higher chain rule.
The construction is fibrewise. Smoothness is proved for the transition on ambient
derivative tuples.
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

/-- Prolong a smooth map in chart coordinates after a smooth change of time. -/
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
  have hg := φ.contDiffAt_comp_symm_snd le_rfl hφ hψ s
  rw [JetAt.map_mk _ _ _ _ hρ hg]
  apply JetAt.mk_eq_mk_of_eventuallyEq
  have hs : ∀ᶠ u in 𝓝 s, γ (ρ u) ∈ φ.source :=
    (hγ.continuousAt.comp hρ.continuousAt) (φ.open_source.mem_nhds hφ)
  filter_upwards [hs] with u hu
  exact congrArg ψ (φ.left_inv hu)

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
For a nonsmooth germ, `JetAt.map` returns the constant jet at the same value. -/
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

/-- Smoothness of the coordinate transition on the ambient derivative tuples. -/
theorem contDiffAt_coordinates_change {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ t)
    (j : CurveJetAt I r (ρ t) x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Z) Q Z ∞)
    (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × ((i : Fin (r + 1)) → ℝ [×i.val]→L[ℝ] Y) ↦
        jetCoordChange r ρ (fun z : ℝ × Y ↦ ψ (φ.symm z.2)) p.1 p.2)
      (t, (j.inChart φ).coordinates) := by
  apply contDiffAt_jetCoordChange hρ _ (by simp)
  dsimp only
  have hv : (j.inChart φ).coordinates 0 0 = φ x :=
    (JetAt.coordinates_zero_apply _ _).trans (value_inChart j φ)
  rw [hv]
  exact φ.contDiffAt_comp_symm_snd le_rfl hφ
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ)) t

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
  have hg := (contMDiffAt_iff_source.mp
    (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ))).contMDiffAt
      (range_mem_nhds_isInteriorPoint hi)
  rw [inChart_def, val_ofCurve, JetAt.map_mk _ _ _ _ contDiffAt_id
    (hg.contDiffAt.comp (f := Prod.snd) (t, extChartAt I (γ t) (γ t)) contDiffAt_snd)]
  apply JetAt.mk_eq_mk_of_eventuallyEq
  filter_upwards [hγ.continuousAt (extChartAt_source_mem_nhds (I := I) (γ t))] with s hs
  exact congrArg φ ((extChartAt I (γ t)).left_inv hs)

/-- At an interior point every formal jet comes from a smooth curve germ. -/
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
  exact φ.contDiffAt_comp_symm_snd le_rfl hφ
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ)) t

end CurveJetAt

end TauCeti.Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} {r : ℕ}

namespace Manifold.CurveJetAt

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {γ : ℝ → Q} {x : Q}

/-- Read the curve jet as a jet in the trivial bundle of a configuration chart. -/
def sectionJet (j : CurveJetAt I r t x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    FiberJetBundle 𝓘(ℝ, ℝ) Y (Bundle.Trivial ℝ Y) r t :=
  (FiberJetBundle.trivialEquiv ℝ Y r t).symm (j.inChart φ)

/-- Reading the coordinate section as a curve recovers the given chart jet. -/
@[simp] theorem trivialEquiv_sectionJet (j : CurveJetAt I r t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    FiberJetBundle.trivialEquiv ℝ Y r t (j.sectionJet φ) = j.inChart φ :=
  Equiv.apply_symm_apply _ _

/-- The local representation of a prolonged curve is the prolonged coordinate section. -/
theorem sectionJet_ofCurve (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) (hx : γ t = x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) (hφ : γ t ∈ φ.source) :
    (ofCurve r hγ hx).sectionJet φ =
      FiberJetBundle.jet 𝓘(ℝ, ℝ) Y r (V := Bundle.Trivial ℝ Y) (φ ∘ γ) t := by
  have hq := ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
  apply (FiberJetBundle.trivialEquiv ℝ Y r t).injective
  rw [trivialEquiv_sectionJet, inChart_ofCurve hγ hx φ hφ, FiberJetBundle.trivialEquiv_jet hq]

/-- The symmetric jet in a coordinate section reads off all the chart derivatives. -/
theorem toJets_sectionJet (j : CurveJetAt I r t x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    SymmetricJet.toJets ℝ ℝ Y r (j.sectionJet φ) = (j.inChart φ).coordinates := by
  rw [← FiberJetBundle.coordinates_trivialEquiv, trivialEquiv_sectionJet]

/-- The chart jet agrees with the smooth jet bundle of the coordinate section. -/
theorem coordinates_inChart_ofCurve {γ : ℝ → Q} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hx : γ t = x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) (hφ : γ t ∈ φ.source) :
    ((ofCurve r hγ hx).inChart φ).coordinates =
      SymmetricJet.toJets ℝ ℝ Y r (FiberJetBundle.jet 𝓘(ℝ, ℝ) Y r
        (V := Bundle.Trivial ℝ Y) (φ ∘ γ) t) := by
  rw [← toJets_sectionJet, sectionJet_ofCurve hγ hx φ hφ]

/-- The coordinate section and curve descriptions commute with truncation. -/
theorem sectionJet_truncate {m : ℕ} (hm : m ≤ r) (j : CurveJetAt I r t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    (j.truncate hm).sectionJet φ = FiberJetBundle.truncate hm t (j.sectionJet φ) := by
  apply SymmetricJet.ext
  rw [toJets_sectionJet, FiberJetBundle.truncate_def,
    SymmetricJet.toJets_truncate hm (j.sectionJet φ), toJets_sectionJet, inChart_truncate]
  funext i
  rw [JetAt.coordinates_truncate, jetTruncate_apply]

/-- The higher chain rule for section jets on a configuration overlap and time change. -/
theorem sectionJet_map {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ t) (j : CurveJetAt I r (ρ t) x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Z) Q Z ∞) (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) :
    (reparam (s := t) ρ j).sectionJet ψ =
      SymmetricJet.map ρ (fun z : ℝ × Y ↦ ψ (φ.symm z.2)) t (j.sectionJet φ) := by
  have hv : SymmetricJet.valueL ℝ ℝ Y r (j.sectionJet φ) = φ x := by
    rw [SymmetricJet.valueL_apply (j.sectionJet φ), toJets_sectionJet]
    exact (JetAt.coordinates_zero_apply (j.inChart φ) 0).trans (value_inChart j φ)
  have hg := φ.contDiffAt_comp_symm_snd le_rfl hφ
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ)) t
  rw [← hv] at hg
  apply SymmetricJet.ext
  rw [toJets_sectionJet, SymmetricJet.toJets_map hρ hg (by simp), toJets_sectionJet]
  exact coordinates_map_inChart hρ j φ ψ hφ hψ

end Manifold.CurveJetAt

end TauCeti
