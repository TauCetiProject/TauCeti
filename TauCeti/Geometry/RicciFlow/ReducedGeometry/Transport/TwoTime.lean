/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Transport.Compact
import TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Two-time Ricci transport along a moving curve

Evaluating adapted fields with a prescribed initial value gives a linear equivalence of tangent
fibres because the pairing is preserved and the two fibres have equal finite dimension. Its
inverse allows data to be prescribed anywhere in the interval, including at the terminal time.

## Main declarations

* `TauCeti.IsRicciFlowOn.ricciAdaptedTransport`: two-time transport along a prescribed curve;
  it preserves the sampled metric and composes across any three parameters of the interval.
* `TauCeti.IsRicciFlowOn.exists_isRicciAdaptedOn_Icc`: existence from a prescribed value at any
  parameter. Uniqueness on the interval is `TauCeti.IsRicciAdaptedOn.eq_of_eq`.
* `TauCeti.IsRicciFlowOn.exists_orthonormal_ricciAdaptedFamily`: extend an orthonormal family
  prescribed at any parameter in the interval, including either endpoint.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T : ℝ} {γ : ℝ → M} {s : Set ℝ}

namespace IsRicciFlowOn

variable {a b : ℝ}
  (hg : IsRicciFlowOn g s) (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 1 γ t)
  (hγ_int : MapsTo γ (Icc a b) (I.interior M))
  (h_time : MapsTo (fun r : ℝ ↦ T - r ^ 2) (Icc a b) s)

private def ricciAdaptedFieldFromLeft (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    ∀ r, TangentSpace I (γ r) :=
  (hg.exists_isRicciAdaptedOn_Icc_left hab hγ hγ_int h_time v).choose

private theorem ricciAdaptedFieldFromLeft_spec (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    let V := hg.ricciAdaptedFieldFromLeft hγ hγ_int h_time hab v
    V a = v ∧ IsRicciAdaptedOn g T γ V (Icc a b) :=
  (hg.exists_isRicciAdaptedOn_Icc_left hab hγ hγ_int h_time v).choose_spec

private def ricciAdaptedEval (p : Icc a b) : TangentSpace I (γ a) →ₗ[ℝ] TangentSpace I (γ p) :=
  let hab : a ≤ b := p.property.1.trans p.property.2
  let V := hg.ricciAdaptedFieldFromLeft hγ hγ_int h_time hab
  let hV := hg.ricciAdaptedFieldFromLeft_spec hγ hγ_int h_time hab
  { toFun := fun v ↦ V v p
    map_add' := fun u v ↦ (hV (u + v)).2.eq_of_eq ((hV u).2.add (hV v).2) hg isPreconnected_Icc
      h_time ⟨le_rfl, hab⟩ p.property (by simp only [(hV (u + v)).1, (hV u).1, (hV v).1])
    map_smul' := fun c v ↦ (hV (c • v)).2.eq_of_eq ((hV v).2.const_smul c) hg isPreconnected_Icc
      h_time ⟨le_rfl, hab⟩ p.property (by simp only [(hV (c • v)).1, (hV v).1]) }

private theorem ricciAdaptedEval_injective (p : Icc a b) :
    Function.Injective (hg.ricciAdaptedEval hγ hγ_int h_time p) := by
  let hab : a ≤ b := p.property.1.trans p.property.2
  intro u v huv
  have hu := hg.ricciAdaptedFieldFromLeft_spec hγ hγ_int h_time hab u
  have hv := hg.ricciAdaptedFieldFromLeft_spec hγ hγ_int h_time hab v
  exact hu.1.symm.trans ((hu.2.eq_of_eq hv.2 hg isPreconnected_Icc h_time p.property
    ⟨le_rfl, hab⟩ huv).trans hv.1)

private def ricciAdaptedEvalEquiv (p : Icc a b) :
    TangentSpace I (γ a) ≃ₗ[ℝ] TangentSpace I (γ p) :=
  let : FiniteDimensional ℝ (TangentSpace I (γ p)) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) (γ p)
  LinearEquiv.ofInjectiveOfFinrankEq (hg.ricciAdaptedEval hγ hγ_int h_time p)
    (hg.ricciAdaptedEval_injective hγ hγ_int h_time p)
    ((finrank_tangentSpace (I := I) (γ a)).trans (finrank_tangentSpace (I := I) (γ p)).symm)

private theorem ricciAdaptedEvalEquiv_apply (p : Icc a b) (v : TangentSpace I (γ a)) :
    hg.ricciAdaptedEvalEquiv hγ hγ_int h_time p v =
      hg.ricciAdaptedFieldFromLeft hγ hγ_int h_time (p.property.1.trans p.property.2) v p := by
  unfold ricciAdaptedEvalEquiv
  rw [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  simp only [ricciAdaptedEval, LinearMap.coe_mk, AddHom.coe_mk]

/-- Adapted transport from parameter `p` to parameter `q` along a curve in the manifold
interior. Both parameters lie in the same compact interval and may occur in either order. -/
def ricciAdaptedTransport (p q : Icc a b) : TangentSpace I (γ p) ≃ₗ[ℝ] TangentSpace I (γ q) :=
  (hg.ricciAdaptedEvalEquiv hγ hγ_int h_time p).symm.trans
    (hg.ricciAdaptedEvalEquiv hγ hγ_int h_time q)

/-- Transport to the same parameter is the identity. -/
@[simp]
theorem ricciAdaptedTransport_self (p : Icc a b) :
    hg.ricciAdaptedTransport hγ hγ_int h_time p p =
      LinearEquiv.refl ℝ (TangentSpace I (γ p)) := by
  simp [ricciAdaptedTransport]

/-- Reversing the parameters gives the inverse transport. -/
@[simp]
theorem ricciAdaptedTransport_symm (p q : Icc a b) :
    (hg.ricciAdaptedTransport hγ hγ_int h_time p q).symm =
      hg.ricciAdaptedTransport hγ hγ_int h_time q p := by
  simp [ricciAdaptedTransport]

/-- Transports compose across any three parameters in the interval. -/
@[simp]
theorem ricciAdaptedTransport_trans (p q r : Icc a b) :
    (hg.ricciAdaptedTransport hγ hγ_int h_time p q).trans
    (hg.ricciAdaptedTransport hγ hγ_int h_time q r) =
      hg.ricciAdaptedTransport hγ hγ_int h_time p r := by
  ext v
  simp [ricciAdaptedTransport]

/-- Two successive transports of a vector reduce to direct transport, including round trips. -/
@[simp]
theorem ricciAdaptedTransport_ricciAdaptedTransport (p q r : Icc a b) (v : TangentSpace I (γ p)) :
    hg.ricciAdaptedTransport hγ hγ_int h_time q r
      (hg.ricciAdaptedTransport hγ hγ_int h_time p q v) =
        hg.ricciAdaptedTransport hγ hγ_int h_time p r v := by
  rw [← LinearEquiv.trans_apply, ricciAdaptedTransport_trans]

/-- There is an adapted field with any prescribed value at any parameter in the interval. It
agrees on the interval with the two-time transports of that value. -/
theorem exists_isRicciAdaptedOn_Icc (p : Icc a b) (v : TangentSpace I (γ p)) :
    ∃ V : ∀ r, TangentSpace I (γ r), IsRicciAdaptedOn g T γ V (Icc a b) ∧
      ∀ q : Icc a b, V q = hg.ricciAdaptedTransport hγ hγ_int h_time p q v := by
  let hab := p.property.1.trans p.property.2
  let w := (hg.ricciAdaptedEvalEquiv hγ hγ_int h_time p).symm v
  refine ⟨hg.ricciAdaptedFieldFromLeft hγ hγ_int h_time hab w,
    (hg.ricciAdaptedFieldFromLeft_spec hγ hγ_int h_time hab w).2, fun q ↦ ?_⟩
  rw [ricciAdaptedTransport, LinearEquiv.trans_apply, ricciAdaptedEvalEquiv_apply]

/-- Transport takes the value of any adapted field at `p` to its value at `q`. -/
theorem ricciAdaptedTransport_apply (p q : Icc a b) {V : ∀ t, TangentSpace I (γ t)}
    (hV : IsRicciAdaptedOn g T γ V (Icc a b)) :
    hg.ricciAdaptedTransport hγ hγ_int h_time p q (V p) = V q := by
  obtain ⟨U, hU, hUt⟩ := hg.exists_isRicciAdaptedOn_Icc hγ hγ_int h_time p (V p)
  rw [← hUt q]
  apply hU.eq_of_eq hV hg isPreconnected_Icc h_time p.property q.property
  simp only [hUt p, ricciAdaptedTransport_self, LinearEquiv.refl_apply]

/-- Restricting the parameter interval does not change transport between retained times. -/
theorem ricciAdaptedTransport_restrict {c d : ℝ} (h : Icc c d ⊆ Icc a b) (p q : Icc c d) :
    hg.ricciAdaptedTransport (fun t ht ↦ hγ t (h ht)) (hγ_int.mono_left h)
        (h_time.mono_left h) p q =
      hg.ricciAdaptedTransport hγ hγ_int h_time ⟨p, h p.property⟩ ⟨q, h q.property⟩ := by
  ext v
  obtain ⟨V, hV, hval⟩ := hg.exists_isRicciAdaptedOn_Icc hγ hγ_int h_time ⟨p, h p.property⟩ v
  have hp : V p = v := by
    simpa only [ricciAdaptedTransport_self, LinearEquiv.refl_apply] using hval ⟨p, h p.property⟩
  have step := hg.ricciAdaptedTransport_apply (fun t ht ↦ hγ t (h ht)) (hγ_int.mono_left h)
    (h_time.mono_left h) p q (hV.mono h)
  rw [hp] at step
  exact step.trans (hval ⟨q, h q.property⟩)

/-- Two-time transport preserves the Ricci flow pairing at the sampled times. -/
@[simp]
theorem inner_ricciAdaptedTransport (p q : Icc a b) (u v : TangentSpace I (γ p)) :
    (g (T - (q : ℝ) ^ 2)).inner (γ q) (hg.ricciAdaptedTransport hγ hγ_int h_time p q u)
        (hg.ricciAdaptedTransport hγ hγ_int h_time p q v) =
      (g (T - (p : ℝ) ^ 2)).inner (γ p) u v := by
  obtain ⟨U, hU, hUt⟩ := hg.exists_isRicciAdaptedOn_Icc hγ hγ_int h_time p u
  obtain ⟨V, hV, hVt⟩ := hg.exists_isRicciAdaptedOn_Icc hγ hγ_int h_time p v
  simpa only [hUt q, hVt q, hUt p, hVt p, ricciAdaptedTransport_self, LinearEquiv.refl_apply] using
    hU.inner_eq hV hg isPreconnected_Icc h_time q.property p.property

include hg hγ hγ_int h_time in
/-- An orthonormal family prescribed at `p` extends to adapted fields which are orthonormal
for the sampled metric at every parameter in the compact interval. -/
theorem exists_orthonormal_ricciAdaptedFamily (p : Icc a b) {ι : Type*}
    (e : ι → TangentSpace I (γ p))
    (he : letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - (p : ℝ) ^ 2)).toRiemannianMetric⟩; Orthonormal ℝ e) :
    ∃ V : ι → ∀ r, TangentSpace I (γ r), (∀ i, V i p = e i) ∧
      (∀ i, IsRicciAdaptedOn g T γ (V i) (Icc a b)) ∧
      ∀ r ∈ Icc a b, letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g (T - r ^ 2)).toRiemannianMetric⟩; Orthonormal ℝ (fun i ↦ V i r) := by
  classical
  choose V hV hVt using fun i ↦ hg.exists_isRicciAdaptedOn_Icc hγ hγ_int h_time p (e i)
  have hinit : ∀ i j, (g (T - (p : ℝ) ^ 2)).inner (γ p) (e i) (e j) =
      if i = j then 1 else 0 := by
    let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - (p : ℝ) ^ 2)).toRiemannianMetric⟩
    intro i j
    rw [← (g (T - (p : ℝ) ^ 2)).inner_eq]
    exact orthonormal_iff_ite.mp he i j
  refine ⟨V, fun i ↦ ?_, hV, fun r hr ↦ ?_⟩
  · simpa only [ricciAdaptedTransport_self, LinearEquiv.refl_apply] using hVt i p
  · let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - r ^ 2)).toRiemannianMetric⟩
    apply orthonormal_iff_ite.mpr
    intro i j
    let q : Icc a b := ⟨r, hr⟩
    rw [(g (T - r ^ 2)).inner_eq, hVt i q, hVt j q]
    exact (hg.inner_ricciAdaptedTransport hγ hγ_int h_time p q (e i) (e j)).trans (hinit i j)

end IsRicciFlowOn

end TauCeti
