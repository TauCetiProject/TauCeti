/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.Factor
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Measure
import TauCeti.Dynamics.Ergodic.IsomorphicModNull
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

/-!
# Suspension flows and factor maps of the base

Let `T` preserve the s-finite measure `μ`. A factor map `π` from the system `(X, T, μ)` to
`(Y, S, ν)`, together with roofs `r` over `X` and `r'` over `Y` with `r = r' ∘ π` almost everywhere,
induces the factor map `(x, s) ↦ (π x, s)` of suspension flows
(`TauCeti.isFactorMapVAdd_suspensionMap`). If `π` has an almost-everywhere inverse which is also a
factor map, so does the induced map (`TauCeti.isIsomorphismModNullVAdd_suspensionMap`).

Consequently, for a nonzero s-finite invariant measure, the suspension flow depends, up to
isomorphism mod null sets, only on the base system and on the roof modulo null sets
(`TauCeti.isIsomorphicModNullVAdd_suspensionMeasure_of_measurableEmbedding`): any two
realizations of the base on which a given almost-everywhere defined roof satisfies the hypotheses of
the construction give isomorphic flows.

## Main definitions

* `TauCeti.suspensionMap h h' π`: the map of suspension spaces induced by a map of the bases.

## Main results

* `TauCeti.suspensionMap_id`, `TauCeti.suspensionMap_suspensionMap`: the identity induces the
  identity, and the induced maps compose where the roofs agree.
* `TauCeti.suspensionMap_base`: the induced map sends the base point over `x` to the one over `π x`.
* `TauCeti.suspensionMap_vadd`, `TauCeti.suspensionMap_vadd_of_semiconj`: equivariance at the points
  over whose orbit `π` intertwines the base maps and matches the roofs, and at every point when it
  does so everywhere.
* `TauCeti.isFactorMapVAdd_suspensionMap`: functoriality for factor maps.
* `TauCeti.isIsomorphismModNullVAdd_suspensionMap`: functoriality for isomorphisms mod 0.
* `TauCeti.isIsomorphicModNullVAdd_suspensionMeasure_of_measurableEmbedding`: independence of the
  realization.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function

namespace TauCeti

open SuspensionSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : X ≃ᵐ X} {S : Y ≃ᵐ Y}
  {r : X → ℝ} {r' : Y → ℝ} {μ : Measure X} {ν : Measure Y}

/-- The map of suspension spaces induced by a map `π` of the bases: `(x, s)` goes to the projection
of `(π x, s)`, which is the point `(π x, s)` itself when the roofs over `x` and `π x` agree. -/
def suspensionMap (h : IsSuspensionRoof T r) (h' : IsSuspensionRoof S r') (π : X → Y)
    (q : SuspensionSpace h) : SuspensionSpace h' :=
  proj h' (π q.toProd.1, q.toProd.2)

variable {h : IsSuspensionRoof T r} {h' : IsSuspensionRoof S r'} {π : X → Y}

theorem suspensionMap_def (q : SuspensionSpace h) :
    suspensionMap h h' π q = proj h' (π q.toProd.1, q.toProd.2) := (rfl)

/-- The identity of the base induces the identity. -/
@[simp]
theorem suspensionMap_id (h₁ h₂ : IsSuspensionRoof T r) (q : SuspensionSpace h₁) :
    suspensionMap h₁ h₂ id q = q := by
  rw [suspensionMap_def, id_eq, Prod.mk.eta, proj_toProd]

/-- The induced map sends the base point over `x` to the base point over `π x`, whatever the
roofs. -/
@[simp]
theorem suspensionMap_base (x : X) : suspensionMap h h' π (base h x) = base h' (π x) := by
  rw [suspensionMap_def, toProd_base, base_eq_proj]

/-- Where the roofs agree, the induced map keeps the height. -/
theorem toProd_suspensionMap {q : SuspensionSpace h} (hq : r q.toProd.1 = r' (π q.toProd.1)) :
    (suspensionMap h h' π q).toProd = (π q.toProd.1, q.toProd.2) := by
  rw [suspensionMap_def, proj_eq_mk (n := 0) (by
    simpa using ⟨q.snd_nonneg, hq ▸ q.snd_lt⟩)]
  simp

/-- The induced maps compose at the points where the first one matches the roofs. -/
theorem suspensionMap_suspensionMap {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z} {r'' : Z → ℝ}
    {h'' : IsSuspensionRoof R r''} (ρ : Y → Z) {q : SuspensionSpace h}
    (hq : r q.toProd.1 = r' (π q.toProd.1)) :
    suspensionMap h' h'' ρ (suspensionMap h h' π q) = suspensionMap h h'' (ρ ∘ π) q := by
  rw [suspensionMap_def, toProd_suspensionMap hq, suspensionMap_def, comp_apply]

@[fun_prop]
theorem measurable_suspensionMap (hπ : Measurable π) : Measurable (suspensionMap h h' π) := by
  rw [funext (suspensionMap_def (h := h) (h' := h') (π := π))]
  fun_prop

/-- If `π` intertwines `T` with `S` and `r = r' ∘ π` along the orbit of `x`, then the induced map of
suspension spaces is computed on the vertical line over `x` before projecting. -/
theorem suspensionMap_proj {x : X}
    (hx : ∀ n : ℤ, π ((T.toEquiv ^ n) x) = (S.toEquiv ^ n) (π x) ∧
      r ((T.toEquiv ^ n) x) = r' (π ((T.toEquiv ^ n) x))) (s : ℝ) :
    suspensionMap h h' π (proj h (x, s)) = proj h' (π x, s) := by
  have hS (n : ℤ) : birkhoffSumInt T.toEquiv r n x = birkhoffSumInt S.toEquiv r' n (π x) :=
    birkhoffSumInt_congr _ _ (fun n ↦ (hx n).2.trans (congrArg r' (hx n).1)) n
  rw [suspensionMap_def, toProd_proj, (hx _).1, hS]
  exact proj_zpow _ _ _

/-- The induced map is equivariant at `q` if `π` intertwines `T` with `S` and `r = r' ∘ π` along the
orbit of the base coordinate of `q`. -/
theorem suspensionMap_vadd {q : SuspensionSpace h}
    (hq : ∀ n : ℤ, π ((T.toEquiv ^ n) q.toProd.1) = (S.toEquiv ^ n) (π q.toProd.1) ∧
      r ((T.toEquiv ^ n) q.toProd.1) = r' (π ((T.toEquiv ^ n) q.toProd.1))) (t : ℝ) :
    suspensionMap h h' π (t +ᵥ q) = t +ᵥ suspensionMap h h' π q := by
  rw [vadd_def, suspensionMap_proj hq, suspensionMap_def, vadd_proj]

/-- If `π` intertwines `T` with `S` and `r = r' ∘ π` everywhere, then the induced map is
equivariant. -/
theorem suspensionMap_vadd_of_semiconj (hπ : Semiconj π T S) (hr : ∀ x, r x = r' (π x)) (t : ℝ)
    (q : SuspensionSpace h) : suspensionMap h h' π (t +ᵥ q) = t +ᵥ suspensionMap h h' π q :=
  suspensionMap_vadd (fun n ↦
    ⟨Semiconj.perm_zpow_right (σ := T.toEquiv) (τ := S.toEquiv) hπ n _, hr _⟩) t

/-- For a factor map `π` with `r = r' ∘ π` almost everywhere, almost every point of the base
satisfies the hypothesis of `TauCeti.suspensionMap_proj` and `TauCeti.suspensionMap_vadd`. -/
private theorem ae_forall_int (hT : MeasurePreserving T μ μ) (hπ : IsFactorMap π T S μ ν)
    (hr : r =ᵐ[μ] r' ∘ π) :
    ∀ᵐ x ∂μ, ∀ n : ℤ, π ((T.toEquiv ^ n) x) = (S.toEquiv ^ n) (π x) ∧
      r ((T.toEquiv ^ n) x) = r' (π ((T.toEquiv ^ n) x)) := by
  filter_upwards [ae_all_iff.2 (hπ.comp_zpow_ae_eq hT.quasiMeasurePreserving
      (hT.symm T).quasiMeasurePreserving),
    ae_all_iff.2 fun n : ℤ ↦ (hT.toEquiv_zpow n).quasiMeasurePreserving.ae hr] with x hx hrx n
  exact ⟨hx n, hrx n⟩

/-- If `T` preserves the s-finite measure `μ`, and `π` carries `μ` to `ν`, intertwines `T` with `S`
almost everywhere and matches the roofs almost everywhere, then the induced map carries the
suspension measure of `μ` to that of `ν`. -/
theorem measurePreserving_suspensionMap [SFinite μ] (hπ : MeasurePreserving π μ ν)
    (hT : MeasurePreserving T μ μ) (hπT : π ∘ T =ᵐ[μ] S ∘ π) (hr : r =ᵐ[μ] r' ∘ π) :
    MeasurePreserving (suspensionMap h h' π) (suspensionMeasure h μ) (suspensionMeasure h' ν) := by
  have _hsf : SFinite ν := hπ.map_eq ▸ inferInstance
  refine ⟨measurable_suspensionMap hπ.measurable, Measure.ext fun A hA ↦ ?_⟩
  have hprod : MeasurePreserving (Prod.map π (id : ℝ → ℝ)) (μ.prod volume) (ν.prod volume) :=
    hπ.prod (.id _)
  have hU : MeasurableSet {p : Y × ℝ | 0 ≤ p.2 ∧ p.2 < r' p.1} :=
    range_toProd (h := h') ▸ measurableSet_range_toProd
  rw [Measure.map_apply (measurable_suspensionMap hπ.measurable) hA,
    suspensionMeasure_apply_eq_inter, suspensionMeasure_apply_eq_inter,
    ← hprod.measure_preimage ((measurable_proj hA).inter hU).nullMeasurableSet]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_forall_int hT ⟨hπ, hπT⟩ hr)]
    with p hp
  have h0 : r p.1 = r' (π p.1) := by simpa using (hp 0).2
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq, h0]
  rw [← Prod.mk.eta (p := p), suspensionMap_proj hp, Prod.map_apply, id]

/-- **Suspension is functorial for factor maps.** If `T` preserves the s-finite measure `μ`,
a factor map `π` of the bases with `r = r' ∘ π` almost everywhere induces a factor map of the
suspension flows. -/
theorem isFactorMapVAdd_suspensionMap [SFinite μ] (h : IsSuspensionRoof T r)
    (h' : IsSuspensionRoof S r') (hT : MeasurePreserving T μ μ) (hπ : IsFactorMap π T S μ ν)
    (hr : r =ᵐ[μ] r' ∘ π) :
    IsFactorMapVAdd ℝ (suspensionMap h h' π) (suspensionMeasure h μ) (suspensionMeasure h' ν) := by
  refine ⟨measurePreserving_suspensionMap hπ.measurePreserving hT hπ.comp_ae_eq hr, fun t ↦ ?_⟩
  filter_upwards [quasiMeasurePreserving_toProd.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_forall_int hT hπ hr))] with q hq
  exact suspensionMap_vadd hq t

/-- If `π` matches the roofs and `ρ ∘ π = id` almost everywhere, then the maps that `π` and `ρ`
induce on the suspension spaces satisfy the same identity almost everywhere. -/
private theorem suspensionMap_comp_ae_eq_id {ρ : Y → X} (hl : ρ ∘ π =ᵐ[μ] id)
    (hr : r =ᵐ[μ] r' ∘ π) :
    suspensionMap h' h ρ ∘ suspensionMap h h' π =ᵐ[suspensionMeasure h μ] id := by
  filter_upwards [quasiMeasurePreserving_toProd.ae (Measure.quasiMeasurePreserving_fst.ae hl),
    quasiMeasurePreserving_toProd.ae (Measure.quasiMeasurePreserving_fst.ae hr)] with q hq hrq
  rw [comp_apply, suspensionMap_suspensionMap ρ hrq, suspensionMap_def, hq, id_eq,
    Prod.mk.eta, proj_toProd, id_eq]

/-- **Suspension is functorial for isomorphisms mod 0.** If `T` preserves the s-finite measure
`μ`, factor maps of the bases that are inverse to each other almost everywhere and match the roofs
almost everywhere induce an isomorphism mod 0 of the suspension flows. -/
theorem isIsomorphismModNullVAdd_suspensionMap [SFinite μ] (h : IsSuspensionRoof T r)
    (h' : IsSuspensionRoof S r') {ρ : Y → X} (hT : MeasurePreserving T μ μ)
    (hπ : IsFactorMap π T S μ ν) (hρ : IsFactorMap ρ S T ν μ) (hl : ρ ∘ π =ᵐ[μ] id)
    (hr' : π ∘ ρ =ᵐ[ν] id) (hr : r =ᵐ[μ] r' ∘ π) :
    IsIsomorphismModNullVAdd ℝ (suspensionMap h h' π) (suspensionMap h' h ρ)
      (suspensionMeasure h μ) (suspensionMeasure h' ν) := by
  have _hsf : SFinite ν := hπ.measurePreserving.map_eq ▸ inferInstance
  have hS : MeasurePreserving S ν ν := hπ.measurePreserving_target hT S.measurable
  have hrρ : r' =ᵐ[ν] r ∘ ρ := by
    filter_upwards [hρ.measurePreserving.quasiMeasurePreserving.ae hr, hr'] with y hy hy'
    simp only [comp_apply, id] at hy hy' ⊢
    rw [hy, hy']
  exact ⟨isFactorMapVAdd_suspensionMap h h' hT hπ hr, isFactorMapVAdd_suspensionMap h' h hS hρ hrρ,
    suspensionMap_comp_ae_eq_id hl hr, suspensionMap_comp_ae_eq_id hr' hrρ⟩

/-- Isomorphic suspension measures have isomorphic normalisations. -/
theorem isIsomorphicModNullVAdd_suspensionProbability
    (e : IsIsomorphicModNullVAdd ℝ (suspensionMeasure h μ) (suspensionMeasure h' ν)) :
    IsIsomorphicModNullVAdd ℝ (suspensionProbability h μ) (suspensionProbability h' ν) := by
  obtain ⟨f, g, he⟩ := isIsomorphicModNullVAdd_iff.1 e
  have hu : suspensionMeasure h μ univ = suspensionMeasure h' ν univ := by
    simpa using he.isFactorMapVAdd.measurePreserving.measure_preimage
      MeasurableSet.univ.nullMeasurableSet
  rw [suspensionProbability_def, suspensionProbability_def, hu]
  exact e.smul_measure _

/-- **Independence of the realization.** Let `(X, T, μ)` and `(Y, S, ν)` be two realizations,
through measurable embeddings with conull image, of the same system `(Z, R, m)`, where `m` is a
nonzero s-finite measure and `T` preserves `μ`. Let `r` and `r'` be suspension roofs over them that
both represent the function `f` on `Z` almost everywhere. Then the suspension flows are isomorphic
mod 0. This covers the choice of an invariant conull set, changes of the roof on a null set, and the
comparison with the construction over the whole base. -/
theorem isIsomorphicModNullVAdd_suspensionMeasure_of_measurableEmbedding {Z : Type*}
    [MeasurableSpace Z] {m : Measure Z} [SFinite m] [NeZero m] {R : Z → Z}
    {f : Z → ℝ} {i : X → Z} {j : Y → Z} (h : IsSuspensionRoof T r) (h' : IsSuspensionRoof S r')
    (hiE : MeasurableEmbedding i) (hjE : MeasurableEmbedding j)
    (hi : IsFactorMap i T R μ m) (hj : IsFactorMap j S R ν m)
    (hT : MeasurePreserving T μ μ) (hr : r =ᵐ[μ] f ∘ i) (hr' : r' =ᵐ[ν] f ∘ j) :
    IsIsomorphicModNullVAdd ℝ (suspensionMeasure h μ) (suspensionMeasure h' ν) := by
  have _hμ₀ : NeZero μ := hi.measurePreserving.neZero
  have _hν₀ : NeZero ν := hj.measurePreserving.neZero
  have hX : Nonempty X := Measure.nonempty_of_neZero μ
  have hY : Nonempty Y := Measure.nonempty_of_neZero ν
  have hi' := hi.isFactorMap_invFun_of_measurableEmbedding hiE
  have hii := hiE.comp_invFun_ae_eq_id_of_measurePreserving hi.measurePreserving
  have hj' := hj.isFactorMap_invFun_of_measurableEmbedding hjE
  have hjj := hjE.comp_invFun_ae_eq_id_of_measurePreserving hj.measurePreserving
  have _hμ : SFinite μ := hi'.measurePreserving.map_eq ▸ inferInstance
  have hjj' := hi.measurePreserving.quasiMeasurePreserving.ae hjj
  refine (isIsomorphismModNullVAdd_suspensionMap h h' hT (hj'.comp hi) (hi'.comp hj) ?_ ?_
    ?_).isIsomorphicModNullVAdd
  · filter_upwards [hjj'] with x hx
    simp only [comp_apply, id] at hx ⊢
    rw [hx, hiE.leftInverse_invFun]
  · filter_upwards [hj.measurePreserving.quasiMeasurePreserving.ae hii] with y hy
    simp only [comp_apply, id] at hy ⊢
    rw [hy, hjE.leftInverse_invFun]
  · filter_upwards [hjj', hr,
      (hj'.comp hi).measurePreserving.quasiMeasurePreserving.ae hr'] with x hx hx₁ hx₂
    simp only [comp_apply, id] at hx hx₁ hx₂ ⊢
    rw [hx₁, hx₂, hx]

end TauCeti
