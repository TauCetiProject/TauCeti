/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.Factor
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Measure

/-!
# Suspension flows and factor maps of the base

A factor map `π` from the system `(X, T, μ)` to `(Y, S, ν)`, together with roofs `r` over `X` and
`r'` over `Y` with `r = r' ∘ π` almost everywhere, induces the factor map `(x, s) ↦ (π x, s)` of
suspension flows (`TauCeti.isFactorMapVAdd_suspensionMap`). If `π` has an almost-everywhere inverse
which is also a factor map, so does the induced map
(`TauCeti.isIsomorphismModNullVAdd_suspensionMap`).

Consequently the suspension flow depends, up to isomorphism mod null sets, only on the base system
and on the roof modulo null sets
(`TauCeti.isIsomorphicModNullVAdd_suspension_of_measurableEmbedding`): any two realizations of the
base on which a given almost-everywhere defined roof satisfies the hypotheses of the construction
give isomorphic flows.

## Main definitions

* `TauCeti.suspensionMap h h' π`: the map of suspension spaces induced by a map of the bases.

## Main results

* `TauCeti.isFactorMapVAdd_suspensionMap`: functoriality for factor maps.
* `TauCeti.isIsomorphismModNullVAdd_suspensionMap`: functoriality for isomorphisms mod 0.
* `TauCeti.isIsomorphicModNullVAdd_suspension_of_measurableEmbedding`: independence of the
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

/-- Where the roofs agree, the induced map keeps the height. -/
theorem toProd_suspensionMap {q : SuspensionSpace h} (hq : r q.toProd.1 = r' (π q.toProd.1)) :
    (suspensionMap h h' π q).toProd = (π q.toProd.1, q.toProd.2) := by
  rw [suspensionMap_def, proj_eq_mk (n := 0) (by
    simpa using ⟨q.snd_nonneg, hq ▸ q.snd_lt⟩)]
  simp

@[fun_prop]
theorem measurable_suspensionMap (hπ : Measurable π) : Measurable (suspensionMap h h' π) := by
  change Measurable fun q : SuspensionSpace h ↦ proj h' (π q.toProd.1, q.toProd.2)
  fun_prop

/-- If `π` intertwines `T` with `S` and `r = r' ∘ π` along the orbit of `x`, then the induced map of
suspension spaces is computed on the vertical line over `x` before projecting. -/
theorem suspensionMap_proj {x : X}
    (hx : ∀ n : ℤ, π ((T.toEquiv ^ n) x) = (S.toEquiv ^ n) (π x) ∧
      r ((T.toEquiv ^ n) x) = r' (π ((T.toEquiv ^ n) x))) (s : ℝ) :
    suspensionMap h h' π (proj h (x, s)) = proj h' (π x, s) := by
  have hS (n : ℤ) : birkhoffSumInt T.toEquiv r n x = birkhoffSumInt S.toEquiv r' n (π x) := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [birkhoffSumInt_add_one, birkhoffSumInt_add_one, ih, (hx n).2, (hx n).1]
    | pred n ih =>
      have h₁ := birkhoffSumInt_add_one T.toEquiv r (-n - 1) x
      have h₂ := birkhoffSumInt_add_one S.toEquiv r' (-n - 1) (π x)
      rw [sub_add_cancel] at h₁ h₂
      rw [ih, h₂, (hx _).2, (hx _).1] at h₁
      exact (add_right_cancel h₁).symm
  rw [suspensionMap_def, toProd_proj, (hx _).1, hS]
  exact proj_zpow _ _ _

/-- For a factor map `π` with `r = r' ∘ π` almost everywhere, almost every point of the base
satisfies the hypothesis of `TauCeti.suspensionMap_proj`. -/
private theorem ae_forall_int (hT : MeasurePreserving T μ μ) (hπ : IsFactorMap π T S μ ν)
    (hr : r =ᵐ[μ] r' ∘ π) :
    ∀ᵐ x ∂μ, ∀ n : ℤ, π ((T.toEquiv ^ n) x) = (S.toEquiv ^ n) (π x) ∧
      r ((T.toEquiv ^ n) x) = r' (π ((T.toEquiv ^ n) x)) := by
  have hq (n : ℤ) := (measurePreserving_toEquiv_zpow hT n).quasiMeasurePreserving
  filter_upwards [ae_all_iff.2 fun n ↦ (hq n).ae hπ.comp_ae_eq, ae_all_iff.2 fun n ↦ (hq n).ae hr]
    with x hx hrx n
  refine ⟨?_, hrx n⟩
  have hx' (n : ℤ) : π ((T.toEquiv ^ (n + 1)) x) = S (π ((T.toEquiv ^ n) x)) := by
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]
    exact hx n
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [hx', ih, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]; rfl
  | pred n ih =>
    have := hx' (-n - 1)
    rw [sub_add_cancel, ih] at this
    rw [← S.injective.eq_iff, ← this]
    change _ = (S.toEquiv * _) _
    rw [← zpow_one_add]
    congr 2
    ring

/-- The induced map preserves the suspension measures. -/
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
  rw [← Prod.mk.eta (p := p), suspensionMap_proj hp]
  rfl

/-- **Suspension is functorial for factor maps.** A factor map `π` of the bases with `r = r' ∘ π`
almost everywhere induces a factor map of the suspension flows. -/
theorem isFactorMapVAdd_suspensionMap [SFinite μ] (h : IsSuspensionRoof T r)
    (h' : IsSuspensionRoof S r') (hT : MeasurePreserving T μ μ) (hπ : IsFactorMap π T S μ ν)
    (hr : r =ᵐ[μ] r' ∘ π) :
    IsFactorMapVAdd ℝ (suspensionMap h h' π) (suspensionMeasure h μ) (suspensionMeasure h' ν) := by
  refine ⟨measurePreserving_suspensionMap hπ.measurePreserving hT hπ.comp_ae_eq hr, fun t ↦ ?_⟩
  refine (ae_suspensionMeasure_iff hT).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_forall_int hT hπ hr)] with p hp
  change suspensionMap h h' π (t +ᵥ proj h p) = t +ᵥ suspensionMap h h' π (proj h p)
  rw [vadd_proj, suspensionMap_proj hp, ← Prod.mk.eta (p := p), suspensionMap_proj hp, vadd_proj]

/-- **Suspension is functorial for isomorphisms mod 0.** Factor maps of the bases that are inverse
to each other almost everywhere and match the roofs induce an isomorphism mod 0 of the suspension
flows. -/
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
    rw [comp_apply, hy, comp_apply, show π (ρ y) = y from hy']
  refine ⟨isFactorMapVAdd_suspensionMap h h' hT hπ hr, isFactorMapVAdd_suspensionMap h' h hS hρ hrρ,
    (ae_suspensionMeasure_iff hT).2 ?_, (ae_suspensionMeasure_iff hS).2 ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_forall_int hT hπ hr),
      Measure.quasiMeasurePreserving_fst.ae
        (hπ.measurePreserving.quasiMeasurePreserving.ae (ae_forall_int hS hρ hrρ)),
      Measure.quasiMeasurePreserving_fst.ae hl] with p h₁ h₂ h₃
    rw [comp_apply, ← Prod.mk.eta (p := p), suspensionMap_proj h₁, suspensionMap_proj h₂,
      show ρ (π p.1) = p.1 from h₃, id]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_forall_int hS hρ hrρ),
      Measure.quasiMeasurePreserving_fst.ae
        (hρ.measurePreserving.quasiMeasurePreserving.ae (ae_forall_int hT hπ hr)),
      Measure.quasiMeasurePreserving_fst.ae hr'] with p h₁ h₂ h₃
    rw [comp_apply, ← Prod.mk.eta (p := p), suspensionMap_proj h₁, suspensionMap_proj h₂,
      show π (ρ p.1) = p.1 from h₃, id]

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

/-- The left inverse of a factor map that is a measurable embedding is a factor map, and is also a
right inverse almost everywhere. -/
private theorem isFactorMap_invFun {Z : Type*} [MeasurableSpace Z] [Nonempty X] {m : Measure Z}
    {R : Z → Z} {i : X → Z} (hiE : MeasurableEmbedding i) (hi : IsFactorMap i T R μ m) :
    IsFactorMap hiE.invFun R T m μ ∧ i ∘ hiE.invFun =ᵐ[m] id := by
  have hmp : MeasurePreserving hiE.invFun m μ := by
    simpa using (hiE.mod0MeasureIso hi.measurePreserving.map_eq).measurePreserving_invFun
  have hr : i ∘ hiE.invFun =ᵐ[m] id := by
    simpa [comp_def] using (hiE.mod0MeasureIso hi.measurePreserving.map_eq).right_inv_ae
  refine ⟨⟨hmp, ?_⟩, hr⟩
  filter_upwards [hr, hmp.quasiMeasurePreserving.ae hi.comp_ae_eq] with z hz hz'
  have hz : i (hiE.invFun z) = z := hz
  rw [comp_apply, comp_apply, hz] at hz'
  rw [comp_apply, comp_apply, ← hz', hiE.leftInverse_invFun]

/-- **Independence of the realization.** Let `X` and `Y` be two realizations, through measurable
embeddings with conull image, of the same system `(Z, R, m)`, and let `r` and `r'` be suspension
roofs over them that both represent the function `f` on `Z` almost everywhere. Then the suspension
flows are isomorphic mod 0. This covers the choice of an invariant conull set, changes of the roof
on a null set, and the comparison with the construction over the whole base. -/
theorem isIsomorphicModNullVAdd_suspension_of_measurableEmbedding {Z : Type*} [MeasurableSpace Z]
    {m : Measure Z} [SFinite m] [NeZero m] {R : Z → Z} {f : Z → ℝ} {i : X → Z} {j : Y → Z}
    (h : IsSuspensionRoof T r) (h' : IsSuspensionRoof S r')
    (hiE : MeasurableEmbedding i) (hjE : MeasurableEmbedding j)
    (hi : IsFactorMap i T R μ m) (hj : IsFactorMap j S R ν m)
    (hT : MeasurePreserving T μ μ) (hr : r =ᵐ[μ] f ∘ i) (hr' : r' =ᵐ[ν] f ∘ j) :
    IsIsomorphicModNullVAdd ℝ (suspensionMeasure h μ) (suspensionMeasure h' ν) := by
  have hX : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    exact NeZero.ne m (by rw [← hi.measurePreserving.map_eq, Measure.eq_zero_of_isEmpty μ,
      Measure.map_zero])
  have hY : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    exact NeZero.ne m (by rw [← hj.measurePreserving.map_eq, Measure.eq_zero_of_isEmpty ν,
      Measure.map_zero])
  obtain ⟨hi', hii⟩ := isFactorMap_invFun hiE hi
  obtain ⟨hj', hjj⟩ := isFactorMap_invFun hjE hj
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
