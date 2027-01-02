/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Topology.Sym.MatchingDistance
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Differentiability of multiple-valued maps

A `Q`-valued map `u : E → Sym H Q` between seminormed spaces over a nontrivially normed field `𝕜`
is *differentiable* at `x` when its values near `x` are approximated to first order, for Almgren's
matching distance `Sym.qDist`, by `Q` affine maps through the points of `u x`. The affine maps are
recorded, without order, by a *first jet* of `u` at `x`: an unordered `Q`-tuple `J` of pairs
`(v, L)` of a value `v` of `u x` and a continuous linear map `L : E →L[𝕜] H`. The map is *strongly
differentiable* at `x` when it has a first jet with equal linear parts at equal values. This is the
notion De Lellis and Spadaro call differentiability, and Almgren strong affine approximability;
the `Q`-valued Rademacher theorem yields strong differentiability almost everywhere. In Lean, equal
linear parts at equal values means that `Prod.fst` is injective on the set of pairs in the jet.

The two notions differ where values coincide: `x ↦ {x, -x}` is differentiable at `0`, with a first
jet `{(0, id), (0, -id)}`, and is not strongly differentiable there. They agree at points with `Q`
distinct values (`TauCeti.IsQDifferentiableWithinAt.isQStronglyDifferentiableWithinAt_of_nodup`).

As for Fréchet derivatives, each notion comes in a version within a set `s`.

## Main definitions

* `TauCeti.HasQJetWithinAt`, `TauCeti.HasQJetAt`: `J` is a first jet of `u` at `x`.
* `TauCeti.IsQDifferentiableWithinAt`, `TauCeti.IsQDifferentiableAt`: `u` has a first jet.
* `TauCeti.IsQStronglyDifferentiableWithinAt`, `TauCeti.IsQStronglyDifferentiableAt`: `u` has a
  first jet with equal linear parts at equal values.

## Main results

* `TauCeti.isQDifferentiableAt_iff`, `TauCeti.isQStronglyDifferentiableAt_iff`: differentiability
  and strong differentiability in terms of an ordering of the values and linear maps `L j`.
* `TauCeti.HasQJetAt.append`: first jets of concatenations.
* `TauCeti.hasQJetAt_ofFn`: a tuple of differentiable maps has the expected tuple as a first jet.
* `TauCeti.hasQJetAt_oneEquiv_iff`: for a map `f` into `H`, the one-point tuple of `(f x, f')` is
  a first jet at `x` of the one-valued map `fun y ↦ Sym.oneEquiv (f y)` exactly when `f'` is a
  Fréchet derivative of `f` at `x`.
* `TauCeti.HasQJetAt.continuousAt`: a map with a first jet at `x` is continuous at `x`.

## References

* C. De Lellis, E. N. Spadaro, *Q-valued functions revisited*, Mem. Amer. Math. Soc. 211 (2011),
  no. 991, Definition 1.9 and Remark 1.10.
-/

public section

open Asymptotics Filter Set Sym
open scoped Topology

namespace TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H] {Q K L : ℕ} {u v : E → Sym H Q}
  {J : Sym (H × (E →L[𝕜] H)) Q} {s t : Set E} {x : E}

/-! ### First jets -/

/-- `J` is a first jet of the `Q`-valued map `u` at `x` within `s`: its first components are the
values of `u` at `x`, and the affine maps `y ↦ p.1 + p.2 (y - x)`, `p ∈ J`, approximate the values
of `u` at `y ∈ s` to first order as `y → x`. -/
def HasQJetWithinAt (u : E → Sym H Q) (J : Sym (H × (E →L[𝕜] H)) Q) (s : Set E) (x : E) : Prop :=
  J.map Prod.fst = u x ∧
    (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝[s] x] fun y ↦ y - x

/-- `J` is a first jet of the `Q`-valued map `u` at `x`. -/
def HasQJetAt (u : E → Sym H Q) (J : Sym (H × (E →L[𝕜] H)) Q) (x : E) : Prop :=
  HasQJetWithinAt u J univ x

theorem hasQJetWithinAt_iff :
    HasQJetWithinAt u J s x ↔ J.map Prod.fst = u x ∧
      (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝[s] x] fun y ↦ y - x :=
  .rfl

@[simp]
theorem hasQJetWithinAt_univ : HasQJetWithinAt u J univ x ↔ HasQJetAt u J x :=
  .rfl

theorem hasQJetAt_iff :
    HasQJetAt u J x ↔ J.map Prod.fst = u x ∧
      (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝 x] fun y ↦ y - x := by
  rw [← hasQJetWithinAt_univ, hasQJetWithinAt_iff, nhdsWithin_univ]

/-- A family of pairs `(a i, A i)` is a first jet of `u` at `x` within `s` exactly when the `a i`
are the values of `u` at `x` and the affine maps `y ↦ a i + A i (y - x)` approximate `u` to first
order at `x` within `s`. -/
theorem hasQJetWithinAt_ofFn_iff {a : Fin Q → H} {A : Fin Q → E →L[𝕜] H} :
    HasQJetWithinAt u (ofFn fun i ↦ (a i, A i)) s x ↔ ofFn a = u x ∧
      (fun y ↦ qDist (u y) (ofFn fun i ↦ a i + A i (y - x))) =o[𝓝[s] x] fun y ↦ y - x := by
  simp only [hasQJetWithinAt_iff, map_ofFn, Function.comp_def]

/-- The first components of a first jet are the values of the map. -/
@[grind →]
theorem HasQJetWithinAt.map_fst (h : HasQJetWithinAt u J s x) : J.map Prod.fst = u x :=
  h.1

/-- A first jet approximates the map to first order. -/
theorem HasQJetWithinAt.isLittleO (h : HasQJetWithinAt u J s x) :
    (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝[s] x] fun y ↦ y - x :=
  h.2

/-- The first components of a first jet are the values of the map. -/
@[grind →]
theorem HasQJetAt.map_fst (h : HasQJetAt u J x) : J.map Prod.fst = u x :=
  (hasQJetAt_iff.1 h).1

/-- A first jet approximates the map to first order. -/
theorem HasQJetAt.isLittleO (h : HasQJetAt u J x) :
    (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝 x] fun y ↦ y - x :=
  (hasQJetAt_iff.1 h).2

theorem HasQJetWithinAt.mono_of_mem_nhdsWithin (h : HasQJetWithinAt u J t x) (hst : t ∈ 𝓝[s] x) :
    HasQJetWithinAt u J s x :=
  ⟨h.1, h.2.mono (nhdsWithin_le_of_mem hst)⟩

theorem HasQJetWithinAt.mono (h : HasQJetWithinAt u J t x) (hst : s ⊆ t) :
    HasQJetWithinAt u J s x :=
  ⟨h.1, h.2.mono (nhdsWithin_mono x hst)⟩

theorem HasQJetAt.hasQJetWithinAt (h : HasQJetAt u J x) : HasQJetWithinAt u J s x :=
  (hasQJetWithinAt_univ.2 h).mono (subset_univ s)

theorem HasQJetWithinAt.hasQJetAt (h : HasQJetWithinAt u J s x) (hs : s ∈ 𝓝 x) :
    HasQJetAt u J x :=
  hasQJetWithinAt_univ.1 (h.mono_of_mem_nhdsWithin (by rwa [nhdsWithin_univ]))

/-- Maps that agree at `x`, and whose matching distance at `y` is `o(‖y - x‖)` as `y → x` within
`s`, have the same first jets at `x` within `s`. -/
theorem HasQJetWithinAt.congr_of_isLittleO (h : HasQJetWithinAt u J s x)
    (hv : (fun y ↦ qDist (v y) (u y)) =o[𝓝[s] x] fun y ↦ y - x) (hx : v x = u x) :
    HasQJetWithinAt v J s x := by
  refine ⟨h.1.trans hx.symm, (IsBigO.of_norm_le fun y ↦ ?_).trans_isLittleO (hv.add h.2)⟩
  rw [Real.norm_of_nonneg (qDist_nonneg _ _)]
  exact qDist_triangle _ _ _

/-- Maps that agree at `x`, and whose matching distance at `y` is `o(‖y - x‖)` as `y → x`, have the
same first jets at `x`. -/
theorem HasQJetAt.congr_of_isLittleO (h : HasQJetAt u J x)
    (hv : (fun y ↦ qDist (v y) (u y)) =o[𝓝 x] fun y ↦ y - x) (hx : v x = u x) :
    HasQJetAt v J x :=
  hasQJetWithinAt_univ.1 (h.hasQJetWithinAt.congr_of_isLittleO (by rwa [nhdsWithin_univ]) hx)

/-- Maps that agree at `x` and near `x` within `s` have the same first jets at `x` within `s`. -/
theorem HasQJetWithinAt.congr_of_eventuallyEq (h : HasQJetWithinAt u J s x)
    (hv : v =ᶠ[𝓝[s] x] u) (hx : v x = u x) : HasQJetWithinAt v J s x :=
  h.congr_of_isLittleO
    ((isLittleO_zero _ _).congr' (hv.mono fun y hy ↦ by simp only [hy, qDist_self]) .rfl) hx

/-- Maps that agree on `s` and at `x` have the same first jets at `x` within `s`. -/
theorem HasQJetWithinAt.congr (h : HasQJetWithinAt u J s x) (hs : ∀ y ∈ s, v y = u y)
    (hx : v x = u x) : HasQJetWithinAt v J s x :=
  h.congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono hs) hx

/-- Maps that agree near `x` have the same first jets at `x`. -/
theorem HasQJetAt.congr_of_eventuallyEq (h : HasQJetAt u J x) (hv : v =ᶠ[𝓝 x] u) :
    HasQJetAt v J x :=
  hasQJetWithinAt_univ.1
    (h.hasQJetWithinAt.congr_of_eventuallyEq (by rwa [nhdsWithin_univ]) hv.eq_of_nhds)

/-- A map with a first jet at `x` within `s` is continuous at `x` within `s`. -/
theorem HasQJetWithinAt.continuousWithinAt (h : HasQJetWithinAt u J s x) :
    ContinuousWithinAt u s x := by
  obtain ⟨p, rfl⟩ := ofFn_surjective J
  have hv := h.map_fst
  have hA : Tendsto (fun y ↦ (ofFn p).map fun q ↦ q.1 + q.2 (y - x)) (𝓝[s] x) (𝓝 (u x)) := by
    simp only [map_ofFn, Function.comp_def] at hv ⊢
    have hc : Continuous fun y ↦ ofFn fun i ↦ (p i).1 + (p i).2 (y - x) :=
      continuous_ofFn.comp (by fun_prop)
    simpa only [sub_self, _root_.map_zero, add_zero, hv] using
      (hc.tendsto x).mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun y ↦ ‖y - x‖) (𝓝[s] x) (𝓝 0) := by
    have hc : Continuous fun y ↦ ‖y - x‖ := by fun_prop
    simpa only [sub_self, norm_zero] using (hc.tendsto x).mono_left nhdsWithin_le_nhds
  have hu := h.isLittleO.norm_right.trans_tendsto hx
  simp only [← dist_eq_qDist, dist_comm (u _)] at hu
  exact hA.congr_dist hu

/-- A map with a first jet at `x` is continuous at `x`. -/
theorem HasQJetAt.continuousAt (h : HasQJetAt u J x) : ContinuousAt u x :=
  (continuousWithinAt_univ _ _).1 h.hasQJetWithinAt.continuousWithinAt

/-- For `Q = 0` every jet of no pairs is a first jet. -/
@[simp]
theorem hasQJetWithinAt_of_card_zero (u : E → Sym H 0) (J : Sym (H × (E →L[𝕜] H)) 0) (s : Set E)
    (x : E) : HasQJetWithinAt u J s x := by
  refine hasQJetWithinAt_iff.2 ⟨Subsingleton.elim _ _, ?_⟩
  simpa only [qDist_eq_zero_of_card_zero] using isLittleO_zero _ _

/-- For `Q = 0` every jet of no pairs is a first jet. -/
@[simp]
theorem hasQJetAt_of_card_zero (u : E → Sym H 0) (J : Sym (H × (E →L[𝕜] H)) 0) (x : E) :
    HasQJetAt u J x :=
  hasQJetWithinAt_univ.1 (hasQJetWithinAt_of_card_zero u J univ x)

/-- Transport along an equality of lengths carries first jets to first jets. -/
@[simp]
theorem hasQJetWithinAt_cast_iff (h : Q = K) :
    HasQJetWithinAt (fun y ↦ Sym.cast h (u y)) (Sym.cast h J) s x ↔ HasQJetWithinAt u J s x := by
  subst h
  simp only [Sym.cast_rfl]

/-- Transport along an equality of lengths carries first jets to first jets. -/
@[simp]
theorem hasQJetAt_cast_iff (h : Q = K) :
    HasQJetAt (fun y ↦ Sym.cast h (u y)) (Sym.cast h J) x ↔ HasQJetAt u J x := by
  simp only [← hasQJetWithinAt_univ, hasQJetWithinAt_cast_iff]

/-- **First jets of concatenations.** The concatenation of first jets of `u` and `v` at `x` within
`s` is a first jet of the concatenation of `u` and `v` at `x` within `s`. -/
theorem HasQJetWithinAt.append {u : E → Sym H K} {v : E → Sym H L}
    {J : Sym (H × (E →L[𝕜] H)) K} {J' : Sym (H × (E →L[𝕜] H)) L}
    (hu : HasQJetWithinAt u J s x) (hv : HasQJetWithinAt v J' s x) :
    HasQJetWithinAt (fun y ↦ (u y).append (v y)) (J.append J') s x := by
  refine ⟨by rw [map_append, hu.1, hv.1],
    (IsBigO.of_norm_le fun y ↦ ?_).trans_isLittleO (hu.2.add hv.2)⟩
  rw [Real.norm_of_nonneg (qDist_nonneg _ _), map_append]
  exact qDist_append_append_le _ _ _ _

/-- **First jets of concatenations.** The concatenation of first jets of `u` and `v` at `x` is a
first jet of the concatenation of `u` and `v` at `x`. -/
theorem HasQJetAt.append {u : E → Sym H K} {v : E → Sym H L} {J : Sym (H × (E →L[𝕜] H)) K}
    {J' : Sym (H × (E →L[𝕜] H)) L} (hu : HasQJetAt u J x) (hv : HasQJetAt v J' x) :
    HasQJetAt (fun y ↦ (u y).append (v y)) (J.append J') x :=
  hasQJetWithinAt_univ.1 (hu.hasQJetWithinAt.append hv.hasQJetWithinAt)

/-- **First jets of tuples of differentiable maps.** If each sheet `f i` has derivative `f' i` at
`x` within `s`, the unordered tuple of the sheets has first jet `{(f i x, f' i)}` at `x` within
`s`. -/
theorem hasQJetWithinAt_ofFn {f : Fin Q → E → H} {f' : Fin Q → E →L[𝕜] H}
    (h : ∀ i, HasFDerivWithinAt (f i) (f' i) s x) :
    HasQJetWithinAt (fun y ↦ ofFn fun i ↦ f i y) (ofFn fun i ↦ (f i x, f' i)) s x := by
  refine ⟨by simp only [map_ofFn, Function.comp_def], ?_⟩
  have hpi : (fun y i ↦ f i y - f i x - f' i (y - x)) =o[𝓝[s] x] fun y ↦ y - x :=
    isLittleO_pi.2 fun i ↦ (h i).isLittleO
  refine (IsBigO.of_norm_le fun y ↦ ?_).trans_isLittleO
    (((PiLp.continuousLinearEquiv 2 𝕜 fun _ : Fin Q ↦ H).symm.isBigO_comp _ _).trans_isLittleO
      hpi).norm_left
  rw [Real.norm_of_nonneg (qDist_nonneg _ _), map_ofFn]
  refine (qDist_ofFn_le _ _).trans_eq ?_
  rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.coe_symm_continuousLinearEquiv]
  congr 2
  ext i
  simp [sub_sub]

/-- **First jets of tuples of differentiable maps.** If each sheet `f i` has derivative `f' i` at
`x`, the unordered tuple of the sheets has first jet `{(f i x, f' i)}` at `x`. -/
theorem hasQJetAt_ofFn {f : Fin Q → E → H} {f' : Fin Q → E →L[𝕜] H}
    (h : ∀ i, HasFDerivAt (f i) (f' i) x) :
    HasQJetAt (fun y ↦ ofFn fun i ↦ f i y) (ofFn fun i ↦ (f i x, f' i)) x :=
  hasQJetWithinAt_univ.1 (hasQJetWithinAt_ofFn fun i ↦ (h i).hasFDerivWithinAt)

/-- For `Q = 1`, the one-point tuple of `(f x, f')` is a first jet of `fun y ↦ Sym.oneEquiv (f y)`
at `x` within `s` exactly when `f'` is a Fréchet derivative of the map `f` at `x` within `s`. -/
@[simp↓]
theorem hasQJetWithinAt_oneEquiv_iff {f : E → H} {f' : E →L[𝕜] H} :
    HasQJetWithinAt (fun y ↦ oneEquiv (f y)) (oneEquiv (f x, f')) s x ↔
      HasFDerivWithinAt f f' s x := by
  simp only [hasQJetWithinAt_iff, map_oneEquiv, qDist_oneEquiv, true_and, dist_eq_norm,
    abs_norm, hasFDerivWithinAt_iff_isLittleO, isLittleO_norm_left, sub_add_eq_sub_sub]

/-- For `Q = 1`, the one-point tuple of `(f x, f')` is a first jet of `fun y ↦ Sym.oneEquiv (f y)`
at `x` exactly when `f'` is a Fréchet derivative of the map `f` at `x`. -/
@[simp↓]
theorem hasQJetAt_oneEquiv_iff {f : E → H} {f' : E →L[𝕜] H} :
    HasQJetAt (fun y ↦ oneEquiv (f y)) (oneEquiv (f x, f')) x ↔ HasFDerivAt f f' x := by
  rw [← hasQJetWithinAt_univ, hasQJetWithinAt_oneEquiv_iff, hasFDerivWithinAt_univ]

/-! ### Differentiability -/

variable (𝕜) in
/-- The `Q`-valued map `u` is differentiable at `x` within `s`: it has a first jet there, whose
linear parts at coinciding values may differ. -/
def IsQDifferentiableWithinAt (u : E → Sym H Q) (s : Set E) (x : E) : Prop :=
  ∃ J : Sym (H × (E →L[𝕜] H)) Q, HasQJetWithinAt u J s x

variable (𝕜) in
/-- The `Q`-valued map `u` is differentiable at `x`: it has a first jet there, whose linear parts at
coinciding values may differ. -/
def IsQDifferentiableAt (u : E → Sym H Q) (x : E) : Prop :=
  IsQDifferentiableWithinAt 𝕜 u univ x

variable (𝕜) in
/-- The `Q`-valued map `u` is strongly differentiable at `x` within `s`: it has a first jet there
with equal linear parts at equal values. -/
def IsQStronglyDifferentiableWithinAt (u : E → Sym H Q) (s : Set E) (x : E) : Prop :=
  ∃ J : Sym (H × (E →L[𝕜] H)) Q, HasQJetWithinAt u J s x ∧
    {p | p ∈ J}.InjOn Prod.fst

variable (𝕜) in
/-- The `Q`-valued map `u` is strongly differentiable at `x`: it has a first jet there with equal
linear parts at equal values (De Lellis–Spadaro, Definition 1.9). -/
def IsQStronglyDifferentiableAt (u : E → Sym H Q) (x : E) : Prop :=
  IsQStronglyDifferentiableWithinAt 𝕜 u univ x

/-- A map is differentiable at `x` within `s` exactly when it has a first jet there. -/
theorem isQDifferentiableWithinAt_iff_exists_hasQJetWithinAt :
    IsQDifferentiableWithinAt 𝕜 u s x ↔
      ∃ J : Sym (H × (E →L[𝕜] H)) Q, HasQJetWithinAt u J s x :=
  .rfl

/-- A map is differentiable at `x` exactly when it has a first jet there. -/
theorem isQDifferentiableAt_iff_exists_hasQJetAt :
    IsQDifferentiableAt 𝕜 u x ↔ ∃ J : Sym (H × (E →L[𝕜] H)) Q, HasQJetAt u J x :=
  .rfl

/-- A map is strongly differentiable at `x` within `s` exactly when it has a first jet there with
equal linear parts at equal values. For the form with an ordering of the values see
`TauCeti.isQStronglyDifferentiableWithinAt_iff`. -/
theorem isQStronglyDifferentiableWithinAt_iff_exists_hasQJetWithinAt :
    IsQStronglyDifferentiableWithinAt 𝕜 u s x ↔
      ∃ J : Sym (H × (E →L[𝕜] H)) Q, HasQJetWithinAt u J s x ∧
        {p | p ∈ J}.InjOn Prod.fst :=
  .rfl

/-- A map is strongly differentiable at `x` exactly when it has a first jet there with equal linear
parts at equal values. For the form with an ordering of the values see
`TauCeti.isQStronglyDifferentiableAt_iff`. -/
theorem isQStronglyDifferentiableAt_iff_exists_hasQJetAt :
    IsQStronglyDifferentiableAt 𝕜 u x ↔
      ∃ J : Sym (H × (E →L[𝕜] H)) Q, HasQJetAt u J x ∧
        {p | p ∈ J}.InjOn Prod.fst :=
  .rfl

@[simp]
theorem isQDifferentiableWithinAt_univ :
    IsQDifferentiableWithinAt 𝕜 u univ x ↔ IsQDifferentiableAt 𝕜 u x :=
  .rfl

@[simp]
theorem isQStronglyDifferentiableWithinAt_univ :
    IsQStronglyDifferentiableWithinAt 𝕜 u univ x ↔ IsQStronglyDifferentiableAt 𝕜 u x :=
  .rfl

theorem IsQDifferentiableWithinAt.mono_of_mem_nhdsWithin (h : IsQDifferentiableWithinAt 𝕜 u t x)
    (hst : t ∈ 𝓝[s] x) : IsQDifferentiableWithinAt 𝕜 u s x :=
  h.imp fun _ hJ ↦ hJ.mono_of_mem_nhdsWithin hst

theorem IsQDifferentiableWithinAt.mono (h : IsQDifferentiableWithinAt 𝕜 u t x) (hst : s ⊆ t) :
    IsQDifferentiableWithinAt 𝕜 u s x :=
  h.imp fun _ hJ ↦ hJ.mono hst

theorem IsQDifferentiableAt.isQDifferentiableWithinAt (h : IsQDifferentiableAt 𝕜 u x) :
    IsQDifferentiableWithinAt 𝕜 u s x :=
  (isQDifferentiableWithinAt_univ.2 h).mono (subset_univ s)

theorem IsQDifferentiableWithinAt.isQDifferentiableAt (h : IsQDifferentiableWithinAt 𝕜 u s x)
    (hs : s ∈ 𝓝 x) : IsQDifferentiableAt 𝕜 u x :=
  isQDifferentiableWithinAt_univ.1 (h.mono_of_mem_nhdsWithin (by rwa [nhdsWithin_univ]))

/-- Differentiability at `x` within `s` depends only on the value at `x` and the values near `x`
within `s`. -/
theorem IsQDifferentiableWithinAt.congr_of_eventuallyEq (h : IsQDifferentiableWithinAt 𝕜 u s x)
    (hv : v =ᶠ[𝓝[s] x] u) (hx : v x = u x) : IsQDifferentiableWithinAt 𝕜 v s x :=
  h.imp fun _ hJ ↦ hJ.congr_of_eventuallyEq hv hx

/-- Differentiability at `x` depends only on the values near `x`. -/
theorem IsQDifferentiableAt.congr_of_eventuallyEq (h : IsQDifferentiableAt 𝕜 u x)
    (hv : v =ᶠ[𝓝 x] u) : IsQDifferentiableAt 𝕜 v x :=
  isQDifferentiableWithinAt_univ.1
    (h.isQDifferentiableWithinAt.congr_of_eventuallyEq (by rwa [nhdsWithin_univ]) hv.eq_of_nhds)

/-- Maps that agree on `s` and at `x` are differentiable at `x` within `s` together. -/
theorem IsQDifferentiableWithinAt.congr (h : IsQDifferentiableWithinAt 𝕜 u s x)
    (hs : ∀ y ∈ s, v y = u y) (hx : v x = u x) : IsQDifferentiableWithinAt 𝕜 v s x :=
  h.imp fun _ hJ ↦ hJ.congr hs hx

/-- A map that is differentiable at `x` within `s` is continuous at `x` within `s`. -/
theorem IsQDifferentiableWithinAt.continuousWithinAt (h : IsQDifferentiableWithinAt 𝕜 u s x) :
    ContinuousWithinAt u s x :=
  let ⟨_, hJ⟩ := h
  hJ.continuousWithinAt

/-- A map that is differentiable at `x` is continuous at `x`. -/
theorem IsQDifferentiableAt.continuousAt (h : IsQDifferentiableAt 𝕜 u x) : ContinuousAt u x :=
  (continuousWithinAt_univ _ _).1 h.isQDifferentiableWithinAt.continuousWithinAt

/-- The concatenation of two maps that are differentiable at `x` within `s` is differentiable at `x`
within `s`, also when they have common values at `x`. -/
theorem IsQDifferentiableWithinAt.append {u : E → Sym H K} {v : E → Sym H L}
    (hu : IsQDifferentiableWithinAt 𝕜 u s x) (hv : IsQDifferentiableWithinAt 𝕜 v s x) :
    IsQDifferentiableWithinAt 𝕜 (fun y ↦ (u y).append (v y)) s x :=
  let ⟨_, hJ⟩ := hu
  let ⟨_, hJ'⟩ := hv
  ⟨_, hJ.append hJ'⟩

/-- The concatenation of two maps that are differentiable at `x` is differentiable at `x`, also when
they have common values at `x`. -/
theorem IsQDifferentiableAt.append {u : E → Sym H K} {v : E → Sym H L}
    (hu : IsQDifferentiableAt 𝕜 u x) (hv : IsQDifferentiableAt 𝕜 v x) :
    IsQDifferentiableAt 𝕜 (fun y ↦ (u y).append (v y)) x :=
  isQDifferentiableWithinAt_univ.1
    (hu.isQDifferentiableWithinAt.append hv.isQDifferentiableWithinAt)

/-- A first jet at `x` within `s` with equal linear parts at equal values makes the map strongly
differentiable at `x` within `s`. -/
theorem HasQJetWithinAt.isQStronglyDifferentiableWithinAt (h : HasQJetWithinAt u J s x)
    (hJ : {p | p ∈ J}.InjOn Prod.fst) : IsQStronglyDifferentiableWithinAt 𝕜 u s x :=
  ⟨J, h, hJ⟩

/-- A map with a first jet at `x` within `s` is differentiable at `x` within `s`. -/
@[grind →]
theorem HasQJetWithinAt.isQDifferentiableWithinAt (h : HasQJetWithinAt u J s x) :
    IsQDifferentiableWithinAt 𝕜 u s x :=
  ⟨J, h⟩

/-- A first jet at `x` with equal linear parts at equal values makes the map strongly differentiable
at `x`. -/
theorem HasQJetAt.isQStronglyDifferentiableAt (h : HasQJetAt u J x)
    (hJ : {p | p ∈ J}.InjOn Prod.fst) : IsQStronglyDifferentiableAt 𝕜 u x :=
  isQStronglyDifferentiableAt_iff_exists_hasQJetAt.2 ⟨J, h, hJ⟩

/-- A map with a first jet at `x` is differentiable at `x`. -/
@[grind →]
theorem HasQJetAt.isQDifferentiableAt (h : HasQJetAt u J x) : IsQDifferentiableAt 𝕜 u x :=
  isQDifferentiableAt_iff_exists_hasQJetAt.2 ⟨J, h⟩

/-- Strong differentiability implies differentiability. -/
@[grind →]
theorem IsQStronglyDifferentiableWithinAt.isQDifferentiableWithinAt
    (h : IsQStronglyDifferentiableWithinAt 𝕜 u s x) : IsQDifferentiableWithinAt 𝕜 u s x :=
  h.imp fun _ hJ ↦ hJ.1

/-- Strong differentiability implies differentiability. -/
@[grind →]
theorem IsQStronglyDifferentiableAt.isQDifferentiableAt (h : IsQStronglyDifferentiableAt 𝕜 u x) :
    IsQDifferentiableAt 𝕜 u x :=
  isQDifferentiableWithinAt_univ.1
    (isQStronglyDifferentiableWithinAt_univ.2 h).isQDifferentiableWithinAt

/-- At a point where the `Q` values are distinct, differentiability and strong differentiability
coincide. -/
theorem IsQDifferentiableWithinAt.isQStronglyDifferentiableWithinAt_of_nodup
    (h : IsQDifferentiableWithinAt 𝕜 u s x) (hx : (u x : Multiset H).Nodup) :
    IsQStronglyDifferentiableWithinAt 𝕜 u s x := by
  obtain ⟨J, hJ⟩ := h
  rw [← hJ.map_fst, Sym.coe_map] at hx
  exact ⟨J, hJ, fun p hp q hq hpq ↦ Multiset.inj_on_of_nodup_map hx p hp q hq hpq⟩

/-- At a point where the `Q` values are distinct, differentiability and strong differentiability
coincide. -/
theorem IsQDifferentiableAt.isQStronglyDifferentiableAt_of_nodup (h : IsQDifferentiableAt 𝕜 u x)
    (hx : (u x : Multiset H).Nodup) : IsQStronglyDifferentiableAt 𝕜 u x :=
  isQStronglyDifferentiableWithinAt_univ.1
    (h.isQDifferentiableWithinAt.isQStronglyDifferentiableWithinAt_of_nodup hx)

theorem IsQStronglyDifferentiableWithinAt.mono_of_mem_nhdsWithin
    (h : IsQStronglyDifferentiableWithinAt 𝕜 u t x) (hst : t ∈ 𝓝[s] x) :
    IsQStronglyDifferentiableWithinAt 𝕜 u s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.mono_of_mem_nhdsWithin hst, hJ.2⟩

theorem IsQStronglyDifferentiableWithinAt.mono (h : IsQStronglyDifferentiableWithinAt 𝕜 u t x)
    (hst : s ⊆ t) : IsQStronglyDifferentiableWithinAt 𝕜 u s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.mono hst, hJ.2⟩

theorem IsQStronglyDifferentiableAt.isQStronglyDifferentiableWithinAt
    (h : IsQStronglyDifferentiableAt 𝕜 u x) : IsQStronglyDifferentiableWithinAt 𝕜 u s x :=
  (isQStronglyDifferentiableWithinAt_univ.2 h).mono (subset_univ s)

theorem IsQStronglyDifferentiableWithinAt.isQStronglyDifferentiableAt
    (h : IsQStronglyDifferentiableWithinAt 𝕜 u s x) (hs : s ∈ 𝓝 x) :
    IsQStronglyDifferentiableAt 𝕜 u x :=
  isQStronglyDifferentiableWithinAt_univ.1 (h.mono_of_mem_nhdsWithin (by rwa [nhdsWithin_univ]))

/-- Strong differentiability at `x` within `s` depends only on the value at `x` and the values near
`x` within `s`. -/
theorem IsQStronglyDifferentiableWithinAt.congr_of_eventuallyEq
    (h : IsQStronglyDifferentiableWithinAt 𝕜 u s x) (hv : v =ᶠ[𝓝[s] x] u) (hx : v x = u x) :
    IsQStronglyDifferentiableWithinAt 𝕜 v s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.congr_of_eventuallyEq hv hx, hJ.2⟩

/-- Strong differentiability at `x` depends only on the values near `x`. -/
theorem IsQStronglyDifferentiableAt.congr_of_eventuallyEq (h : IsQStronglyDifferentiableAt 𝕜 u x)
    (hv : v =ᶠ[𝓝 x] u) : IsQStronglyDifferentiableAt 𝕜 v x :=
  isQStronglyDifferentiableWithinAt_univ.1
    (h.isQStronglyDifferentiableWithinAt.congr_of_eventuallyEq (by rwa [nhdsWithin_univ])
      hv.eq_of_nhds)

/-- Maps that agree on `s` and at `x` are strongly differentiable at `x` within `s` together. -/
theorem IsQStronglyDifferentiableWithinAt.congr (h : IsQStronglyDifferentiableWithinAt 𝕜 u s x)
    (hs : ∀ y ∈ s, v y = u y) (hx : v x = u x) : IsQStronglyDifferentiableWithinAt 𝕜 v s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.congr hs hx, hJ.2⟩

/-- For `Q = 0` every map is strongly differentiable. -/
@[simp]
theorem isQStronglyDifferentiableWithinAt_of_card_zero (u : E → Sym H 0) (s : Set E) (x : E) :
    IsQStronglyDifferentiableWithinAt 𝕜 u s x :=
  (hasQJetWithinAt_of_card_zero u .nil s x).isQStronglyDifferentiableWithinAt fun _ hp ↦
    absurd hp (Sym.notMem_nil _)

/-- For `Q = 0` every map is strongly differentiable. -/
@[simp]
theorem isQStronglyDifferentiableAt_of_card_zero (u : E → Sym H 0) (x : E) :
    IsQStronglyDifferentiableAt 𝕜 u x :=
  isQStronglyDifferentiableWithinAt_univ.1 (isQStronglyDifferentiableWithinAt_of_card_zero u univ x)

/-- For `Q = 0` every map is differentiable. -/
@[simp]
theorem isQDifferentiableWithinAt_of_card_zero (u : E → Sym H 0) (s : Set E) (x : E) :
    IsQDifferentiableWithinAt 𝕜 u s x :=
  (isQStronglyDifferentiableWithinAt_of_card_zero u s x).isQDifferentiableWithinAt

/-- For `Q = 0` every map is differentiable. -/
@[simp]
theorem isQDifferentiableAt_of_card_zero (u : E → Sym H 0) (x : E) : IsQDifferentiableAt 𝕜 u x :=
  isQDifferentiableWithinAt_univ.1 (isQDifferentiableWithinAt_of_card_zero u univ x)

/-- Transport along an equality of lengths does not affect differentiability. -/
@[simp]
theorem isQDifferentiableWithinAt_cast_iff (h : Q = K) :
    IsQDifferentiableWithinAt 𝕜 (fun y ↦ Sym.cast h (u y)) s x ↔
      IsQDifferentiableWithinAt 𝕜 u s x := by
  subst h
  simp only [Sym.cast_rfl]

/-- Transport along an equality of lengths does not affect differentiability. -/
@[simp]
theorem isQDifferentiableAt_cast_iff (h : Q = K) :
    IsQDifferentiableAt 𝕜 (fun y ↦ Sym.cast h (u y)) x ↔ IsQDifferentiableAt 𝕜 u x := by
  simp only [← isQDifferentiableWithinAt_univ, isQDifferentiableWithinAt_cast_iff]

/-- Transport along an equality of lengths does not affect strong differentiability. -/
@[simp]
theorem isQStronglyDifferentiableWithinAt_cast_iff (h : Q = K) :
    IsQStronglyDifferentiableWithinAt 𝕜 (fun y ↦ Sym.cast h (u y)) s x ↔
      IsQStronglyDifferentiableWithinAt 𝕜 u s x := by
  subst h
  simp only [Sym.cast_rfl]

/-- Transport along an equality of lengths does not affect strong differentiability. -/
@[simp]
theorem isQStronglyDifferentiableAt_cast_iff (h : Q = K) :
    IsQStronglyDifferentiableAt 𝕜 (fun y ↦ Sym.cast h (u y)) x ↔
      IsQStronglyDifferentiableAt 𝕜 u x := by
  simp only [← isQStronglyDifferentiableWithinAt_univ, isQStronglyDifferentiableWithinAt_cast_iff]

/-- The concatenation of two maps that are strongly differentiable at `x` within `s` and have no
common value at `x` is strongly differentiable at `x` within `s`. -/
theorem IsQStronglyDifferentiableWithinAt.append {u : E → Sym H K} {v : E → Sym H L}
    (hu : IsQStronglyDifferentiableWithinAt 𝕜 u s x)
    (hv : IsQStronglyDifferentiableWithinAt 𝕜 v s x) (huv : ∀ a ∈ u x, a ∉ v x) :
    IsQStronglyDifferentiableWithinAt 𝕜 (fun y ↦ (u y).append (v y)) s x := by
  obtain ⟨J, hJ, hJs⟩ := hu
  obtain ⟨J', hJ', hJs'⟩ := hv
  have hne {p q : H × (E →L[𝕜] H)} (hp : p ∈ J) (hq : q ∈ J') : p.1 ≠ q.1 := fun h ↦
    huv p.1 (hJ.map_fst ▸ Sym.mem_map.2 ⟨p, hp, rfl⟩) (hJ'.map_fst ▸ Sym.mem_map.2 ⟨q, hq, h.symm⟩)
  refine ⟨_, hJ.append hJ', ?_⟩
  simp only [mem_append_iff, ofPred_or]
  exact (injOn_union (disjoint_left.2 fun _ hp hq ↦ hne hp hq rfl)).2
    ⟨hJs, hJs', fun _ hp _ hq ↦ hne hp hq⟩

/-- The concatenation of two maps that are strongly differentiable at `x` and have no common value
at `x` is strongly differentiable at `x`. -/
theorem IsQStronglyDifferentiableAt.append {u : E → Sym H K} {v : E → Sym H L}
    (hu : IsQStronglyDifferentiableAt 𝕜 u x) (hv : IsQStronglyDifferentiableAt 𝕜 v x)
    (huv : ∀ a ∈ u x, a ∉ v x) :
    IsQStronglyDifferentiableAt 𝕜 (fun y ↦ (u y).append (v y)) x :=
  isQStronglyDifferentiableWithinAt_univ.1
    (hu.isQStronglyDifferentiableWithinAt.append hv.isQStronglyDifferentiableWithinAt huv)

/-- A tuple of maps that are differentiable at `x` within `s`, with equal derivatives where their
values at `x` are equal, is strongly differentiable at `x` within `s`. -/
theorem isQStronglyDifferentiableWithinAt_ofFn {f : Fin Q → E → H} {f' : Fin Q → E →L[𝕜] H}
    (h : ∀ i, HasFDerivWithinAt (f i) (f' i) s x) (hf : ∀ i j, f i x = f j x → f' i = f' j) :
    IsQStronglyDifferentiableWithinAt 𝕜 (fun y ↦ ofFn fun i ↦ f i y) s x := by
  refine (hasQJetWithinAt_ofFn h).isQStronglyDifferentiableWithinAt ?_
  simp only [mem_ofFn]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact Prod.ext hij (hf i j hij)

/-- A tuple of maps that are differentiable at `x`, with equal derivatives where their values at `x`
are equal, is strongly differentiable at `x`. -/
theorem isQStronglyDifferentiableAt_ofFn {f : Fin Q → E → H} {f' : Fin Q → E →L[𝕜] H}
    (h : ∀ i, HasFDerivAt (f i) (f' i) x) (hf : ∀ i j, f i x = f j x → f' i = f' j) :
    IsQStronglyDifferentiableAt 𝕜 (fun y ↦ ofFn fun i ↦ f i y) x :=
  isQStronglyDifferentiableWithinAt_univ.1
    (isQStronglyDifferentiableWithinAt_ofFn (fun i ↦ (h i).hasFDerivWithinAt) hf)

/-- Differentiability within a set in terms of an ordering `a` of the values at `x` and continuous
linear maps `A j`. -/
theorem isQDifferentiableWithinAt_iff :
    IsQDifferentiableWithinAt 𝕜 u s x ↔ ∃ (a : Fin Q → H) (A : Fin Q → E →L[𝕜] H),
      ofFn a = u x ∧
        (fun y ↦ qDist (u y) (ofFn fun j ↦ a j + A j (y - x))) =o[𝓝[s] x] fun y ↦ y - x := by
  simp only [← hasQJetWithinAt_ofFn_iff]
  refine ⟨fun ⟨J, hJ⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ ⟨_, h⟩⟩
  obtain ⟨p, rfl⟩ := ofFn_surjective J
  exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, hJ⟩

/-- **Differentiability in coordinates.** The map `u` is differentiable at `x` exactly when, for
some ordering `a` of its values at `x` and continuous linear maps `A j`, the matching distance of
`u (x + h)` and the tuple `a j + A j h` is `o(h)` as `h → 0`. -/
theorem isQDifferentiableAt_iff :
    IsQDifferentiableAt 𝕜 u x ↔ ∃ (a : Fin Q → H) (A : Fin Q → E →L[𝕜] H),
      ofFn a = u x ∧
        (fun h ↦ qDist (u (x + h)) (ofFn fun j ↦ a j + A j h)) =o[𝓝 0] fun h ↦ h := by
  simp only [← isQDifferentiableWithinAt_univ, isQDifferentiableWithinAt_iff,
    nhdsWithin_univ, ← map_add_left_nhds_zero x, isLittleO_map, Function.comp_def,
    add_sub_cancel_left]

/-- Strong differentiability within a set in terms of an ordering `a` of the values at `x` and
continuous linear maps `A j`, equal at equal values. -/
theorem isQStronglyDifferentiableWithinAt_iff :
    IsQStronglyDifferentiableWithinAt 𝕜 u s x ↔ ∃ (a : Fin Q → H) (A : Fin Q → E →L[𝕜] H),
      ofFn a = u x ∧ (∀ i j, a i = a j → A i = A j) ∧
        (fun y ↦ qDist (u y) (ofFn fun j ↦ a j + A j (y - x))) =o[𝓝[s] x] fun y ↦ y - x := by
  constructor
  · rintro ⟨J, hJ, hJs⟩
    obtain ⟨p, rfl⟩ := ofFn_surjective J
    obtain ⟨ha, ho⟩ := hasQJetWithinAt_ofFn_iff.1 hJ
    exact ⟨_, _, ha, fun i j hij ↦
      congrArg Prod.snd (hJs (mem_ofFn.2 ⟨i, rfl⟩) (mem_ofFn.2 ⟨j, rfl⟩) hij), ho⟩
  · rintro ⟨a, A, ha, hA, ho⟩
    refine (hasQJetWithinAt_ofFn_iff.2 ⟨ha, ho⟩).isQStronglyDifferentiableWithinAt ?_
    simp only [mem_ofFn]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact Prod.ext hij (hA i j hij)

/-- **Strong differentiability in coordinates** (De Lellis–Spadaro, Definition 1.9). The map `u` is
strongly differentiable at `x` exactly when, for some ordering `a` of its values at `x` and
continuous linear maps `A j` with `A i = A j` whenever `a i = a j`, the matching distance of
`u (x + h)` and the tuple `a j + A j h` is `o(h)` as `h → 0`. -/
theorem isQStronglyDifferentiableAt_iff :
    IsQStronglyDifferentiableAt 𝕜 u x ↔ ∃ (a : Fin Q → H) (A : Fin Q → E →L[𝕜] H),
      ofFn a = u x ∧ (∀ i j, a i = a j → A i = A j) ∧
        (fun h ↦ qDist (u (x + h)) (ofFn fun j ↦ a j + A j h)) =o[𝓝 0] fun h ↦ h := by
  simp only [← isQStronglyDifferentiableWithinAt_univ, isQStronglyDifferentiableWithinAt_iff,
    nhdsWithin_univ, ← map_add_left_nhds_zero x, isLittleO_map, Function.comp_def,
    add_sub_cancel_left]

/-- For `Q = 1` differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQDifferentiableWithinAt_oneEquiv_iff {f : E → H} :
    IsQDifferentiableWithinAt 𝕜 (fun y ↦ oneEquiv (f y)) s x ↔
      DifferentiableWithinAt 𝕜 f s x := by
  refine ⟨fun ⟨J, hJ⟩ ↦ ?_, fun ⟨f', hf'⟩ ↦ ⟨_, hasQJetWithinAt_oneEquiv_iff.2 hf'⟩⟩
  obtain ⟨⟨a, f'⟩, rfl⟩ := oneEquiv.surjective J
  obtain rfl : a = f x := by
    have h := hJ.map_fst ▸ Sym.mem_map.2 ⟨(a, f'), mem_oneEquiv.2 rfl, rfl⟩
    exact mem_oneEquiv.1 h
  exact ⟨f', hasQJetWithinAt_oneEquiv_iff.1 hJ⟩

/-- For `Q = 1` differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQDifferentiableAt_oneEquiv_iff {f : E → H} :
    IsQDifferentiableAt 𝕜 (fun y ↦ oneEquiv (f y)) x ↔ DifferentiableAt 𝕜 f x := by
  rw [← isQDifferentiableWithinAt_univ, isQDifferentiableWithinAt_oneEquiv_iff,
    differentiableWithinAt_univ]

/-- For `Q = 1` strong differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQStronglyDifferentiableWithinAt_oneEquiv_iff {f : E → H} :
    IsQStronglyDifferentiableWithinAt 𝕜 (fun y ↦ oneEquiv (f y)) s x ↔
      DifferentiableWithinAt 𝕜 f s x := by
  rw [← isQDifferentiableWithinAt_oneEquiv_iff]
  refine ⟨fun h ↦ h.isQDifferentiableWithinAt,
    fun h ↦ h.isQStronglyDifferentiableWithinAt_of_nodup ?_⟩
  simp [oneEquiv_apply]

/-- For `Q = 1` strong differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQStronglyDifferentiableAt_oneEquiv_iff {f : E → H} :
    IsQStronglyDifferentiableAt 𝕜 (fun y ↦ oneEquiv (f y)) x ↔ DifferentiableAt 𝕜 f x := by
  rw [← isQStronglyDifferentiableWithinAt_univ, isQStronglyDifferentiableWithinAt_oneEquiv_iff,
    differentiableWithinAt_univ]

end TauCeti
