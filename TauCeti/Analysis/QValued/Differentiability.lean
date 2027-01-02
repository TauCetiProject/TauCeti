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

A `Q`-valued map `u : E → Sym H Q` between real seminormed spaces is *differentiable* at `x` when
its values near `x` are approximated to first order, for Almgren's matching distance `Sym.qDist`, by
`Q` affine maps through the points of `u x`. The affine maps are recorded, without order, by the
*first jet* of `u` at `x`: the unordered `Q`-tuple `J` of pairs `(v, L)` of a value `v` of `u x` and
a continuous linear map `L : E →L[ℝ] H`. The map is *strongly differentiable* at `x` when it has a
first jet with equal linear parts at equal values. This is the notion De Lellis and Spadaro call
differentiability, and Almgren strong affine approximability; it is the one for which Rademacher's
theorem holds.

The two notions differ where values coincide: `x ↦ {x, -x}` is differentiable at `0`, with first
jet `{(0, id), (0, -id)}`, and is not strongly differentiable there. They agree at points with `Q`
distinct values (`TauCeti.IsQDifferentiableWithinAt.isQStronglyDifferentiableWithinAt_of_nodup`).

As for Fréchet derivatives, each notion comes in a version within a set `s`.

## Main definitions

* `TauCeti.HasQJetWithinAt`, `TauCeti.HasQJetAt`: `J` is a first jet of `u` at `x`.
* `TauCeti.IsQDifferentiableWithinAt`, `TauCeti.IsQDifferentiableAt`: `u` has a first jet.
* `TauCeti.IsQStronglyDifferentiableWithinAt`, `TauCeti.IsQStronglyDifferentiableAt`: `u` has a
  first jet with equal linear parts at equal values.

## Main results

* `TauCeti.isQStronglyDifferentiableAt_iff`: strong differentiability in terms of an ordering of
  the values and linear maps `L j`.
* `TauCeti.HasQJetWithinAt.append`: first jets of concatenations.
* `TauCeti.hasQJetWithinAt_ofFn`: a tuple of differentiable maps has the expected first jet.
* `TauCeti.hasQJetWithinAt_oneEquiv_iff`: for `Q = 1` a first jet is a Fréchet derivative.

## References

* C. De Lellis, E. N. Spadaro, *Q-valued functions revisited*, Mem. Amer. Math. Soc. 211 (2011),
  no. 991, Definition 1.9 and Remark 1.10.
-/

public section

open Asymptotics Filter Set Sym
open scoped Topology

namespace TauCeti

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup H]
  [NormedSpace ℝ H] {Q K L : ℕ} {u v : E → Sym H Q} {J : Sym (H × (E →L[ℝ] H)) Q} {s t : Set E}
  {x : E}

/-! ### First jets -/

/-- `J` is a first jet of the `Q`-valued map `u` at `x` within `s`: its first components are the
values of `u` at `x`, and the affine maps `y ↦ p.1 + p.2 (y - x)`, `p ∈ J`, approximate the values
of `u` at `y ∈ s` to first order as `y → x`. -/
def HasQJetWithinAt (u : E → Sym H Q) (J : Sym (H × (E →L[ℝ] H)) Q) (s : Set E) (x : E) : Prop :=
  J.map Prod.fst = u x ∧
    (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝[s] x] fun y ↦ y - x

/-- `J` is a first jet of the `Q`-valued map `u` at `x`. -/
def HasQJetAt (u : E → Sym H Q) (J : Sym (H × (E →L[ℝ] H)) Q) (x : E) : Prop :=
  J.map Prod.fst = u x ∧
    (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝 x] fun y ↦ y - x

theorem hasQJetWithinAt_iff :
    HasQJetWithinAt u J s x ↔ J.map Prod.fst = u x ∧
      (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝[s] x] fun y ↦ y - x :=
  .rfl

theorem hasQJetAt_iff :
    HasQJetAt u J x ↔ J.map Prod.fst = u x ∧
      (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝 x] fun y ↦ y - x :=
  .rfl

@[simp]
theorem hasQJetWithinAt_univ : HasQJetWithinAt u J univ x ↔ HasQJetAt u J x := by
  rw [hasQJetWithinAt_iff, hasQJetAt_iff, nhdsWithin_univ]

/-- The first components of a first jet are the values of the map. -/
theorem HasQJetWithinAt.map_fst (h : HasQJetWithinAt u J s x) : J.map Prod.fst = u x :=
  h.1

/-- A first jet approximates the map to first order. -/
theorem HasQJetWithinAt.isLittleO (h : HasQJetWithinAt u J s x) :
    (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝[s] x] fun y ↦ y - x :=
  h.2

/-- The first components of a first jet are the values of the map. -/
theorem HasQJetAt.map_fst (h : HasQJetAt u J x) : J.map Prod.fst = u x :=
  h.1

/-- A first jet approximates the map to first order. -/
theorem HasQJetAt.isLittleO (h : HasQJetAt u J x) :
    (fun y ↦ qDist (u y) (J.map fun p ↦ p.1 + p.2 (y - x))) =o[𝓝 x] fun y ↦ y - x :=
  h.2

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

/-- Maps that agree on `s` and at `x` have the same first jets at `x` within `s`. -/
theorem HasQJetWithinAt.congr (h : HasQJetWithinAt u J s x) (hs : ∀ y ∈ s, v y = u y)
    (hx : v x = u x) : HasQJetWithinAt v J s x :=
  ⟨h.1.trans hx.symm, h.2.congr'
    (eventually_mem_nhdsWithin.mono fun y hy ↦ by simp only [hs y hy]) .rfl⟩

/-- **First jets of concatenations.** -/
theorem HasQJetWithinAt.append {u : E → Sym H K} {v : E → Sym H L}
    {J : Sym (H × (E →L[ℝ] H)) K} {J' : Sym (H × (E →L[ℝ] H)) L}
    (hu : HasQJetWithinAt u J s x) (hv : HasQJetWithinAt v J' s x) :
    HasQJetWithinAt (fun y ↦ (u y).append (v y)) (J.append J') s x := by
  refine ⟨by rw [map_append, hu.1, hv.1],
    (IsBigO.of_norm_le fun y ↦ ?_).trans_isLittleO (hu.2.add hv.2)⟩
  rw [Real.norm_of_nonneg (qDist_nonneg _ _), map_append]
  exact qDist_append_append_le _ _ _ _

/-- **First jets of concatenations.** -/
theorem HasQJetAt.append {u : E → Sym H K} {v : E → Sym H L} {J : Sym (H × (E →L[ℝ] H)) K}
    {J' : Sym (H × (E →L[ℝ] H)) L} (hu : HasQJetAt u J x) (hv : HasQJetAt v J' x) :
    HasQJetAt (fun y ↦ (u y).append (v y)) (J.append J') x :=
  hasQJetWithinAt_univ.1 (hu.hasQJetWithinAt.append hv.hasQJetWithinAt)

/-- **First jets of tuples of differentiable maps.** If each sheet `f i` has derivative `f' i` at
`x`, the unordered tuple of the sheets has first jet `{(f i x, f' i)}`. -/
theorem hasQJetWithinAt_ofFn {f : Fin Q → E → H} {f' : Fin Q → E →L[ℝ] H}
    (h : ∀ i, HasFDerivWithinAt (f i) (f' i) s x) :
    HasQJetWithinAt (fun y ↦ ofFn fun i ↦ f i y) (ofFn fun i ↦ (f i x, f' i)) s x := by
  refine ⟨by simp only [map_ofFn, Function.comp_def], ?_⟩
  have hpi : (fun y i ↦ f i y - f i x - f' i (y - x)) =o[𝓝[s] x] fun y ↦ y - x :=
    isLittleO_pi.2 fun i ↦ (h i).isLittleO
  refine (IsBigO.of_norm_le fun y ↦ ?_).trans_isLittleO
    (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin Q ↦ H).symm.isBigO_comp _ _).trans_isLittleO
      hpi).norm_left
  rw [Real.norm_of_nonneg (qDist_nonneg _ _), map_ofFn]
  refine (qDist_ofFn_le _ _).trans_eq ?_
  rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.coe_symm_continuousLinearEquiv]
  congr 2
  ext i
  simp [sub_sub]

/-- For `Q = 1` a first jet is a Fréchet derivative. -/
@[simp↓]
theorem hasQJetWithinAt_oneEquiv_iff {f : E → H} {f' : E →L[ℝ] H} :
    HasQJetWithinAt (fun y ↦ oneEquiv (f y)) (oneEquiv (f x, f')) s x ↔
      HasFDerivWithinAt f f' s x := by
  have hmap (g : H × (E →L[ℝ] H) → H) (p) : (oneEquiv p).map g = oneEquiv (g p) :=
    Sym.coe_injective (by simp [oneEquiv_apply])
  simp only [hasQJetWithinAt_iff, hmap, qDist_oneEquiv, true_and, hasFDerivWithinAt_iff_isLittleO,
    dist_eq_norm, isLittleO_norm_left, sub_add_eq_sub_sub]

/-- For `Q = 1` a first jet is a Fréchet derivative. -/
@[simp↓]
theorem hasQJetAt_oneEquiv_iff {f : E → H} {f' : E →L[ℝ] H} :
    HasQJetAt (fun y ↦ oneEquiv (f y)) (oneEquiv (f x, f')) x ↔ HasFDerivAt f f' x := by
  rw [← hasQJetWithinAt_univ, hasQJetWithinAt_oneEquiv_iff, hasFDerivWithinAt_univ]

/-! ### Differentiability -/

/-- The `Q`-valued map `u` is differentiable at `x` within `s`: it has a first jet there, whose
linear parts at coinciding values may differ. -/
def IsQDifferentiableWithinAt (u : E → Sym H Q) (s : Set E) (x : E) : Prop :=
  ∃ J, HasQJetWithinAt u J s x

/-- The `Q`-valued map `u` is differentiable at `x`. -/
def IsQDifferentiableAt (u : E → Sym H Q) (x : E) : Prop :=
  ∃ J, HasQJetAt u J x

/-- The `Q`-valued map `u` is strongly differentiable at `x` within `s`: it has a first jet there
with equal linear parts at equal values. -/
def IsQStronglyDifferentiableWithinAt (u : E → Sym H Q) (s : Set E) (x : E) : Prop :=
  ∃ J, HasQJetWithinAt u J s x ∧ ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → p.2 = q.2

/-- The `Q`-valued map `u` is strongly differentiable at `x`: it has a first jet there with equal
linear parts at equal values (De Lellis–Spadaro, Definition 1.9). -/
def IsQStronglyDifferentiableAt (u : E → Sym H Q) (x : E) : Prop :=
  ∃ J, HasQJetAt u J x ∧ ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → p.2 = q.2

/-- A map is differentiable at `x` within `s` exactly when it has a first jet there. -/
theorem isQDifferentiableWithinAt_iff_exists_hasQJetWithinAt :
    IsQDifferentiableWithinAt u s x ↔ ∃ J, HasQJetWithinAt u J s x :=
  .rfl

/-- A map is differentiable at `x` exactly when it has a first jet there. -/
theorem isQDifferentiableAt_iff_exists_hasQJetAt :
    IsQDifferentiableAt u x ↔ ∃ J, HasQJetAt u J x :=
  .rfl

/-- A map is strongly differentiable at `x` within `s` exactly when it has a first jet there with
equal linear parts at equal values. For the form with an ordering of the values see
`TauCeti.isQStronglyDifferentiableWithinAt_iff`. -/
theorem isQStronglyDifferentiableWithinAt_iff_exists_hasQJetWithinAt :
    IsQStronglyDifferentiableWithinAt u s x ↔
      ∃ J, HasQJetWithinAt u J s x ∧ ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → p.2 = q.2 :=
  .rfl

/-- A map is strongly differentiable at `x` exactly when it has a first jet there with equal linear
parts at equal values. For the form with an ordering of the values see
`TauCeti.isQStronglyDifferentiableAt_iff`. -/
theorem isQStronglyDifferentiableAt_iff_exists_hasQJetAt :
    IsQStronglyDifferentiableAt u x ↔
      ∃ J, HasQJetAt u J x ∧ ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → p.2 = q.2 :=
  .rfl

@[simp]
theorem isQDifferentiableWithinAt_univ :
    IsQDifferentiableWithinAt u univ x ↔ IsQDifferentiableAt u x := by
  simp only [IsQDifferentiableWithinAt, IsQDifferentiableAt, hasQJetWithinAt_univ]

@[simp]
theorem isQStronglyDifferentiableWithinAt_univ :
    IsQStronglyDifferentiableWithinAt u univ x ↔ IsQStronglyDifferentiableAt u x := by
  simp only [IsQStronglyDifferentiableWithinAt, IsQStronglyDifferentiableAt, hasQJetWithinAt_univ]

theorem IsQDifferentiableWithinAt.mono_of_mem_nhdsWithin (h : IsQDifferentiableWithinAt u t x)
    (hst : t ∈ 𝓝[s] x) : IsQDifferentiableWithinAt u s x :=
  h.imp fun _ hJ ↦ hJ.mono_of_mem_nhdsWithin hst

theorem IsQDifferentiableWithinAt.mono (h : IsQDifferentiableWithinAt u t x) (hst : s ⊆ t) :
    IsQDifferentiableWithinAt u s x :=
  h.imp fun _ hJ ↦ hJ.mono hst

theorem IsQDifferentiableAt.isQDifferentiableWithinAt (h : IsQDifferentiableAt u x) :
    IsQDifferentiableWithinAt u s x :=
  h.imp fun _ hJ ↦ hJ.hasQJetWithinAt

theorem IsQDifferentiableWithinAt.isQDifferentiableAt (h : IsQDifferentiableWithinAt u s x)
    (hs : s ∈ 𝓝 x) : IsQDifferentiableAt u x :=
  h.imp fun _ hJ ↦ hJ.hasQJetAt hs

/-- Maps that agree on `s` and at `x` are differentiable at `x` within `s` together. -/
theorem IsQDifferentiableWithinAt.congr (h : IsQDifferentiableWithinAt u s x)
    (hs : ∀ y ∈ s, v y = u y) (hx : v x = u x) : IsQDifferentiableWithinAt v s x :=
  h.imp fun _ hJ ↦ hJ.congr hs hx

/-- The concatenation of two differentiable maps is differentiable, also where they have common
values. -/
theorem IsQDifferentiableWithinAt.append {u : E → Sym H K} {v : E → Sym H L}
    (hu : IsQDifferentiableWithinAt u s x) (hv : IsQDifferentiableWithinAt v s x) :
    IsQDifferentiableWithinAt (fun y ↦ (u y).append (v y)) s x :=
  let ⟨_, hJ⟩ := hu
  let ⟨_, hJ'⟩ := hv
  ⟨_, hJ.append hJ'⟩

/-- A first jet with equal linear parts at equal values makes the map strongly differentiable. -/
theorem HasQJetWithinAt.isQStronglyDifferentiableWithinAt (h : HasQJetWithinAt u J s x)
    (hJ : ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → p.2 = q.2) : IsQStronglyDifferentiableWithinAt u s x :=
  ⟨J, h, hJ⟩

theorem HasQJetWithinAt.isQDifferentiableWithinAt (h : HasQJetWithinAt u J s x) :
    IsQDifferentiableWithinAt u s x :=
  ⟨J, h⟩

/-- Strong differentiability implies differentiability. -/
theorem IsQStronglyDifferentiableWithinAt.isQDifferentiableWithinAt
    (h : IsQStronglyDifferentiableWithinAt u s x) : IsQDifferentiableWithinAt u s x :=
  h.imp fun _ hJ ↦ hJ.1

/-- Strong differentiability implies differentiability. -/
theorem IsQStronglyDifferentiableAt.isQDifferentiableAt (h : IsQStronglyDifferentiableAt u x) :
    IsQDifferentiableAt u x :=
  h.imp fun _ hJ ↦ hJ.1

/-- At a point where the `Q` values are distinct, differentiability and strong differentiability
coincide. -/
theorem IsQDifferentiableWithinAt.isQStronglyDifferentiableWithinAt_of_nodup
    (h : IsQDifferentiableWithinAt u s x) (hx : (u x : Multiset H).Nodup) :
    IsQStronglyDifferentiableWithinAt u s x := by
  obtain ⟨J, hJ⟩ := h
  rw [← hJ.map_fst, Sym.coe_map] at hx
  exact ⟨J, hJ, fun p hp q hq hpq ↦
    congrArg Prod.snd (Multiset.inj_on_of_nodup_map hx p hp q hq hpq)⟩

/-- At a point where the `Q` values are distinct, differentiability and strong differentiability
coincide. -/
theorem IsQDifferentiableAt.isQStronglyDifferentiableAt_of_nodup (h : IsQDifferentiableAt u x)
    (hx : (u x : Multiset H).Nodup) : IsQStronglyDifferentiableAt u x :=
  isQStronglyDifferentiableWithinAt_univ.1
    (h.isQDifferentiableWithinAt.isQStronglyDifferentiableWithinAt_of_nodup hx)

theorem IsQStronglyDifferentiableWithinAt.mono_of_mem_nhdsWithin
    (h : IsQStronglyDifferentiableWithinAt u t x) (hst : t ∈ 𝓝[s] x) :
    IsQStronglyDifferentiableWithinAt u s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.mono_of_mem_nhdsWithin hst, hJ.2⟩

theorem IsQStronglyDifferentiableWithinAt.mono (h : IsQStronglyDifferentiableWithinAt u t x)
    (hst : s ⊆ t) : IsQStronglyDifferentiableWithinAt u s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.mono hst, hJ.2⟩

theorem IsQStronglyDifferentiableAt.isQStronglyDifferentiableWithinAt
    (h : IsQStronglyDifferentiableAt u x) : IsQStronglyDifferentiableWithinAt u s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.hasQJetWithinAt, hJ.2⟩

theorem IsQStronglyDifferentiableWithinAt.isQStronglyDifferentiableAt
    (h : IsQStronglyDifferentiableWithinAt u s x) (hs : s ∈ 𝓝 x) :
    IsQStronglyDifferentiableAt u x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.hasQJetAt hs, hJ.2⟩

/-- Maps that agree on `s` and at `x` are strongly differentiable at `x` within `s` together. -/
theorem IsQStronglyDifferentiableWithinAt.congr (h : IsQStronglyDifferentiableWithinAt u s x)
    (hs : ∀ y ∈ s, v y = u y) (hx : v x = u x) : IsQStronglyDifferentiableWithinAt v s x :=
  h.imp fun _ hJ ↦ ⟨hJ.1.congr hs hx, hJ.2⟩

/-- The concatenation of two strongly differentiable maps without common value at `x` is strongly
differentiable at `x`. -/
theorem IsQStronglyDifferentiableWithinAt.append {u : E → Sym H K} {v : E → Sym H L}
    (hu : IsQStronglyDifferentiableWithinAt u s x) (hv : IsQStronglyDifferentiableWithinAt v s x)
    (huv : ∀ a ∈ u x, a ∉ v x) :
    IsQStronglyDifferentiableWithinAt (fun y ↦ (u y).append (v y)) s x := by
  obtain ⟨J, hJ, hJs⟩ := hu
  obtain ⟨J', hJ', hJs'⟩ := hv
  have hne {p q : H × (E →L[ℝ] H)} (hp : p ∈ J) (hq : q ∈ J') : p.1 ≠ q.1 := fun h ↦
    huv p.1 (hJ.map_fst ▸ Sym.mem_map.2 ⟨p, hp, rfl⟩) (hJ'.map_fst ▸ Sym.mem_map.2 ⟨q, hq, h.symm⟩)
  refine ⟨_, hJ.append hJ', fun p hp q hq hpq ↦ ?_⟩
  rcases mem_append_iff.1 hp with hp | hp <;> rcases mem_append_iff.1 hq with hq | hq
  · exact hJs p hp q hq hpq
  · exact absurd hpq (hne hp hq)
  · exact absurd hpq.symm (hne hq hp)
  · exact hJs' p hp q hq hpq

/-- A tuple of differentiable maps, with equal derivatives where their values are equal, is strongly
differentiable. -/
theorem isQStronglyDifferentiableWithinAt_ofFn {f : Fin Q → E → H} {f' : Fin Q → E →L[ℝ] H}
    (h : ∀ i, HasFDerivWithinAt (f i) (f' i) s x) (hf : ∀ i j, f i x = f j x → f' i = f' j) :
    IsQStronglyDifferentiableWithinAt (fun y ↦ ofFn fun i ↦ f i y) s x := by
  refine (hasQJetWithinAt_ofFn h).isQStronglyDifferentiableWithinAt ?_
  simp only [mem_ofFn]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact hf i j

/-- Strong differentiability within a set in terms of an ordering `a` of the values at `x` and
continuous linear maps `A j`, equal at equal values. -/
theorem isQStronglyDifferentiableWithinAt_iff :
    IsQStronglyDifferentiableWithinAt u s x ↔ ∃ (a : Fin Q → H) (A : Fin Q → E →L[ℝ] H),
      ofFn a = u x ∧ (∀ i j, a i = a j → A i = A j) ∧
        (fun y ↦ qDist (u y) (ofFn fun j ↦ a j + A j (y - x))) =o[𝓝[s] x] fun y ↦ y - x := by
  constructor
  · rintro ⟨J, hJ, hJs⟩
    obtain ⟨p, rfl⟩ := ofFn_surjective J
    refine ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, ?_, fun i j ↦ ?_, ?_⟩
    · simpa only [map_ofFn, Function.comp_def] using hJ.map_fst
    · exact hJs _ (mem_ofFn.2 ⟨i, rfl⟩) _ (mem_ofFn.2 ⟨j, rfl⟩)
    · simpa only [map_ofFn, Function.comp_def] using hJ.isLittleO
  · rintro ⟨a, A, ha, hA, ho⟩
    refine ⟨ofFn fun i ↦ (a i, A i), ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_ofFn, Function.comp_def] using ha
    · simpa only [map_ofFn, Function.comp_def] using ho
    · simp only [mem_ofFn]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hA i j

/-- **Strong differentiability in coordinates** (De Lellis–Spadaro, Definition 1.9). The map `u` is
strongly differentiable at `x` exactly when, for some ordering `a` of its values at `x` and
continuous linear maps `A j` with `A i = A j` whenever `a i = a j`, the matching distance of
`u (x + h)` and the tuple `a j + A j h` is `o(h)` as `h → 0`. -/
theorem isQStronglyDifferentiableAt_iff :
    IsQStronglyDifferentiableAt u x ↔ ∃ (a : Fin Q → H) (A : Fin Q → E →L[ℝ] H),
      ofFn a = u x ∧ (∀ i j, a i = a j → A i = A j) ∧
        (fun h ↦ qDist (u (x + h)) (ofFn fun j ↦ a j + A j h)) =o[𝓝 0] fun h ↦ h := by
  simp only [← isQStronglyDifferentiableWithinAt_univ, isQStronglyDifferentiableWithinAt_iff,
    nhdsWithin_univ, ← map_add_left_nhds_zero x, isLittleO_map, Function.comp_def,
    add_sub_cancel_left]

/-- For `Q = 1` differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQDifferentiableWithinAt_oneEquiv_iff {f : E → H} :
    IsQDifferentiableWithinAt (fun y ↦ oneEquiv (f y)) s x ↔ DifferentiableWithinAt ℝ f s x := by
  refine ⟨fun ⟨J, hJ⟩ ↦ ?_, fun ⟨f', hf'⟩ ↦ ⟨_, hasQJetWithinAt_oneEquiv_iff.2 hf'⟩⟩
  obtain ⟨⟨a, f'⟩, rfl⟩ := oneEquiv.surjective J
  obtain rfl : a = f x := by
    have h := hJ.map_fst ▸ Sym.mem_map.2 ⟨(a, f'), mem_oneEquiv.2 rfl, rfl⟩
    exact mem_oneEquiv.1 h
  exact ⟨f', hasQJetWithinAt_oneEquiv_iff.1 hJ⟩

/-- For `Q = 1` differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQDifferentiableAt_oneEquiv_iff {f : E → H} :
    IsQDifferentiableAt (fun y ↦ oneEquiv (f y)) x ↔ DifferentiableAt ℝ f x := by
  rw [← isQDifferentiableWithinAt_univ, isQDifferentiableWithinAt_oneEquiv_iff,
    differentiableWithinAt_univ]

/-- For `Q = 1` strong differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQStronglyDifferentiableWithinAt_oneEquiv_iff {f : E → H} :
    IsQStronglyDifferentiableWithinAt (fun y ↦ oneEquiv (f y)) s x ↔
      DifferentiableWithinAt ℝ f s x := by
  rw [← isQDifferentiableWithinAt_oneEquiv_iff]
  refine ⟨fun h ↦ h.isQDifferentiableWithinAt,
    fun h ↦ h.isQStronglyDifferentiableWithinAt_of_nodup ?_⟩
  simp [oneEquiv_apply]

/-- For `Q = 1` strong differentiability is Fréchet differentiability. -/
@[simp↓]
theorem isQStronglyDifferentiableAt_oneEquiv_iff {f : E → H} :
    IsQStronglyDifferentiableAt (fun y ↦ oneEquiv (f y)) x ↔ DifferentiableAt ℝ f x := by
  rw [← isQStronglyDifferentiableWithinAt_univ, isQStronglyDifferentiableWithinAt_oneEquiv_iff,
    differentiableWithinAt_univ]

end TauCeti
