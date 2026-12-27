/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate
import TauCeti.Data.Set.Card

/-!
# The signed count of the ends of an oriented one-dimensional space

Let `S` be a subset of a space `Z`, one-dimensional and oriented by coordinates
(`TauCeti.IsOrientingCoordinates`), and let `Y` be a compact Hausdorff space with a map `π : Y → Z`
which is injective on the open preimage of `S`. Suppose that `Y` is an interval near every point
except finitely many, its *ends*, at which it is a half-open interval. In the applications `Y` is
the compactification of a space `S` of trajectories, or of a truncation of it, and `π` reads the
trajectory off a point of `Y`.

An end of `Y` is of one of two kinds. Either `π` sends it outside `S`, so that points of `S`
escape there and the orientation of `S` is compared with a function tending to infinity; or `π`
sends it into `S`, so that `Y` is cut off at a point of `S`, and the coordinate of `S` at that point
has a maximum or a minimum along `Y`. In each case the orientation of `S` gives the end a sign, `1`
if it points out of `Y` and `-1` if it points into `Y` (`TauCeti.IsEndSign`). This file proves that
these signs add up to zero.

## Main definitions

* `TauCeti.IsEndSign`: the sign of an end of a one-dimensional space over an oriented one.

## Main results

* `TauCeti.IsEndSign.eq_one_or_eq_neg_one`: the sign of an end is `±1`.
* `TauCeti.finsum_eq_zero_of_isEndSign`: the signs of the ends of a compact oriented
  one-dimensional space add up to zero.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 and the appendix.
-/

public section

open Filter Function Module Set Topology

namespace TauCeti

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **The sign of an end.** Let `S` be a subset of `Z` with functions `g x`, the coordinates of an
orientation of `S`, and let `π : Y → Z`. The point `y` of `Y` has the sign `1` if the coordinates
increase towards `y` along `Y`, and `-1` if they decrease towards `y`:

* if `π y ∉ S`, and `s κ ∘ π → -∞` at `y` for a function `κ` and a sign `s`, where `ε κ` orders `S`
  like its coordinates near the points of `Y` close to `y`, for a sign `ε`, then the sign is
  `-(ε s)`;
* if `π y ∈ S`, the sign is `1` if the coordinate at `π y` has a local maximum along `Y` at `y`, and
  `-1` if it has a local minimum. -/
inductive IsEndSign (π : Y → Z) (S : Set Z) (g : S → Z → ℝ) (y : Y) : ℤ → Prop
  /-- The sign of an end outside `S`, read off a function tending to infinity. -/
  | escape {κ : Z → ℝ} {ε s : ℤ} (hy : π y ∉ S) (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1)
      (hlim : Tendsto (fun w ↦ (s : ℝ) * κ (π w)) (𝓝[≠] y) atBot)
      (hκ : ∀ᶠ w in 𝓝[≠] y, ContinuousWithinAt κ S (π w) ∧
        ∀ hw : π w ∈ S, ∀ᶠ z in 𝓝[S] (π w),
          ((ε : ℝ) * κ (π w) < ε * κ z ↔ g ⟨π w, hw⟩ (π w) < g ⟨π w, hw⟩ z) ∧
            ((ε : ℝ) * κ z < ε * κ (π w) ↔ g ⟨π w, hw⟩ z < g ⟨π w, hw⟩ (π w))) :
      IsEndSign π S g y (-(ε * s))
  /-- The sign of an end in `S` at which the coordinate of `S` is maximal. -/
  | isLocalMax (hy : π y ∈ S) (h : IsLocalMax (fun w ↦ g ⟨π y, hy⟩ (π w)) y) :
      IsEndSign π S g y 1
  /-- The sign of an end in `S` at which the coordinate of `S` is minimal. -/
  | isLocalMin (hy : π y ∈ S) (h : IsLocalMin (fun w ↦ g ⟨π y, hy⟩ (π w)) y) :
      IsEndSign π S g y (-1)

variable {π : Y → Z} {S : Set Z} {g : S → Z → ℝ}

/-- The sign of an end is `±1`. -/
theorem IsEndSign.eq_one_or_eq_neg_one {y : Y} {η : ℤ} (h : IsEndSign π S g y η) :
    η = 1 ∨ η = -1 := by
  cases h with
  | escape _ hε hs => rcases hε with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
  | isLocalMax => exact .inl rfl
  | isLocalMin => exact .inr rfl

/-- An end with a sign has a coordinate, ordering `Y` like the coordinates `G` pulled back from `S`
near the other points, which has a local maximum at the end if the sign is `1` and a local minimum
if it is `-1`. -/
private theorem IsEndSign.exists_orientingCoordinate {G : Z → Z → ℝ} {Uref : Y → Set Y}
    (hG : ∀ z (hz : z ∈ S), G z = g ⟨z, hz⟩) (hUref : IsPullbackCoordinates π S G Uref)
    (hcoh : ∀ x ∈ π ⁻¹' S, ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z,
      (G (π x) (π z) < G (π x) (π w) ↔ G (π z) (π z) < G (π z) (π w)))
    (hπ : Continuous π) (hP : IsOpen (π ⁻¹' S)) {y : Y} (hyS : ∀ᶠ w in 𝓝[≠] y, π w ∈ S)
    (hico : ∃ N ∈ 𝓝 y, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = y) {η : ℤ} (h : IsEndSign π S g y η) :
    ∃ (V : Set Y) (ψ : Y → ℝ), IsOpen V ∧ y ∈ V ∧ ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ y → z ∈ π ⁻¹' S ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (π z) (π z) < G (π z) (π w))) ∧
      (η = 1 → IsLocalMax ψ y) ∧ (η = -1 → IsLocalMin ψ y) := by
  cases h with
  | @escape κ ε s hy hε hs hlim hκ =>
    obtain ⟨N, hN, δ, hδ, e, he⟩ := hico
    have hle : 𝓝[π ⁻¹' S] y ≤ 𝓝[≠] y :=
      nhdsWithin_mono _ fun w (hw : π w ∈ S) hwy ↦ hy (by rwa [← mem_singleton_iff.1 hwy])
    have hε' : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by exact_mod_cast hε
    have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by exact_mod_cast hs
    obtain ⟨V, ψ, hVo, hyV, hψc, hψi, hψ, hmin, hmax⟩ :=
      exists_orientingCoordinate_of_tendsto_comp_atBot (ι := id) (R := π ⁻¹' S) (S := S) (G := G)
        (κ := κ) hP hy hyS continuous_id hπ (fun _ h ↦ h) (fun _ h ↦ h)
        (fun z hz ↦ ⟨(hUref z hz).1, (hUref z hz).2.1, (hUref z hz).2.2.2⟩) hN hδ e he hε' hs'
        (hlim.mono_left hle) (by
          filter_upwards [hκ.filter_mono hle, self_mem_nhdsWithin] with w hw hwS
          refine ⟨hw.1, ?_⟩
          simp only [hG (π w) hwS]
          exact hw.2 hwS)
    refine ⟨V, ψ, hVo, hyV, hψc, hψi, hψ, fun h ↦ hmax ?_, fun h ↦ hmin ?_⟩
    · exact_mod_cast (by omega : ε * s = -1)
    · exact_mod_cast (by omega : ε * s = 1)
  | isLocalMax hy h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hUref y hy
    rw [← hG _ hy] at h
    exact ⟨Uref y, _, h₁, h₂, h₄, h₅, fun z hz _ ↦ ⟨h₃ hz, hcoh y hy z hz⟩, fun _ ↦ h, by simp⟩
  | isLocalMin hy h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hUref y hy
    rw [← hG _ hy] at h
    exact ⟨Uref y, _, h₁, h₂, h₄, h₅, fun z hz _ ↦ ⟨h₃ hz, hcoh y hy z hz⟩, by simp, fun _ ↦ h⟩

/-- **The signs of the ends of a compact oriented one-dimensional space add up to zero.** Let `S` be
a subset of `Z` oriented by coordinates `g x`, and let `Y` be a compact Hausdorff space with a
continuous map `π : Y → Z` which is injective on the open preimage of `S`. Suppose that `Y` is a
half-open interval near each point of a finite family `e` of distinct points, that it is an interval
near every other point, and that `π` sends these other points into `S`. If `e i` has the sign `η i`
for every `i`, then `∑ i, η i = 0`. -/
theorem finsum_eq_zero_of_isEndSign [CompactSpace Y] [T2Space Y] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : finrank ℝ F = 1) {US : S → Set S}
    (hg : IsOrientingCoordinates US fun x z ↦ g x z)
    (hgc : ∀ x, ∀ z ∈ US x, ContinuousAt (g x) z) (hπ : Continuous π) (hP : IsOpen (π ⁻¹' S))
    (hπi : InjOn π (π ⁻¹' S)) {ι : Type*} [Finite ι] {e : ι → Y} (he : Injective e)
    (hico : ∀ i, ∃ N ∈ 𝓝 (e i), ∃ (δ : ℝ) (hδ : 0 < δ) (c : Ico (0 : ℝ) δ ≃ₜ N),
      (c ⟨0, left_mem_Ico.2 hδ⟩ : Y) = e i)
    (hint : ∀ y ∉ range e, ∃ N ∈ 𝓝 y, ∃ V : Set F, IsOpen V ∧ Nonempty (V ≃ₜ N))
    (hS : ∀ y ∉ range e, π y ∈ S) {η : ι → ℤ} (hη : ∀ i, IsEndSign π S g (e i) (η i)) :
    ∑ᶠ i, η i = 0 := by
  classical
  obtain ⟨G, Uref, hG, hUref, hcoh⟩ := exists_extend_pullback_orientingCoordinates hg hgc hπ hP hπi
  have hfin : (range e).Finite := finite_range e
  have hnear (y : Y) : ∀ᶠ w in 𝓝[≠] y, w ∉ range e :=
    mem_codiscrete_iff_forall_mem_nhdsNE.1 hfin.compl_mem_codiscrete y
  -- The coordinates of `S`, and those at the ends, orient `Y`.
  obtain ⟨U, φ, hφ, hQ⟩ := exists_isOrientingCoordinates_of_forall_notMem
    (P' := (range e)ᶜ) (ref := fun z w ↦ G (π z) (π w)) (Uref := fun z ↦ Uref z ∩ (range e)ᶜ)
    (fun z hz ↦ by
      obtain ⟨h₁, h₂, -, h₄, h₅⟩ := hUref z (hS z hz)
      exact ⟨h₁.inter hfin.isClosed.isOpen_compl, ⟨h₂, hz⟩, inter_subset_right,
        h₄.mono inter_subset_left, h₅.mono inter_subset_left⟩)
    (fun x hx z hz ↦ hcoh x (hS x hx) z hz.1)
    (fun y ψ ↦ ∀ i, e i = y → (η i = 1 → IsLocalMax ψ y) ∧ (η i = -1 → IsLocalMin ψ y))
    fun y hy ↦ by
      obtain ⟨i, rfl⟩ := not_not.1 hy
      obtain ⟨V, ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := (hη i).exists_orientingCoordinate hG hUref hcoh hπ
        hP ((hnear _).mono hS) (hico i)
      exact ⟨V ∩ (range e \ {e i})ᶜ, ψ, h₁.inter hfin.sdiff.isClosed.isOpen_compl,
        ⟨h₂, fun h ↦ h.2 rfl⟩, h₃.mono inter_subset_left, h₄.mono inter_subset_left,
        fun z hz hzi ↦ ⟨fun h ↦ hz.2 ⟨h, hzi⟩, (h₅ z hz.1 hzi).2⟩, fun j hj ↦ he hj ▸ h₆⟩
  -- The ends of sign `1` are the maxima of the coordinates, and those of sign `-1` the minima.
  have hico' : ∀ y ∈ range e, ∃ N ∈ 𝓝 y, ∃ (δ : ℝ) (hδ : 0 < δ) (c : Ico (0 : ℝ) δ ≃ₜ N),
      (c ⟨0, left_mem_Ico.2 hδ⟩ : Y) = y := forall_mem_range.2 hico
  have hext (i : ι) := hφ.isLocalMax_iff_and_isLocalMin_iff_of_forall_exists_homeomorph_Ico hF
    hico' hint (mem_range_self i) (hη i).eq_one_or_eq_neg_one
    (hQ _ (not_not.2 (mem_range_self i)) i rfl).1 (hQ _ (not_not.2 (mem_range_self i)) i rfl).2
  have hcard := ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico hF
    hico' hint hφ
  have hmax : {y ∈ range e | IsLocalMax (φ y) y} = e '' {i | η i = 1} := by
    ext y
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, (hext i).1.1 h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨mem_range_self i, (hext i).1.2 h⟩
  have hmin : {y ∈ range e | IsLocalMin (φ y) y} = e '' {i | η i = -1} := by
    ext y
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, (hext i).2.1 h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨mem_range_self i, (hext i).2.2 h⟩
  rw [hmax, hmin, ncard_image_of_injective _ he, ncard_image_of_injective _ he] at hcard
  have := finsum_mem_eq_ncard_sub_ncard (finite_univ (α := ι))
    fun i _ ↦ (hη i).eq_one_or_eq_neg_one
  simpa [hcard] using this

end TauCeti
