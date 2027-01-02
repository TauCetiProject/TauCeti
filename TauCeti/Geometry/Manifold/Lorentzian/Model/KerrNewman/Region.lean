/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Coframe
public import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Normed.Module.Connected.Convex

/-!
# Regions and blocks of the Kerr–Newman–(anti-)de Sitter family

The coordinates `(t, r, θ, φ)`, or `(v, r, θ, φ_*)`, of the Kerr–Newman–(anti-)de Sitter metrics are
used where `0 < θ < π` and `ρ² ≠ 0`. This file describes the open sets that a set `I` of radii cuts
out there,

`{(t, r, θ, φ) | r ∈ I, 0 < θ < π, ρ² ≠ 0}`,

and shows that such a set is preconnected when `I` is an interval, possibly empty, which for `a = 0`
must not contain `0`. For `a ≠ 0` the interval may contain `0`: the ring `ρ² = 0` has codimension
two.

A *Boyer–Lindquist block* is a connected component of `{ρ² Δ_r ≠ 0}`. Away from the axis, the block
of a point is the region over an interval of radii: the component of its radius in `{Δ_r ≠ 0}`,
from which `0` is removed when `a = 0`.

## Main definitions

* `TauCeti.Manifold.knadsRegion`: the region over an open set of radii.
* `TauCeti.Manifold.knadsBlockRadii`: the radii with `Δ_r ≠ 0`, without `0` when `a = 0`.

## Main results

* `TauCeti.Manifold.isPreconnected_knadsRegion`: the region over an interval is preconnected.
* `TauCeti.Manifold.connectedComponentIn_knadsRegion`: the components of a region are the regions
  over the components of the set of radii.
* `TauCeti.Manifold.mem_knadsRegion_knadsBlockRadii_iff`: the region over `knadsBlockRadii` is
  `{0 < θ < π, ρ² Δ_r ≠ 0}`, so its components are the blocks.

## References

* R. H. Boyer, R. W. Lindquist, *Maximal analytic extension of the Kerr metric*,
  J. Math. Phys. **8** (1967), 265–281.
* B. O'Neill, *The Geometry of Kerr Black Holes*, A K Peters (1995), Ch. 2.
-/

public section

noncomputable section

open Real Set TopologicalSpace

namespace TauCeti.Manifold

/-- The region `{r ∈ I, 0 < θ < π, ρ² ≠ 0}` of `ℝ⁴` over an open set `I` of radii, in coordinates
`(t, r, θ, φ)` or `(v, r, θ, φ_*)`. -/
def knadsRegion (a : ℝ) (I : Opens ℝ) : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | x 1 ∈ I ∧ x 2 ∈ Ioo 0 π ∧ knadsRhoSq a (x 1) (x 2) ≠ 0}
  is_open' := (I.isOpen.preimage (by fun_prop)).inter <|
    (isOpen_Ioo.preimage (by fun_prop)).inter <| isOpen_ne_fun
      (((contDiff_knadsRhoSq (k := 0)).continuous).comp (by fun_prop :
        Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 1, x 2))) continuous_const

variable {a : ℝ} {I J : Opens ℝ} {x : EuclideanSpace ℝ (Fin 4)}

@[simp]
theorem mem_knadsRegion :
    x ∈ knadsRegion a I ↔ x 1 ∈ I ∧ x 2 ∈ Ioo 0 π ∧ knadsRhoSq a (x 1) (x 2) ≠ 0 :=
  Iff.rfl

/-- The point with coordinates `t, r, θ, φ` is in the region exactly when `r ∈ I`,
`0 < θ < π` and `ρ² ≠ 0`. -/
theorem toLp_mem_knadsRegion {t r θ φ : ℝ} :
    !₂[t, r, θ, φ] ∈ knadsRegion a I ↔ r ∈ I ∧ θ ∈ Ioo 0 π ∧ knadsRhoSq a r θ ≠ 0 := by
  simp [mem_knadsRegion]

/-- A larger set of radii gives a larger region. -/
@[gcongr]
theorem knadsRegion_mono (h : I ≤ J) : knadsRegion a I ≤ knadsRegion a J :=
  fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- On a region `ρ²` and `sin θ` do not vanish, so the Kerr-star metric is Lorentzian there when
`Ξ > 0`. -/
theorem knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion (hx : x ∈ knadsRegion a I) :
    knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ sin (x 2) ≠ 0 :=
  ⟨hx.2.2, (sin_pos_of_mem_Ioo hx.2.1).ne'⟩

/-- On the region over a set of radii without zeros of `Δ_r` the Boyer–Lindquist metric is
defined. -/
theorem knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion {M e Λ : ℝ}
    (hΔ : ∀ r ∈ I, knadsDeltaR M a e Λ r ≠ 0) :
    ∀ x ∈ knadsRegion a I, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧
      sin (x 2) ≠ 0 :=
  fun _ hx ↦ ⟨hx.2.2, hΔ _ hx.1, (knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion hx).2⟩

/-- Every radius `r`, with `r ≠ 0` when `a = 0`, occurs in the region over a set containing it. -/
theorem exists_mem_knadsRegion {r : ℝ} (hr : r ∈ I) (h : a ≠ 0 ∨ r ≠ 0) :
    ∃ x ∈ knadsRegion a I, x 1 = r := by
  refine ⟨!₂[0, r, π / 4, 0], toLp_mem_knadsRegion.mpr ⟨hr, ?_, ?_⟩, by simp⟩
  · exact ⟨div_pos pi_pos four_pos, div_lt_self pi_pos (by norm_num)⟩
  have hcos : cos (π / 4) ≠ 0 := by rw [cos_pi_div_four]; positivity
  rw [Ne, knadsRhoSq_eq_zero_iff]
  rintro ⟨h0, hcos0⟩
  exact h.elim (fun ha ↦ mul_ne_zero ha hcos hcos0) fun hr0 ↦ hr0 h0

/-! ### Preconnectedness and components -/

/-- The half-plane set `{(r, θ) | r ∈ I, 0 < θ < π, ρ² ≠ 0}` is preconnected when `I` is an
interval, without `0` if `a = 0`: it is convex, with at most the point `(0, π/2)` removed. -/
private theorem isPreconnected_setOf_knadsRhoSq_ne_zero (hI : IsPreconnected (I : Set ℝ))
    (h : a ≠ 0 ∨ (0 : ℝ) ∉ I) :
    IsPreconnected {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ Ioo 0 π ∧ knadsRhoSq a p.1 p.2 ≠ 0} := by
  have hconv : Convex ℝ ((I : Set ℝ) ×ˢ Ioo 0 π) := hI.ordConnected.convex.prod (convex_Ioo 0 π)
  rcases (I : Set ℝ).eq_empty_or_nonempty with hI0 | hI0
  · exact Subsingleton.isPreconnected fun p hp ↦
      (eq_empty_iff_forall_notMem.mp hI0 _ hp.1).elim
  by_cases ha : a = 0
  · convert hconv.isPreconnected using 1
    ext p
    have h0 : p.1 ∈ I → p.1 ≠ 0 := fun hp hp0 ↦ (h.resolve_left (not_not.mpr ha)) (hp0 ▸ hp)
    simp only [ha, knadsRhoSq_zero_left, mem_ofPred_eq, mem_prod, SetLike.mem_coe]
    exact ⟨fun hp ↦ ⟨hp.1, hp.2.1⟩, fun hp ↦ ⟨hp.1, hp.2, pow_ne_zero 2 (h0 hp.1)⟩⟩
  · have hopen : IsOpen ((I : Set ℝ) ×ˢ Ioo 0 π) := I.isOpen.prod isOpen_Ioo
    convert (hconv.isConnected_sdiff_singleton (by simp [one_add_one_eq_two])
      (hopen.interior_eq.symm ▸ hI0.prod (nonempty_Ioo.mpr pi_pos))
      ((0 : ℝ), π / 2)).isPreconnected using 1
    ext ⟨r, θ⟩
    have hcos (hθ : θ ∈ Ioo 0 π) : cos θ = 0 ↔ θ = π / 2 := by
      rw [← cos_pi_div_two]
      exact injOn_cos.eq_iff (Ioo_subset_Icc_self hθ) ⟨by positivity, by linarith [pi_pos]⟩
    simp only [Ne, knadsRhoSq_eq_zero_iff, mul_eq_zero, ha, false_or, mem_ofPred_eq, mem_sdiff,
      mem_prod, SetLike.mem_coe, mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun hp ↦ ⟨⟨hp.1, hp.2.1⟩, by rw [← hcos hp.2.1]; exact hp.2.2⟩,
      fun hp ↦ ⟨hp.1.1, hp.1.2, by rw [hcos hp.1.2]; exact hp.2⟩⟩

/-- **The region over an interval is preconnected.** When `a = 0` the interval must not contain `0`;
when `a ≠ 0` it may, because the ring `ρ² = 0` has codimension two. -/
theorem isPreconnected_knadsRegion (hI : IsPreconnected (I : Set ℝ)) (h : a ≠ 0 ∨ (0 : ℝ) ∉ I) :
    IsPreconnected (knadsRegion a I : Set (EuclideanSpace ℝ (Fin 4))) := by
  have hΦ : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ !₂[p.2.1, p.1.1, p.1.2, p.2.2] := by fun_prop
  convert ((isPreconnected_setOf_knadsRhoSq_ne_zero hI h).prod isPreconnected_univ).image _
    hΦ.continuousOn using 1
  ext x
  constructor
  · exact fun hx ↦ ⟨((x 1, x 2), (x 0, x 3)), ⟨hx, mem_univ _⟩, by ext i; fin_cases i <;> simp⟩
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact toLp_mem_knadsRegion.mpr hp

/-- **The components of a region** are the regions over the components of its set of radii. When
`a = 0` the radii must be nonzero. -/
theorem connectedComponentIn_knadsRegion (h : a ≠ 0 ∨ (0 : ℝ) ∉ I) (hx : x ∈ knadsRegion a I) :
    connectedComponentIn (knadsRegion a I) x =
      knadsRegion a ⟨connectedComponentIn I (x 1), I.isOpen.connectedComponentIn⟩ := by
  refine subset_antisymm (fun y hy ↦ ?_) (IsPreconnected.subset_connectedComponentIn
    (isPreconnected_knadsRegion isPreconnected_connectedComponentIn
      (h.imp_right fun h0 h1 ↦ h0 (connectedComponentIn_subset _ _ h1)))
    ⟨mem_connectedComponentIn hx.1, hx.2⟩ (knadsRegion_mono (connectedComponentIn_subset _ _)))
  have hsub := connectedComponentIn_subset (knadsRegion a I : Set (EuclideanSpace ℝ (Fin 4))) x
  refine ⟨?_, (hsub hy).2⟩
  have hr : Continuous fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 := by fun_prop
  exact (isPreconnected_connectedComponentIn.image _ hr.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn hx)) (image_subset_iff.mpr fun z hz ↦
      (hsub hz).1) (mem_image_of_mem _ hy)

/-! ### Blocks -/

/-- The radii with `Δ_r ≠ 0`, without `0` when `a = 0`. The region over them is
`{0 < θ < π, ρ² Δ_r ≠ 0}`. -/
def knadsBlockRadii (M a e Λ : ℝ) : Opens ℝ where
  carrier := {r | knadsDeltaR M a e Λ r ≠ 0 ∧ (a ≠ 0 ∨ r ≠ 0)}
  is_open' := (isOpen_ne_fun (contDiff_knadsDeltaR (k := 0) M e Λ).continuous
    continuous_const).inter (isOpen_const.union (isOpen_ne_fun continuous_id continuous_const))

variable {M e Λ : ℝ}

@[simp]
theorem mem_knadsBlockRadii {r : ℝ} :
    r ∈ knadsBlockRadii M a e Λ ↔ knadsDeltaR M a e Λ r ≠ 0 ∧ (a ≠ 0 ∨ r ≠ 0) :=
  Iff.rfl

/-- The region over `knadsBlockRadii` is `{0 < θ < π, ρ² Δ_r ≠ 0}`: its components are the
Boyer–Lindquist blocks, away from the axis. -/
theorem mem_knadsRegion_knadsBlockRadii_iff :
    x ∈ knadsRegion a (knadsBlockRadii M a e Λ) ↔
      x 2 ∈ Ioo 0 π ∧ knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 := by
  rw [mem_knadsRegion, mem_knadsBlockRadii]
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1.1⟩, fun h ↦ ⟨⟨h.2.2, ?_⟩, h.1, h.2.1⟩⟩
  by_contra! h0
  exact h.2.1 (knadsRhoSq_eq_zero_iff.mpr ⟨h0.2, by simp [h0.1]⟩)

/-- **Boyer–Lindquist blocks.** Away from the axis, the block of a point of `{ρ² Δ_r ≠ 0}` is the
region over the interval of `knadsBlockRadii` that contains its radius. -/
theorem connectedComponentIn_knadsRegion_knadsBlockRadii
    (hx : x ∈ knadsRegion a (knadsBlockRadii M a e Λ)) :
    connectedComponentIn (knadsRegion a (knadsBlockRadii M a e Λ)) x =
      knadsRegion a ⟨connectedComponentIn (knadsBlockRadii M a e Λ) (x 1),
        (knadsBlockRadii M a e Λ).isOpen.connectedComponentIn⟩ :=
  connectedComponentIn_knadsRegion (by by_cases ha : a = 0 <;> simp [ha]) hx

end TauCeti.Manifold
