/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Closed orbits of the suspension flow and their orbit tori

Let `φ : M ≃ₘ^n⟮I, I⟯ M` be a diffeomorphism and `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` its
smooth mapping torus. If `x` is a periodic point of `φ` with period `d`, so `φ^[d] x = x`, then
`[t + d, x] = [t, φ^[d] x] = [t, x]`, so `t ↦ [t, x]` descends to a map

`γ : ℝ / dℤ → Y_φ`, `γ [t] = [t, x]`

(`TauCeti.SmoothMappingTorus.closedOrbit φ h`). It parametrizes the orbit of the suspension flow
through `[0, x]`: translating the parameter by `s` is the time-`s` map of the flow
(`TauCeti.SmoothMappingTorus.flow_closedOrbit`).

This file shows that `γ` is `C^n` for every positive period `d`, that its projection to the base
circle `ℝ / ℤ` has derivative one, and that it is injective exactly when `d` is the least period of
`x`. On a finite-dimensional boundaryless manifold `M`, `γ` is therefore an immersion of the
circle, and a smooth embedding exactly when `d` is the least period. Its image is the flow orbit
through `[0, x]`, so it depends neither on the period `d` (a larger period traverses the same
image several times) nor on which point of the `φ`-orbit of `x` is chosen as starting point.
The closed orbit meets each fibre `x ↦ [t, x]` of the mapping torus exactly in the points
`[t, φ^[j] x]` for `j` below the least period of `x`, so in as many points as that period.

So each periodic orbit of `φ` of least period `d` gives an embedded closed orbit of the suspension
flow, of period `d`, which meets each fibre in that periodic orbit. No compactness of `M` is
needed. For `d = 0`, the same definition parametrizes the whole trajectory on `ℝ / 0ℤ`, a copy
of `ℝ`; it need not close up. For positive periods, its velocity is the suspension vector field
`T = ∂_t`, and it is a pointwise immersion for boundaryless Banach manifolds. When the first of
two orbits has positive period, they have equal images exactly when their starting points lie on
the same orbit of `φ`, and otherwise have disjoint images. The product with a second circle
gives the orbit torus `(ℝ / ℤ) × (ℝ / dℤ) → (ℝ / ℤ) × Y_φ`, `(s, θ) ↦ (s, γ θ)`. Its image is the
product of the circle with the closed-orbit image, and it is a smooth embedding exactly when `d`
is the least period of `x`. Two orbit tori, the first of positive period, have the same image
exactly when their starting points lie on one orbit of `φ`, and disjoint images otherwise. Points of
one orbit of `φ` share their least period, so orbit tori through points of different least periods
have disjoint images whatever their periods. For instance the `k`-fold cover of the embedded orbit
torus of a point of least period `d` and, for `k ≥ 2`, the embedded orbit torus of a point of
least period `k d` have the same period `k d` but disjoint images.

## Main definitions

* `TauCeti.SmoothMappingTorus.closedOrbit φ h`: for `h : Function.IsPeriodicPt φ d x`, the map
  `ℝ / dℤ → Y_φ`, `[t] ↦ [t, x]`.
* `TauCeti.SmoothMappingTorus.closedOrbitEmbedding h hn hd`: the closed orbit through a point of
  least period `d`, as a bundled smooth embedding.
* `TauCeti.SmoothMappingTorus.orbitTorus φ h`: the orbit torus `(s, θ) ↦ (s, γ θ)` of the closed
  orbit through a periodic point.
* `TauCeti.SmoothMappingTorus.orbitTorusEmbedding h hn hd`: the orbit torus of a point of least
  period `d`, as a bundled smooth embedding.

## Main results

* `TauCeti.SmoothMappingTorus.range_closedOrbit`: the image of `γ` is the orbit of the suspension
  flow through `[0, x]`.
* `TauCeti.SmoothMappingTorus.closedOrbit_apply`,
  `TauCeti.SmoothMappingTorus.range_closedOrbit_apply`: starting at `φ x` instead of `x` translates
  the parameter by one and does not change the image.
* `TauCeti.SmoothMappingTorus.injective_closedOrbit_iff`: `γ` is injective exactly when `d` is the
  least period of `x`.
* `TauCeti.SmoothMappingTorus.mk_preimage_range_closedOrbit`,
  `TauCeti.SmoothMappingTorus.ncard_mk_preimage_range_closedOrbit`: the intersection of the image
  with the fibre at height `t` consists of the points `[t, φ^[j] x]`, `j` below the least period.
* `TauCeti.SmoothMappingTorus.mfderiv_proj_comp_mfderiv_closedOrbit`: the projection of `γ` to the
  circle `ℝ / ℤ` has derivative one.
* `TauCeti.SmoothMappingTorus.isImmersion_closedOrbit`,
  `TauCeti.SmoothMappingTorus.isSmoothEmbedding_closedOrbit_iff`: `γ` is an immersion, and it is a
  smooth embedding exactly when `d` is the least period of `x`.
* `TauCeti.SmoothMappingTorus.range_orbitTorus`,
  `TauCeti.SmoothMappingTorus.isSmoothEmbedding_orbitTorus_iff`: the orbit torus has image
  `(ℝ / ℤ) × range γ`, and it is a smooth embedding exactly when `d` is the least period of `x`.
* `TauCeti.SmoothMappingTorus.hasMFDerivAt_closedOrbit`: the velocity is the suspension vector
  field, with pointwise Banach-manifold immersion in
  `TauCeti.SmoothMappingTorus.isImmersionAt_closedOrbit`.
* `TauCeti.SmoothMappingTorus.range_closedOrbit_eq_iff`,
  `TauCeti.SmoothMappingTorus.disjoint_range_closedOrbit_iff`,
  `TauCeti.SmoothMappingTorus.range_orbitTorus_eq_iff`,
  `TauCeti.SmoothMappingTorus.disjoint_range_orbitTorus_iff`: equality and disjointness of the
  images of closed orbits and of orbit tori.
* `TauCeti.SmoothMappingTorus.disjoint_range_closedOrbit_of_minimalPeriod_ne`,
  `TauCeti.SmoothMappingTorus.disjoint_range_orbitTorus_of_minimalPeriod_ne`: closed orbits and
  orbit tori through points of different least periods have disjoint images.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (closed orbits of the mapping torus and the
  periodic orbits of the monodromy).
-/

public noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (φ : M ≃ₘ^n⟮I, I⟯ M)

variable {φ} {d : ℕ} {x : M}

variable (φ) in
/-- The closed orbit `ℝ / dℤ → Y_φ`, `[t] ↦ [t, x]`, of the suspension flow through `[0, x]`,
for a periodic point `x` of `φ` with period `d`. It is a smooth embedding of the circle when `d`
is the least period of `x` (`TauCeti.SmoothMappingTorus.isSmoothEmbedding_closedOrbit_iff`); for a
larger period it traverses the same image several times. -/
def closedOrbit (h : IsPeriodicPt φ d x) : AddCircle (d : ℝ) → SmoothMappingTorus φ :=
  (periodic_mk h).lift

variable (h : IsPeriodicPt φ d x)

/-- The closed orbit sends the class of `t` to `[t, x]`. -/
@[simp]
theorem closedOrbit_coe (t : ℝ) : closedOrbit φ h t = mk φ t x :=
  (periodic_mk h).lift_coe t

/-- Read on the real line, the closed orbit is the curve `t ↦ [t, x]`. -/
@[simp]
theorem closedOrbit_comp_coe :
    closedOrbit φ h ∘ ((↑) : ℝ → AddCircle (d : ℝ)) = fun t ↦ mk φ t x := (rfl)

/-- The point `x` of a loop `t ↦ [t, x]` in the mapping torus, parametrized by the circle `ℝ / ℤ`,
is fixed by `φ`, since `[1, x] = [0, x]`. -/
theorem apply_eq_of_forall_eq_mk {γ : AddCircle ((1 : ℕ) : ℝ) → SmoothMappingTorus φ}
    (hγ : ∀ t : ℝ, γ t = mk φ t x) : φ x = x :=
  (mk_add_one_eq_mk_iff φ 0 x).1 (by
    rw [zero_add, ← hγ, ← hγ]
    exact congrArg γ (by simp))

/-- The closed orbit is continuous. -/
theorem continuous_closedOrbit : Continuous (closedOrbit φ h) := by
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff, closedOrbit_comp_coe]
  exact (continuous_uncurry_mk φ).comp (continuous_id.prodMk continuous_const)

/-- Translating the parameter of the closed orbit by `s` is the time-`s` map of the suspension
flow. -/
@[simp]
theorem flow_closedOrbit (s : ℝ) (θ : AddCircle (d : ℝ)) :
    flow φ s (closedOrbit φ h θ) = closedOrbit φ h (θ + s) := by
  induction θ using QuotientAddGroup.induction_on with
  | H t => rw [closedOrbit_coe, flow_mk, ← AddCircle.coe_add, closedOrbit_coe]

/-- The image of the closed orbit is the orbit of the suspension flow through `[0, x]`. -/
theorem range_closedOrbit : range (closedOrbit φ h) = (flow φ).orbit (mk φ 0 x) := by
  ext z
  rw [Flow.mem_orbit_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    induction θ using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, by simp⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

/-- Starting the closed orbit at `φ x` instead of `x` translates its parameter by one. -/
theorem closedOrbit_apply (θ : AddCircle (d : ℝ)) :
    closedOrbit φ h.apply θ = closedOrbit φ h (θ + (1 : ℝ)) := by
  induction θ using QuotientAddGroup.induction_on with
  | H t => rw [closedOrbit_coe, ← AddCircle.coe_add, closedOrbit_coe, mk_add_one]

/-- The image of the closed orbit does not depend on the starting point in the `φ`-orbit of `x`. -/
theorem range_closedOrbit_apply : range (closedOrbit φ h.apply) = range (closedOrbit φ h) := by
  rw [show closedOrbit φ h.apply = closedOrbit φ h ∘ (· + ((1 : ℝ) : AddCircle (d : ℝ))) from
    funext (closedOrbit_apply h), (add_right_surjective _).range_comp]

/-- Starting the closed orbit at `φ^[j] x` instead of `x` rotates its parametrization by `j`. -/
theorem closedOrbit_apply_iterate (j : ℕ) (θ : AddCircle (d : ℝ)) :
    closedOrbit φ (h.apply_iterate j) θ = closedOrbit φ h (θ + (j : ℝ)) := by
  induction θ using QuotientAddGroup.induction_on
  rw [← QuotientAddGroup.mk_add, closedOrbit_coe, closedOrbit_coe, mk_add_natCast]

/-- The closed orbits through the points `φ^[j] x` of one periodic orbit of `φ` all have the same
image. -/
theorem range_closedOrbit_apply_iterate (j : ℕ) :
    range (closedOrbit φ (h.apply_iterate j)) = range (closedOrbit φ h) := by
  have h : closedOrbit φ (h.apply_iterate j) =
      closedOrbit φ h ∘ (· + ((j : ℝ) : AddCircle (d : ℝ))) :=
    funext (closedOrbit_apply_iterate h j)
  rw [h]
  exact (Equiv.addRight _).surjective.range_comp _

/-- The closed orbit is injective exactly when its period `d` is the least period of `x`. -/
theorem injective_closedOrbit_iff : Injective (closedOrbit φ h) ↔ minimalPeriod φ x = d := by
  constructor
  · intro hinj
    -- `γ` takes the same value at `0` and at the least period `m`, so `d` divides `m`.
    have hm : ((minimalPeriod φ x : ℝ) : AddCircle (d : ℝ)) = ((0 : ℝ) : AddCircle (d : ℝ)) :=
      hinj (by
        rw [closedOrbit_coe, closedOrbit_coe, mk_eq_mk_iff_sub_mem_zmultiples, sub_zero]
        exact AddSubgroup.mem_zmultiples _)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem).mp hm)
    rw [sub_zero, zsmul_eq_mul] at hk
    have hdvd : (d : ℤ) ∣ minimalPeriod φ x := ⟨k, by rw [mul_comm]; exact_mod_cast hk.symm⟩
    exact Nat.dvd_antisymm h.minimalPeriod_dvd (Int.natCast_dvd_natCast.mp hdvd)
  · intro hd θ θ' hθ
    induction θ using QuotientAddGroup.induction_on with | H t => ?_
    induction θ' using QuotientAddGroup.induction_on with | H s => ?_
    rw [closedOrbit_coe, closedOrbit_coe, mk_eq_mk_iff_sub_mem_zmultiples, hd] at hθ
    exact (QuotientAddGroup.eq_iff_sub_mem).mpr hθ

/-- The closed orbit meets the fibre `x ↦ [t, x]` exactly in the points `[t, (φ ^ k) x]` with
`k ∈ ℤ`. -/
theorem mk_preimage_range_closedOrbit_eq_range_zpow (t : ℝ) :
    mk φ t ⁻¹' range (closedOrbit φ h) = range fun k : ℤ ↦ (φ ^ k) x := by
  ext y
  have hrange : mk φ t y ∈ range (closedOrbit φ h) ↔ ∃ s : ℝ, mk φ s x = mk φ t y := by
    constructor
    · rintro ⟨θ, hθ⟩
      induction θ using QuotientAddGroup.induction_on with
      | H s => exact ⟨s, by rwa [closedOrbit_coe] at hθ⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, by rwa [closedOrbit_coe]⟩
  rw [mem_preimage, hrange, exists_mk_eq_mk_iff]
  rfl

/-- For a periodic point `x`, the closed orbit meets the fibre `x ↦ [t, x]` exactly in the points
`[t, φ^[j] x]` with `j` below the least period of `x`. -/
theorem mk_preimage_range_closedOrbit (hx : x ∈ periodicPts φ) (t : ℝ) :
    mk φ t ⁻¹' range (closedOrbit φ h) = (fun j ↦ φ^[j] x) '' Iio (minimalPeriod φ x) := by
  ext y
  rw [mk_preimage_range_closedOrbit_eq_range_zpow h, mem_range,
    Diffeomorph.exists_zpow_apply_eq_iff hx]
  simp

/-- The closed orbit meets each fibre of the mapping torus in exactly as many points as the least
period of `x`, which is zero when `x` is not periodic (and `Set.ncard` of an infinite set is
zero). -/
theorem ncard_mk_preimage_range_closedOrbit (t : ℝ) :
    (mk φ t ⁻¹' range (closedOrbit φ h)).ncard = minimalPeriod φ x := by
  by_cases hx : x ∈ periodicPts φ
  · rw [mk_preimage_range_closedOrbit h hx, iterate_injOn_Iio_minimalPeriod.ncard_image,
      Set.ncard_Iio_nat]
  · -- The powers `(φ ^ k) x` are pairwise distinct, so the fibre is infinite.
    have hinj : Injective fun k : ℤ ↦ (φ ^ k) x := fun a b hab ↦ by
      have hfix : IsFixedPt (φ ^ (a - b)) x := by
        have hab' : φ ^ a • x = φ ^ b • x := hab
        calc φ ^ (a - b) • x = φ ^ (-b) • φ ^ a • x := by
              rw [smul_smul, ← zpow_add, neg_add_eq_sub]
          _ = x := by rw [hab', smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
      rw [Diffeomorph.isFixedPt_zpow_iff_minimalPeriod_dvd,
        minimalPeriod_eq_zero_of_notMem_periodicPts hx] at hfix
      simp only [Nat.cast_zero, zero_dvd_iff] at hfix
      omega
    rw [minimalPeriod_eq_zero_of_notMem_periodicPts hx,
      mk_preimage_range_closedOrbit_eq_range_zpow h, (Set.infinite_range_of_injective hinj).ncard]

/-- The period `1` of a fixed point is positive, so the closed orbit through a fixed point is
parametrized by the circle `ℝ / ℤ` of period `(1 : ℕ)`. -/
instance fact_natCast_one_pos : Fact (0 < ((1 : ℕ) : ℝ)) :=
  ⟨Nat.cast_pos.2 one_pos⟩

section Topology

variable [Fact (0 < (d : ℝ))]

include h in
/-- A periodic point of positive period has positive minimal period. -/
private theorem minimalPeriod_pos : 0 < minimalPeriod φ x :=
  h.minimalPeriod_pos (Nat.cast_pos.1 (Fact.out : (0 : ℝ) < d))

/-- The point `[t, y]` lies on the closed orbit of `x` exactly when `y` lies on the forward orbit
of `x` under `φ`. -/
theorem mk_mem_range_closedOrbit_iff {t : ℝ} {y : M} :
    mk φ t y ∈ range (closedOrbit φ h) ↔ ∃ j : ℕ, (⇑φ)^[j] x = y := by
  have hd : 0 < d := Nat.cast_pos.1 (Fact.out : (0 : ℝ) < d)
  rw [← Set.mem_preimage, mk_preimage_range_closedOrbit h ⟨d, hd, h⟩]
  refine Iff.trans ?_ (mem_periodicOrbit_iff ⟨d, hd, h⟩)
  simp only [periodicOrbit, Cycle.mem_coe_iff, List.mem_map, List.mem_range, Set.mem_image,
    Set.mem_Iio]

/-- A fibre `{[t, y]}` of the projection to the circle meets the closed orbit of `x` exactly in the
points `[t, φ^[j] x]` with `j` less than the minimal period of `x`. -/
theorem range_closedOrbit_inter_preimage_proj (t : ℝ) :
    range (closedOrbit φ h) ∩ proj φ ⁻¹' {(t : UnitAddCircle)} =
      range fun j : Fin (minimalPeriod φ x) ↦ mk φ t ((⇑φ)^[j] x) := by
  have hpos := minimalPeriod_pos h
  rw [← range_mk]
  ext z
  constructor
  · rintro ⟨hz, y, rfl⟩
    obtain ⟨j, rfl⟩ := (mk_mem_range_closedOrbit_iff h).1 hz
    exact ⟨⟨j % minimalPeriod φ x, Nat.mod_lt _ hpos⟩, by simp [iterate_mod_minimalPeriod_eq]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(mk_mem_range_closedOrbit_iff h).2 ⟨j, rfl⟩, mem_range_self _⟩

omit [Fact (0 < (d : ℝ))] in
/-- The `Set.ncard` of the intersection of the closed orbit of `x` with a fibre of the projection
to the circle is the minimal period of `x`. For periodic `x` this is the number of intersection
points; a nonperiodic `x` (possible only when `d = 0`) has minimal period zero and meets the fibre
in an infinite set, whose `Set.ncard` is also zero. -/
theorem ncard_range_closedOrbit_inter_preimage_proj (t : ℝ) :
    (range (closedOrbit φ h) ∩ proj φ ⁻¹' {(t : UnitAddCircle)}).ncard = minimalPeriod φ x := by
  rw [← range_mk, ← image_preimage_eq_inter_range, ncard_image_of_injective _ (mk_injective φ t),
    ncard_mk_preimage_range_closedOrbit h]

variable {y : M} {e : ℕ} (hy : IsPeriodicPt φ e y)

/-- Two closed orbits have the same image exactly when their starting points lie on the same
orbit of `φ`. -/
theorem range_closedOrbit_eq_iff :
    range (closedOrbit φ h) = range (closedOrbit φ hy) ↔ ∃ j : ℕ, (⇑φ)^[j] x = y := by
  constructor
  · intro heq
    rw [← mk_mem_range_closedOrbit_iff h (t := 0), heq]
    exact ⟨0, closedOrbit_coe hy 0⟩
  · rintro ⟨j, rfl⟩
    rw [← range_closedOrbit_apply_iterate h j, range_closedOrbit, range_closedOrbit]

/-- Two closed orbits have disjoint images exactly when their starting points lie on different
orbits of `φ`. -/
theorem disjoint_range_closedOrbit_iff :
    Disjoint (range (closedOrbit φ h)) (range (closedOrbit φ hy)) ↔ ¬∃ j : ℕ, (⇑φ)^[j] x = y := by
  constructor
  · intro hdisj hj
    rw [(range_closedOrbit_eq_iff h hy).2 hj] at hdisj
    exact (range_nonempty (closedOrbit φ hy)).ne_empty (disjoint_self.1 hdisj)
  · intro hne
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨θ, rfl⟩ hθ
    induction θ using QuotientAddGroup.induction_on
    rw [closedOrbit_coe, mk_mem_range_closedOrbit_iff h] at hθ
    exact hne hθ

/-- Closed orbits through points of different least periods have disjoint images, whatever their
periods: the points of one orbit of `φ` share their least period. -/
theorem disjoint_range_closedOrbit_of_minimalPeriod_ne
    (hxy : minimalPeriod φ x ≠ minimalPeriod φ y) :
    Disjoint (range (closedOrbit φ h)) (range (closedOrbit φ hy)) := by
  refine (disjoint_range_closedOrbit_iff h hy).2 fun ⟨j, hj⟩ ↦ hxy ?_
  rw [← hj, minimalPeriod_apply_iterate ⟨d, Nat.cast_pos.1 (Fact.out : (0 : ℝ) < d), h⟩]

/-- For the minimal period, the closed orbit is a closed embedding of the circle `ℝ / dℤ`. -/
theorem isClosedEmbedding_closedOrbit [T2Space M] [LocallyCompactSpace M]
    (hd : minimalPeriod φ x = d) : Topology.IsClosedEmbedding (closedOrbit φ h) :=
  (continuous_closedOrbit h).isClosedEmbedding ((injective_closedOrbit_iff h).2 hd)

end Topology

/-! ### Smoothness -/

section Manifold

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I n M] [Fact (0 < (d : ℝ))]

/-- The closed orbit is `C^n`. -/
theorem contMDiff_closedOrbit : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) n (closedOrbit φ h) := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (d : ℝ) n).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  rw [closedOrbit_comp_coe]
  exact (contMDiff_uncurry_mk φ).comp (contMDiff_id.prodMk contMDiff_const)

/-- The projection of the closed orbit to the circle `ℝ / ℤ` has derivative one: the derivative
of the projection `[t, x] ↦ [t]` undoes the derivative of the closed orbit. -/
theorem mfderiv_proj_comp_mfderiv_closedOrbit (hn : n ≠ 0) (θ : AddCircle (d : ℝ)) :
    (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (closedOrbit φ h θ)).comp
      (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ h) θ) = ContinuousLinearMap.id ℝ ℝ := by
  induction θ using QuotientAddGroup.induction_on with | H t => ?_
  -- The projection of `γ` lifts the identity of `ℝ`, so it has derivative one.
  have hlift : (proj φ ∘ closedOrbit φ h) ∘ ((↑) : ℝ → AddCircle (d : ℝ)) =
      ((↑) : ℝ → UnitAddCircle) ∘ id :=
    funext fun s ↦ by simp
  have hderiv := AddCircle.hasMFDerivAt_of_comp_coe_eq hlift (hasFDerivAt_id t)
  have hproj := ((contMDiff_proj φ).mdifferentiableAt hn :
    MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (closedOrbit φ h t))
  have hγ := ((contMDiff_closedOrbit h).mdifferentiableAt hn :
    MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ h) t)
  rw [← mfderiv_comp _ hproj hγ, hderiv.mfderiv]

/-- The derivative of the closed orbit is injective at every point. -/
theorem injective_mfderiv_closedOrbit (hn : n ≠ 0) (θ : AddCircle (d : ℝ)) :
    Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ h) θ) := fun v w hvw ↦ by
  have hvw' := congrArg (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (closedOrbit φ h θ)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    mfderiv_proj_comp_mfderiv_closedOrbit h hn θ] at hvw'
  exact hvw'

/-- The closed orbit is an immersion at every point: the differential of the projection to the
circle is a continuous linear left inverse of its differential. This holds for `C^n` Banach
manifolds `M` with `1 ≤ n`, with no finite-dimensionality assumption. -/
theorem isImmersionAt_closedOrbit [CompleteSpace E] [I.Boundaryless] (hn : 1 ≤ n)
    (θ : AddCircle (d : ℝ)) :
    IsImmersionAt 𝓘(ℝ) (𝓘(ℝ).prod I) n (closedOrbit φ h) θ := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine (contMDiff_closedOrbit h).contMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv
    isOpen_univ (mem_univ θ) hn ?_
  -- Both tangent spaces of the circle are `ℝ`, read in the charts of the circle.
  exact ⟨(mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (closedOrbit φ h θ) : ℝ × E →L[ℝ] ℝ),
    fun c ↦ congrArg (fun L ↦ L c) (mfderiv_proj_comp_mfderiv_closedOrbit h hn0 θ)⟩

variable [I.Boundaryless] [FiniteDimensional ℝ E]

/-- The closed orbit is an immersion of the circle, for every positive period `d`. -/
theorem isImmersion_closedOrbit (hn : 1 ≤ n) :
    IsImmersion 𝓘(ℝ) (𝓘(ℝ).prod I) n (closedOrbit φ h) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  exact (contMDiff_closedOrbit h).isImmersion_of_injective_mfderiv hn
    (injective_mfderiv_closedOrbit h hn0)

/-- The closed orbit is a smooth embedding of the circle exactly when its period `d` is the least
period of `x`. -/
theorem isSmoothEmbedding_closedOrbit_iff (hn : 1 ≤ n) :
    IsSmoothEmbedding 𝓘(ℝ) (𝓘(ℝ).prod I) n (closedOrbit φ h) ↔ minimalPeriod φ x = d := by
  rw [← injective_closedOrbit_iff h]
  exact ⟨fun he ↦ he.isEmbedding.injective, fun hinj ↦ ⟨isImmersion_closedOrbit h hn,
    ((contMDiff_closedOrbit h).continuous.isClosedEmbedding hinj).isEmbedding⟩⟩

/-- The closed orbit through a point of least period `d`, as a bundled `C^n` smooth embedding of
the circle `ℝ / dℤ` into the mapping torus. -/
def closedOrbitEmbedding (hn : 1 ≤ n) (hd : minimalPeriod φ x = d) :
    TauCeti.SmoothEmbedding 𝓘(ℝ) (𝓘(ℝ).prod I) n (AddCircle (d : ℝ)) (SmoothMappingTorus φ) :=
  .ofIsSmoothEmbedding (closedOrbit φ h) ((isSmoothEmbedding_closedOrbit_iff h hn).2 hd)

/-- The underlying map of `TauCeti.SmoothMappingTorus.closedOrbitEmbedding` is the closed orbit. -/
@[simp]
theorem coe_closedOrbitEmbedding (hn : 1 ≤ n) (hd : minimalPeriod φ x = d) :
    ⇑(closedOrbitEmbedding h hn hd) = closedOrbit φ h :=
  TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

end Manifold

section VectorField

variable [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {x : M} {d : ℕ} (hx : IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]

/-- The closed orbit is an integral curve of the vector field `T = ∂_t`: its velocity at `θ` is
`T (γ θ)`. -/
theorem hasMFDerivAt_closedOrbit (θ : AddCircle (d : ℝ)) :
    HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ hx) θ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (timeVectorField φ (closedOrbit φ hx θ))) := by
  induction θ using QuotientAddGroup.induction_on with | H t => ?_
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ hx) t :=
    ((contMDiff_closedOrbit hx) _).mdifferentiableAt (by simp)
  -- Read on `ℝ`, the closed orbit is the orbit `s ↦ [s, x]` of the suspension flow.
  have hc : closedOrbit φ hx ∘ ((↑) : ℝ → AddCircle (d : ℝ)) = fun s ↦ flow φ s (mk φ 0 x) := by
    simp only [closedOrbit_comp_coe, flow_mk, zero_add]
  have hlift : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ hx ∘ ((↑) : ℝ → AddCircle (d : ℝ)))
      t ((1 : ℝ →L[ℝ] ℝ).smulRight (timeVectorField φ (closedOrbit φ hx t))) := by
    have h := isMIntegralCurve_flow φ (mk φ 0 x) t
    have hp : flow φ t (mk φ 0 x) = closedOrbit φ hx t := by simp
    beta_reduce at h
    rwa [hp, ← hc] at h
  rw [← AddCircle.mfderiv_comp_coe.symm.trans hlift.mfderiv]
  exact hd.hasMFDerivAt

/-- The velocity of the closed orbit at `θ` is `T (γ θ)`. -/
theorem mfderiv_closedOrbit (θ : AddCircle (d : ℝ)) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ hx) θ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (timeVectorField φ (closedOrbit φ hx θ)) :=
  (hasMFDerivAt_closedOrbit hx θ).mfderiv

end VectorField

/-! ### Orbit tori -/

section OrbitTorus

variable (φ) in
/-- The orbit torus `(ℝ / ℤ) × (ℝ / dℤ) → (ℝ / ℤ) × Y_φ`, `(s, θ) ↦ (s, γ θ)`, of the closed orbit
`γ` of the suspension flow through a point `x` of period `d`
(`TauCeti.SmoothMappingTorus.closedOrbit`). It is a smooth embedding exactly when `d` is the least
period of `x` (`TauCeti.SmoothMappingTorus.isSmoothEmbedding_orbitTorus_iff`). -/
def orbitTorus : UnitAddCircle × AddCircle (d : ℝ) → UnitAddCircle × SmoothMappingTorus φ :=
  Prod.map id (closedOrbit φ h)

/-- The orbit torus sends `(s, θ)` to `(s, γ θ)`. -/
@[simp]
theorem orbitTorus_apply (p : UnitAddCircle × AddCircle (d : ℝ)) :
    orbitTorus φ h p = (p.1, closedOrbit φ h p.2) :=
  (rfl)

/-- The orbit torus is the product map of the identity of `ℝ / ℤ` with the closed orbit. -/
theorem orbitTorus_eq_prodMap : orbitTorus φ h = Prod.map id (closedOrbit φ h) :=
  (rfl)

/-- The image of the orbit torus is the product of the circle `ℝ / ℤ` with the image of the closed
orbit. -/
theorem range_orbitTorus : range (orbitTorus φ h) = univ ×ˢ range (closedOrbit φ h) := by
  rw [orbitTorus_eq_prodMap, range_prodMap, range_id]

/-- The orbit torus is injective exactly when `d` is the least period of `x`. -/
theorem injective_orbitTorus_iff : Injective (orbitTorus φ h) ↔ minimalPeriod φ x = d := by
  rw [← injective_closedOrbit_iff h, orbitTorus, Prod.map_injective]
  exact and_iff_right injective_id

/-- The orbit torus is continuous. -/
@[continuity, fun_prop]
theorem continuous_orbitTorus : Continuous (orbitTorus φ h) :=
  continuous_id.prodMap (continuous_closedOrbit h)

section Image

variable [Fact (0 < (d : ℝ))] {y : M} {e : ℕ} (hy : IsPeriodicPt φ e y)

/-- Two orbit tori have the same image exactly when their starting points lie on the same orbit of
`φ`. Their periods may differ: a multiple cover has the image of the embedded torus beneath it. -/
theorem range_orbitTorus_eq_iff :
    range (orbitTorus φ h) = range (orbitTorus φ hy) ↔ ∃ j : ℕ, (⇑φ)^[j] x = y := by
  rw [range_orbitTorus, range_orbitTorus, ← range_closedOrbit_eq_iff h hy,
    prod_eq_prod_iff_of_nonempty (univ_nonempty.prod (range_nonempty _)), and_iff_right rfl]

/-- Two orbit tori have disjoint images exactly when their starting points lie on different orbits
of `φ`. -/
theorem disjoint_range_orbitTorus_iff :
    Disjoint (range (orbitTorus φ h)) (range (orbitTorus φ hy)) ↔ ¬∃ j : ℕ, (⇑φ)^[j] x = y := by
  rw [range_orbitTorus, range_orbitTorus, disjoint_prod, disjoint_univ, univ_eq_empty_iff,
    or_iff_right (not_isEmpty_of_nonempty UnitAddCircle), disjoint_range_closedOrbit_iff h hy]

/-- Orbit tori through points of different least periods have disjoint images, whatever their
periods. So for `k ≥ 2` the `k`-fold cover of the embedded orbit torus of a point of least
period `d`, which has period `k d`, and the embedded orbit torus of a point of least period `k d`
have disjoint images. -/
theorem disjoint_range_orbitTorus_of_minimalPeriod_ne
    (hxy : minimalPeriod φ x ≠ minimalPeriod φ y) :
    Disjoint (range (orbitTorus φ h)) (range (orbitTorus φ hy)) := by
  rw [range_orbitTorus, range_orbitTorus, disjoint_prod]
  exact Or.inr (disjoint_range_closedOrbit_of_minimalPeriod_ne h hy hxy)

end Image

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I n M] [Fact (0 < (d : ℝ))]

/-- The orbit torus is `C^n`. -/
theorem contMDiff_orbitTorus :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n (orbitTorus φ h) :=
  contMDiff_id.prodMap (contMDiff_closedOrbit h)

/-- The orbit torus is a smooth embedding exactly when `d` is the least period of `x`. -/
theorem isSmoothEmbedding_orbitTorus_iff [I.Boundaryless] [FiniteDimensional ℝ E] (hn : 1 ≤ n) :
    Manifold.IsSmoothEmbedding (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n (orbitTorus φ h) ↔
      minimalPeriod φ x = d := by
  refine ⟨fun he ↦ (injective_orbitTorus_iff h).1 he.isEmbedding.injective, fun hd ↦ ?_⟩
  exact Manifold.IsSmoothEmbedding.id.prodMap ((isSmoothEmbedding_closedOrbit_iff h hn).2 hd)

/-- The orbit torus of a point of least period `d`, as a bundled `C^n` smooth embedding of the
torus `(ℝ / ℤ) × (ℝ / dℤ)` into `(ℝ / ℤ) × Y_φ`. -/
def orbitTorusEmbedding [I.Boundaryless] [FiniteDimensional ℝ E] (hn : 1 ≤ n)
    (hd : minimalPeriod φ x = d) :
    TauCeti.SmoothEmbedding (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × AddCircle (d : ℝ)) (UnitAddCircle × SmoothMappingTorus φ) :=
  .ofIsSmoothEmbedding (orbitTorus φ h) ((isSmoothEmbedding_orbitTorus_iff h hn).2 hd)

/-- The underlying map of `TauCeti.SmoothMappingTorus.orbitTorusEmbedding` is the orbit torus. -/
@[simp]
theorem coe_orbitTorusEmbedding [I.Boundaryless] [FiniteDimensional ℝ E] (hn : 1 ≤ n)
    (hd : minimalPeriod φ x = d) :
    ⇑(orbitTorusEmbedding h hn hd) = orbitTorus φ h :=
  TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

end OrbitTorus

end SmoothMappingTorus

end TauCeti
