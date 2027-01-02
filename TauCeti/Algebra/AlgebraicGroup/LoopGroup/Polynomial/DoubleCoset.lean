/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Basic
public import TauCeti.GroupTheory.DoubleCoset.Map
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Lifting
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Double cosets of polynomial loops

Let `G = Spec H` be a smooth affine group over a commutative ring `k`, let `λ` be a cocharacter of
`G`, and let `R` be a commutative `k`-algebra. This file compares the double coset of the loop `t^λ`
for the positive polynomial loops `G(R[t])` in `G(R[t, t⁻¹])` with its double coset for the positive
formal loops `G(R⟦t⟧)` in `G(R⸨t⸩)`.

The main point is that `G(R⟦t⟧)` and its subgroup `G(R[t])` have the same orbit of `t^λ` in
`G(R⸨t⸩) / G(R⟦t⟧)`. Equivalently, `G(R⟦t⟧) = G(R[t]) · Stab(t^λ)`, where
`Stab(t^λ) = G(R⟦t⟧) ∩ t^λ G(R⟦t⟧) t^(-λ)`. It follows that a polynomial loop that lies in
`G(R⟦t⟧) t^λ G(R⟦t⟧)` already lies in `G(R[t]) t^λ G(R[t])`. If these formal double cosets cover
`G(R⸨t⸩)`, as in the Cartan decomposition of a split reductive group over a field, then

  `G(R[t]) \ G(R[t, t⁻¹]) / G(R[t]) → G(R⟦t⟧) \ G(R⸨t⸩) / G(R⟦t⟧)`

is bijective. Injectivity of the map of cosets `G(R[t, t⁻¹]) / G(R[t]) → G(R⸨t⸩) / G(R⟦t⟧)` alone
does not give this, because the group acting on the left is larger on the right side.

## The factorization

Write a positive loop as `g = g₀ k` with `g₀` constant and `k` congruent to `1` modulo `t`. The
Iwahori factorization gives `k = v z u` with `v ∈ U(λ)`, `z ∈ Z(λ)` and `u ∈ U(-λ)`, and `z u` is in
the stabilizer. Points of `U(λ)` lift along the surjections `R[t] → R⟦t⟧ ⧸ (t ^ N)`
(`TauCeti.Cocharacter.exists_mem_unipotent_mapValue_eq`), so `v = p w` with `p ∈ U(λ)(R[t])` and `w`
congruent to `1` modulo `t ^ N`. For large `N`, the loop `w` is in the stabilizer too.

## Main results

* `TauCeti.Cocharacter.exists_mapValue_coeToPowerSeries_mul_eq`: the factorization
  `G(R⟦t⟧) = G(R[t]) · Stab(t^λ)`.
* `TauCeti.Cocharacter.doubleCoset_loopPoint_range_comp_eq`: the orbits of `t^λ` for `G(R[t])` and
  for `G(R⟦t⟧)` agree.
* `TauCeti.Cocharacter.mapValue_toLaurentSeriesAlgHom_mem_doubleCoset_loopPoint_iff`: a polynomial
  loop is in the formal double coset of `t^λ` exactly when it is in the polynomial one.
* `TauCeti.Cocharacter.quotientMap_toLaurentSeriesAlgHom_bijective`: the comparison of double coset
  spaces is bijective if the double cosets of the loops `t^λ` cover `G(R⸨t⸩)`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), Section 2.1, for the orbits of `t^λ` and their stabilizers.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1, for the dynamic subgroups.
-/

public section

open WithConv TauCeti.HopfAlgebra DoubleCoset
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.Cocharacter

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {R : Type w} [CommRing R] [Algebra k R]

/-- **Polynomial approximation in `U(λ)`.** If `U(λ)` is formally smooth, every point `v` of
`U(λ)` over `R⟦t⟧` is a point over `R[t]` times a point congruent to `1` modulo `t ^ N`. -/
theorem exists_mem_unipotent_mapValue_coeToPowerSeries_mul_eq (l : H →ₐc[k] k[T;T⁻¹])
    [Algebra.FormallySmooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    {v : WithConv (H →ₐ[k] R⟦X⟧)} (hv : v ∈ unipotent R⟦X⟧ l) (N : ℕ) :
    ∃ p ∈ unipotent (Polynomial R) l,
      ∃ w ∈ congruenceSubgroup k H (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ N}) ⊓ unipotent R⟦X⟧ l,
        AlgHom.mapValue ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k) p * w = v := by
  let c := (Polynomial.coeToPowerSeries.algHom (R := R) R).restrictScalars k
  let π := Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ N})
  have hsurj : Function.Surjective (π.comp c) := fun q ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨PowerSeries.trunc N s, Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
    simpa [c, Polynomial.coeToPowerSeries.algHom_apply, Ideal.mem_span_singleton] using
      PowerSeries.X_pow_dvd_sub_trunc N s
  obtain ⟨p, hp, hpv⟩ := exists_mem_unipotent_mapValue_eq l hsurj (unipotent_le_comap π hv)
  refine ⟨p, hp, (AlgHom.mapValue c p)⁻¹ * v, Subgroup.mem_inf.mpr
    ⟨?_, mul_mem (inv_mem (unipotent_le_comap c hp)) hv⟩, mul_inv_cancel_left _ _⟩
  rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, AlgHom.mapValue_mapValue, hpv,
    inv_mul_cancel]

/-- **Positive polynomial loops and the stabilizer of `t^λ` generate the positive loops**: for a
smooth affine group, every `g ∈ G(R⟦t⟧)` is a product `p s` with `p ∈ G(R[t])` and `s` in the
stabilizer `G(R⟦t⟧) ∩ t^λ G(R⟦t⟧) t^(-λ)`. -/
theorem exists_mapValue_coeToPowerSeries_mul_eq [Algebra.Smooth k H]
    (l : H →ₐc[k] k[T;T⁻¹]) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    ∃ p : WithConv (H →ₐ[k] Polynomial R), ∃ s ∈ positiveLoopStabilizer (loopPoint k l) R,
      AlgHom.mapValue ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k) p * s = g := by
  obtain ⟨N, hN⟩ := exists_congruenceSubgroup_le_positiveLoopStabilizer_loopPoint.{u, v, w} l
  -- Split off the constant term `g₀` of `g`, and factor the remaining loop, which lies in `K_1`.
  let g₀ := positiveLoopEvalZero k H R g
  have hg₀ : AlgHom.mapValue ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k)
      (constPolyPoint R g₀) = constantPositiveLoop k H R g₀ :=
    WithConv.ext <| AlgHom.ext fun h ↦ by
      simp [AlgHom.mapValue_apply, constPolyPoint_apply, Polynomial.coeToPowerSeries.algHom_apply]
  have hk : (constantPositiveLoop k H R g₀)⁻¹ * g ∈
      congruenceSubgroup k H (Ideal.span {(PowerSeries.X : R⟦X⟧)}) := by
    rw [← ker_positiveLoopEvalZero, MonoidHom.mem_ker, map_mul, map_inv,
      positiveLoopEvalZero_constantPositiveLoop, inv_mul_cancel]
  obtain ⟨v, hv, z, hz, u, hu, h⟩ := exists_mul_mul_eq_of_mem_congruenceSubgroup
    l.oppositeCocharacter ((IsAdicComplete.le_jacobson _).trans_eq Ideal.jacobson_bot.symm) hk
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hv
  obtain ⟨p, -, w, hw, hpw⟩ := exists_mem_unipotent_mapValue_coeToPowerSeries_mul_eq l hv.2 N
  refine ⟨constPolyPoint R g₀ * p, w * (z * u), mul_mem (hN R hw.1)
    (parabolic_oppositeCocharacter_le_positiveLoopStabilizer_loopPoint l
      (mul_mem (levi_le_parabolic hz.2) (unipotent_le_parabolic hu.2))), ?_⟩
  rw [map_mul, hg₀, mul_assoc, ← mul_assoc _ w, hpw, ← mul_assoc v, h, mul_inv_cancel_left]

/-- The inclusion `G(R⟦t⟧) → G(R⸨t⸩)`. -/
local notation "ι⁺" => (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) :
  WithConv (H →ₐ[k] R⟦X⟧) →* WithConv (H →ₐ[k] R⸨X⸩))

/-- The inclusion `G(R[t, t⁻¹]) → G(R⸨t⸩)`. -/
local notation "ιₚ" => (AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k) :
  WithConv (H →ₐ[k] R[T;T⁻¹]) →* WithConv (H →ₐ[k] R⸨X⸩))

/-- The inclusion `G(R[t]) → G(R[t, t⁻¹])`. -/
local notation "ιₚ⁺" => (ofPolyPoint R :
  WithConv (H →ₐ[k] Polynomial R) →* WithConv (H →ₐ[k] R[T;T⁻¹]))

/-- **Polynomial representatives in the cell of `t^λ`.** Every formal loop in
`G(R⟦t⟧) t^λ G(R⟦t⟧)` is a product `p t^λ q` with `p ∈ G(R[t])` and `q ∈ G(R⟦t⟧)`. In particular it
is a polynomial loop times a positive loop. -/
theorem exists_mul_genericPoint_mul_eq_of_mem_doubleCoset [Algebra.Smooth k H]
    (l : H →ₐc[k] k[T;T⁻¹]) {x : WithConv (H →ₐ[k] R⸨X⸩)}
    (hx : x ∈ doubleCoset (loopPoint R l) (ι⁺).range (ι⁺).range) :
    ∃ (p : WithConv (H →ₐ[k] Polynomial R)) (q : WithConv (H →ₐ[k] R⟦X⟧)),
      ιₚ (ιₚ⁺ p * genericPoint R l) * ι⁺ q = x := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := mem_doubleCoset.mp hx
  obtain ⟨p, s, hs, rfl⟩ := exists_mapValue_coeToPowerSeries_mul_eq l a
  -- Move the factor `s` in the stabilizer across `t^λ`.
  obtain ⟨s', hs'⟩ := mem_positiveLoopStabilizer_iff.mp hs
  refine ⟨p, s' * b, ?_⟩
  rw [map_mul, map_mul, map_mul, hs', positiveLoopConjInv_apply, extendLoop_loopPoint,
    mapValue_toLaurentSeriesAlgHom_genericPoint, mapValue_toLaurentSeriesAlgHom_ofPolyPoint]
  group

/-- **The orbits of `t^λ` for `G(R[t])` and for `G(R⟦t⟧)` agree.** For a smooth affine group, the
two groups have the same orbit of the coset of `t^λ` in `G(R⸨t⸩) / G(R⟦t⟧)`; this is stated for the
union of the cosets in the orbit. -/
theorem doubleCoset_loopPoint_range_comp_eq [Algebra.Smooth k H] (l : H →ₐc[k] k[T;T⁻¹]) :
    doubleCoset (loopPoint R l) ((ιₚ).comp ιₚ⁺).range (ι⁺).range =
      doubleCoset (loopPoint R l) (ι⁺).range (ι⁺).range := by
  refine subset_antisymm (Set.mul_subset_mul_right (Set.mul_subset_mul_right ?_)) fun x hx ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (mapValue_toLaurentSeriesAlgHom_ofPolyPoint p).symm⟩
  · obtain ⟨p, q, rfl⟩ := exists_mul_genericPoint_mul_eq_of_mem_doubleCoset l hx
    exact mem_doubleCoset.mpr ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, by
      rw [map_mul, mapValue_toLaurentSeriesAlgHom_genericPoint, MonoidHom.comp_apply]⟩

/-- **Polynomial and formal double cosets of `t^λ` agree on polynomial loops.** For a smooth affine
group, a polynomial loop `g ∈ G(R[t, t⁻¹])` lies in `G(R⟦t⟧) t^λ G(R⟦t⟧)` exactly when it lies in
`G(R[t]) t^λ G(R[t])`. -/
theorem mapValue_toLaurentSeriesAlgHom_mem_doubleCoset_loopPoint_iff [Algebra.Smooth k H]
    (l : H →ₐc[k] k[T;T⁻¹]) {g : WithConv (H →ₐ[k] R[T;T⁻¹])} :
    ιₚ g ∈ doubleCoset (loopPoint R l) (ι⁺).range (ι⁺).range ↔
      g ∈ doubleCoset (genericPoint R l) (ιₚ⁺).range (ιₚ⁺).range := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨p, q, hpq⟩ := exists_mul_genericPoint_mul_eq_of_mem_doubleCoset l hg
    -- The remaining factor is polynomial and positive, hence positive polynomial.
    refine mem_doubleCoset.mpr ⟨_, ⟨p, rfl⟩, (ιₚ⁺ p * genericPoint R l)⁻¹ * g, ?_,
      (mul_inv_cancel_left _ _).symm⟩
    rw [← comap_range_mapValue_ofPowerSeriesAlg, SetLike.mem_coe, Subgroup.mem_comap, map_mul,
      map_inv, ← hpq, inv_mul_cancel_left]
    exact ⟨q, rfl⟩
  · rw [← mapValue_toLaurentSeriesAlgHom_genericPoint]
    have h := (comap_range_mapValue_ofPowerSeriesAlg k H R).ge
    exact map_mem_doubleCoset _ (fun _ hx ↦ h hx) (fun _ hx ↦ h hx) hg

/-- **Polynomial and formal double coset spaces agree.** Let `G` be a smooth affine group such that
the double cosets `G(R⟦t⟧) t^λ G(R⟦t⟧)` of cocharacters `λ` cover `G(R⸨t⸩)`. Then the inclusion of
polynomial loops into formal loops induces a bijection
`G(R[t]) \ G(R[t, t⁻¹]) / G(R[t]) ≃ G(R⟦t⟧) \ G(R⸨t⸩) / G(R⟦t⟧)`. -/
theorem quotientMap_toLaurentSeriesAlgHom_bijective [Algebra.Smooth k H]
    (h : ∀ x : WithConv (H →ₐ[k] R⸨X⸩), ∃ l : H →ₐc[k] k[T;T⁻¹],
      x ∈ doubleCoset (loopPoint R l) (ι⁺).range (ι⁺).range) :
    Function.Bijective (quotientMap ιₚ (comap_range_mapValue_ofPowerSeriesAlg k H R).ge
      (comap_range_mapValue_ofPowerSeriesAlg k H R).ge) := by
  refine ⟨fun q q' ↦ q.inductionOn₂ q' fun g g' hgg' ↦ ?_, fun q ↦ q.inductionOn fun x ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h (ιₚ g)
    have hl' : ιₚ g' ∈ doubleCoset (loopPoint R l) (ι⁺).range (ι⁺).range := by
      rw [← doubleCosetMk_eq_mk_iff_mem] at hl ⊢
      rw [← hl]
      exact ((quotientMap_apply_mk _ _ g).symm.trans
        (hgg'.trans (quotientMap_apply_mk _ _ g'))).symm
    rw [mapValue_toLaurentSeriesAlgHom_mem_doubleCoset_loopPoint_iff,
      ← doubleCosetMk_eq_mk_iff_mem] at hl hl'
    exact hl.trans hl'.symm
  · obtain ⟨l, hl⟩ := h x
    refine ⟨mk _ _ (genericPoint R l), ?_⟩
    rw [← doubleCosetMk_eq_mk_iff_mem] at hl
    rw [quotientMap_apply_mk, mapValue_toLaurentSeriesAlgHom_genericPoint]
    exact hl.symm

end TauCeti.Cocharacter
