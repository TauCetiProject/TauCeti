/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.IntersectionForm
public import TauCeti.LowDimTopology.DehnSurgery.Slope

/-!
# The distance of slopes on a torus

The *distance* of two slopes `s`, `s'` on a torus `T` is `Δ(s, s') = |a · b|`, the absolute value
of the intersection number of primitive classes `a`, `b ∈ H₁(T; ℤ)` representing them
(`TauCeti.Slope.distance`). Geometrically it is the minimal number of intersection points of
simple closed curves of slopes `s` and `s'`; it governs Dehn filling, and for instance the
slopes at distance one from the fibre slope `h` of a Seifert fibred piece are its *boundary
sections*, the slopes of curves meeting a fibre once. The intersection number depends on an
orientation of `T`, but its absolute value does not, so `Δ` is defined on `Slope M` for any
`ℤ`-module `M` free of rank two, with no orientation and no framing.

Fix an orientation and a primitive class `h`. A class `s` with `s · h = 1` is a *section class*
of `h`; the section classes are the classes `s + n h`, `n ∈ ℤ`
(`Orientation.eq_add_smul_of_intersectionForm_eq_one`), and every slope at distance one from `h`
is represented by exactly one of them (`Orientation.sectionSlopeEquiv`). So the slopes at distance
one from `h` form a torsor under `ℤ`, acting by `s ↦ s + n h`.

## Main definitions

* `TauCeti.Slope.distance`: the distance `Δ(s, s')` of two slopes, a natural number.
* `Orientation.sectionSlopeEquiv`: for `s · h = 1`, the bijection `n ↦ [s + n h]` from `ℤ` onto
  the slopes at distance one from the slope of `h`; its inverse sends the slope of a section class
  `v` to `s · v` (`Orientation.sectionSlopeEquiv_symm_apply`).

## Main results

* `Orientation.slope_distance_mk_mk`: `Δ([a], [b]) = |a · b|` for the intersection form of any
  orientation.
* `TauCeti.Slope.distance_of_isEmpty`: `Δ` is `0` on a module with no basis indexed by `Fin 2`.
* `TauCeti.Slope.distance_comm`, `TauCeti.Slope.distance_self`: `Δ` is symmetric and
  `Δ(s, s) = 0`.
* `TauCeti.Slope.distance_eq_zero_iff`: on a free module of rank two, `Δ(s, s') = 0` exactly when
  `s = s'`.
* `LinearEquiv.slope_distance_congr`: `Δ` is invariant under linear equivalences, in particular
  under the maps induced on `H₁` by homeomorphisms of tori.
* `TauCeti.FramedBoundaryTorus.distance_meridian_longitude`: the meridian and longitude of a
  framing are at distance one.

## References

* D. Rolfsen, *Knots and Links*, Chapter 9.
* C. McA. Gordon, *Dehn filling: a survey*, Banach Center Publ. 42 (1998), for the distance of
  slopes.
-/

public section

open Module

namespace TauCeti

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]

namespace Slope

open Classical in
/-- The **distance** `Δ(s, s')` of two slopes: the absolute value `|a · b|` of the intersection
number of primitive representatives `a` of `s` and `b` of `s'`, for the orientation of any basis
of `M` indexed by `Fin 2` (`Orientation.slope_distance_mk_mk` shows that every orientation gives the
same value). It is `0` when `M` has no such basis. -/
noncomputable def distance (s s' : Slope M) : ℕ :=
  if h : Nonempty (Basis (Fin 2) ℤ M) then
    lift (fun a _ ↦ lift (fun b _ ↦ (h.some.orientation.intersectionForm a b).natAbs)
        fun b _ ↦ by simp)
      (fun a _ ↦ by
        funext t
        induction t using induction_on
        simp)
      s s'
  else 0

/-- The distance vanishes on a module with no basis indexed by `Fin 2`. -/
theorem distance_of_isEmpty [IsEmpty (Basis (Fin 2) ℤ M)] (s s' : Slope M) :
    distance s s' = 0 := by
  simp [distance]

end Slope

end TauCeti

namespace Orientation

open TauCeti

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- **The distance of slopes is the absolute intersection number** of primitive representatives,
for any orientation `o`: `Δ([a], [b]) = |a · b|`. -/
theorem slope_distance_mk_mk (o : Orientation ℤ M (Fin 2)) {a b : M} (ha : IsPrimitive a)
    (hb : IsPrimitive b) :
    (Slope.mk a ha).distance (Slope.mk b hb) = (o.intersectionForm a b).natAbs := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · simp [Slope.distance_of_isEmpty, o.intersectionForm_of_isEmpty h]
  · simp only [Slope.distance, h, dite_true, Slope.lift_mk]
    rcases h.some.orientation_eq_or_eq_neg o with ho | ho
    · rw [ho]
    · rw [ho, Orientation.intersectionForm_neg_orientation, LinearMap.neg_apply,
        LinearMap.neg_apply, Int.natAbs_neg]

end Orientation

namespace TauCeti

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]

namespace Slope

/-- The distance of slopes is symmetric. -/
theorem distance_comm (s s' : Slope M) : distance s s' = distance s' s := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · simp [distance_of_isEmpty]
  induction s using induction_on with | h a ha =>
  induction s' using induction_on with | h b hb =>
  rw [h.some.orientation.slope_distance_mk_mk, h.some.orientation.slope_distance_mk_mk,
    Orientation.intersectionForm_swap, Int.natAbs_neg]

/-- A slope is at distance zero from itself. -/
@[simp]
theorem distance_self (s : Slope M) : distance s s = 0 := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · simp [distance_of_isEmpty]
  induction s using induction_on with | h a ha =>
  simp [h.some.orientation.slope_distance_mk_mk]

/-- **Distance zero.** On a free `ℤ`-module of rank two, two slopes are at distance zero exactly
when they are equal. -/
theorem distance_eq_zero_iff [Module.Free ℤ M] (hM : finrank ℤ M = 2) {s s' : Slope M} :
    distance s s' = 0 ↔ s = s' := by
  refine ⟨fun hss' ↦ ?_, fun h ↦ h ▸ distance_self s⟩
  have : Module.Finite ℤ M := Module.finite_of_finrank_eq_succ hM
  -- Work with the canonical `ℤ`-module structure, through which primitivity is defined.
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  set o := (Module.finBasisOfFinrankEq ℤ M hM).orientation
  induction s using induction_on with | h a ha =>
  induction s' using induction_on with | h b hb =>
  rw [o.slope_distance_mk_mk, Int.natAbs_eq_zero] at hss'
  -- The primitive class `a` has a section class `c`, with `c · a = 1`.
  obtain ⟨c, hca⟩ := o.exists_intersectionForm_eq_one hM ha
  -- By the Cramer identity, `b = k a` with `k = c · b`.
  have hba : b = o.intersectionForm c b • a := by
    have := o.intersectionForm_smul_eq_sub c a b
    simpa [hca, o.intersectionForm_swap a b, hss', o.intersectionForm_swap c b] using this
  -- Since `b` is primitive, `k = ±1`.
  obtain ⟨g, hg⟩ := isPrimitive_def.1 hb
  have hk : o.intersectionForm c b * g a = 1 := by
    rw [← hg]
    conv_rhs => rw [hba]
    simp
  refine mk_eq_mk _ _ ?_
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with h1 | h1 <;> rw [h1] at hba <;> simp [hba]

end Slope

/-- **The intersection form in framing coordinates.** For the orientation of its framing basis, in
which `μ · λ = 1`, the intersection number of two classes on a framed boundary torus is
`a · b = a₁ b₂ - a₂ b₁` in `(μ, λ)`-coordinates. -/
theorem FramedBoundaryTorus.intersectionForm_eq_coord (T : FramedBoundaryTorus) (a b : T.H) :
    T.basis.orientation.intersectionForm a b =
      (T.coord a).1 * (T.coord b).2 - (T.coord a).2 * (T.coord b).1 := by
  rw [T.basis.orientation.intersectionForm_apply_of_orientation_eq rfl, T.coord_apply,
    T.coord_apply]

/-- The meridian and the longitude of a framed boundary torus are at distance one. -/
@[simp]
theorem FramedBoundaryTorus.distance_meridian_longitude (T : FramedBoundaryTorus) :
    T.meridian.distance T.longitude = 1 := by
  rw [FramedBoundaryTorus.meridian_def, FramedBoundaryTorus.longitude_def,
    T.basis.orientation.slope_distance_mk_mk, T.basis.orientation.intersectionForm_basis rfl]
  rfl

end TauCeti

namespace LinearEquiv

open TauCeti

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]

/-- **Invariance of the distance.** Transporting slopes along a linear equivalence `φ : M ≃ N`,
for instance the map induced on first homology by a homeomorphism of tori, preserves their
distance. -/
@[simp]
theorem slope_distance_congr (φ : M ≃ₗ[ℤ] N) (s s' : Slope M) :
    (Slope.congr φ s).distance (Slope.congr φ s') = s.distance s' := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · have hN : IsEmpty (Basis (Fin 2) ℤ N) := ⟨fun e ↦ h.false (e.map φ.symm)⟩
    simp [Slope.distance_of_isEmpty]
  set o := h.some.orientation
  induction s using Slope.induction_on with | h a ha =>
  induction s' using Slope.induction_on with | h b hb =>
  rw [Slope.congr_mk, Slope.congr_mk, (o.map (Fin 2) φ).slope_distance_mk_mk,
    o.slope_distance_mk_mk, Orientation.intersectionForm_map]

end LinearEquiv

namespace Orientation

open TauCeti

variable {M : Type*} [AddCommGroup M] [Module ℤ M] (o : Orientation ℤ M (Fin 2)) {s h : M}

/-- **Boundary sections form a torsor under `ℤ`.** If `s · h = 1`, then `n ↦ [s + n h]` is a
bijection from `ℤ` onto the slopes at distance one from the slope of `h`: every such slope has a
unique representative `s + n h` with `(s + n h) · h = 1`. -/
noncomputable def sectionSlopeEquiv (hsh : o.intersectionForm s h = 1) :
    ℤ ≃ {σ : Slope M // σ.distance
      (Slope.mk h (o.isPrimitive_of_intersectionForm_eq_one_right hsh)) = 1} :=
  Equiv.ofBijective
    (fun n ↦ ⟨Slope.mk (s + n • h) (o.isPrimitive_of_intersectionForm_eq_one_left (h := h)
      (by simpa using hsh)), by rw [o.slope_distance_mk_mk]; simp [hsh]⟩) <| by
    refine ⟨fun n m hnm ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
    · rcases (Slope.mk_eq_mk_iff _ _).1 (congrArg Subtype.val hnm) with h' | h'
      · simpa [hsh] using congrArg (o.intersectionForm s) h'
      · have := congrArg (o.intersectionForm.flip h) h'
        simp [hsh] at this
    induction σ using Slope.induction_on with | h v hv =>
    rw [o.slope_distance_mk_mk, Int.natAbs_eq_iff] at hσ
    rcases hσ with hσ | hσ
    · refine ⟨o.intersectionForm s v, Subtype.ext ((Slope.mk_eq_mk_iff _ _).2 (Or.inl ?_))⟩
      exact (o.eq_add_smul_of_intersectionForm_eq_one hsh hσ).symm
    · refine ⟨o.intersectionForm s (-v), Subtype.ext ((Slope.mk_eq_mk_iff _ _).2 (Or.inr ?_))⟩
      exact (o.eq_add_smul_of_intersectionForm_eq_one hsh (by simp [hσ])).symm

/-- The slope at distance one from `h` attached to `n` is that of the section class `s + n h`. -/
@[simp]
theorem coe_sectionSlopeEquiv_apply (hsh : o.intersectionForm s h = 1) (n : ℤ) :
    (o.sectionSlopeEquiv hsh n : Slope M) = Slope.mk (s + n • h)
      (o.isPrimitive_of_intersectionForm_eq_one_left (h := h) (by simpa using hsh)) :=
  (rfl)

/-- The inverse of `Orientation.sectionSlopeEquiv` sends the slope of a section class `v`, with
`v · h = 1`, to the integer `n = s · v`, for which `v = s + n h`. -/
theorem sectionSlopeEquiv_symm_apply (hsh : o.intersectionForm s h = 1) {v : M}
    (hvh : o.intersectionForm v h = 1) :
    (o.sectionSlopeEquiv hsh).symm
        ⟨Slope.mk v (o.isPrimitive_of_intersectionForm_eq_one_left hvh),
          by rw [o.slope_distance_mk_mk, hvh]; rfl⟩ =
      o.intersectionForm s v := by
  rw [Equiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [coe_sectionSlopeEquiv_apply]
  exact Slope.mk_eq_mk _ _ (Or.inl (o.eq_add_smul_of_intersectionForm_eq_one hsh hvh))

end Orientation
