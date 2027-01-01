/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.RealExtension
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import TauCeti.Geometry.Symplectic.Standard.RealExtension

/-!
# Real extensions of complex coordinates in the weight model

Let `A` be a set of indices. For a function `r : ℂ^A → ℝ^ι`, the real extension of `w ∈ ℂ^A` by `r`
is the point of `ℂ^ι` whose coordinates in `A` are those of `w` and whose coordinates outside `A`
are the real numbers `r_j(w)` (`TauCeti.realExtension`). For every differentiable `r`, it pulls the
standard symplectic form of `ℂ^ι` back to that of `ℂ^A`
(`TauCeti.stdSymplecticForm_fderiv_realExtension`). This file computes its half squared radii, and
shows that it intertwines the rotations of `ℂ^A` with those of the coordinates of `ℂ^ι` in `A`, when
`r` is invariant (`TauCeti.realExtension_weightRotation`). It also reads the weight model moment map
in the coordinates in `A`, when the weights outside `A` vanish (`TauCeti.weightMomentMap_comp_eq`).

Some maps of this form are slices for the kernel torus on the level sets of Delzant's construction.
Suppose that the normals of the facets in `A` form a basis. Then the coordinates in `A` of a point
of the level determine its moment value, and so the moduli of its coordinates outside `A`. Take for
`r` these prescribed moduli, over the open set of those `w` for which the inequalities of the facets
outside `A` are strict, so that the moduli are positive. A point of the level over this set has
nonzero coordinates outside `A`, and the kernel torus rotates them to positive real numbers, since
the angles outside `A` of an element of its Lie algebra can be prescribed.

## Main results

* `TauCeti.halfSqRadii_realExtension_of_mem`, `TauCeti.halfSqRadii_realExtension_of_notMem`: the
  half squared radii of a real extension, and `TauCeti.halfSqRadii_realExtension_sqrt_add`: real
  extensions with prescribed half squared radii.
* `TauCeti.halfSqRadii_coordRestrict`, `TauCeti.coordRestrict_weightRotation`: the half squared
  radii of the coordinates in `A`, and their rotations.
* `TauCeti.realExtension_weightRotation`: real extensions by invariant functions are equivariant,
  and `TauCeti.realExtension_zero_weightRotation`: so is the extension by zero.
* `TauCeti.weightMomentMap_comp_eq`: the weight model moment map composed with a linear map is that
  of the composed weights in `s`, read in the coordinates in `s`, when the others vanish.
* `TauCeti.range_weightMomentMap_of_forall_notMem_eq_zero`: dropping zero weights does not change
  the moment image.

## References

* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Real Set

namespace TauCeti

variable {ι : Type*} {A : Set ι}

section Restrict

/-- The half squared radii of `TauCeti.coordRestrict A x` are those of `x` indexed by `A`. -/
@[simp]
theorem halfSqRadii_coordRestrict (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : A) :
    halfSqRadii (coordRestrict A x) j = halfSqRadii x j := by
  simp

variable [Fintype ι] [Fintype A]

/-- Restricting to the coordinates in `A` intertwines the rotation of `ℂ^ι` by the angles `θ` with
the rotation of `ℂ^A` by the angles `θ_j`, `j ∈ A`. -/
theorem coordRestrict_weightRotation (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    coordRestrict A (weightRotation θ x) =
      weightRotation (fun j : A ↦ θ j) (coordRestrict A x) := by
  ext j <;> simp

end Restrict

variable (r : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
  (w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) {j : ι}

/-- The half squared radii of a real extension in `A` are those of the given point. -/
@[simp]
theorem halfSqRadii_realExtension_of_mem (hj : j ∈ A) :
    halfSqRadii (realExtension r w) j = halfSqRadii w ⟨j, hj⟩ := by
  simp [hj]

/-- Outside `A`, the half squared radius of a real extension is half the square of the prescribed
real coordinate. -/
@[simp]
theorem halfSqRadii_realExtension_of_notMem (hj : j ∉ A) :
    halfSqRadii (realExtension r w) j = r w j ^ 2 / 2 := by
  simp [hj]

variable {r w}

/-- **Real extensions with prescribed half squared radii.** Let `y` and `c` be such that
`y w j - c j` is the half squared radius of `w` for `j ∈ A`, and nonnegative for `j ∉ A`. Then the
extension of `w` by the real coordinates `√(2 (y w j - c j))` has all half squared radii
`y w j - c j`. -/
theorem halfSqRadii_realExtension_sqrt_add
    {y : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ} {c : ι → ℝ}
    (hA : ∀ j : A, y w j = halfSqRadii w j + c j) (hc : ∀ j ∉ A, c j ≤ y w j) (j : ι) :
    halfSqRadii (realExtension (fun w j ↦ √(2 * (y w j - c j))) w) j + c j = y w j := by
  by_cases hj : j ∈ A
  · rw [halfSqRadii_realExtension_of_mem _ _ hj, hA ⟨j, hj⟩]
  · rw [halfSqRadii_realExtension_of_notMem _ _ hj, Real.sq_sqrt (by linarith [hc j hj])]
    ring

/-- **Real extensions by invariant functions are equivariant**: if the real coordinates outside `A`
are the same for `w` and its rotation by the angles `θ`, then rotating `w` by `θ` rotates its real
extension by `θ` in `A`, and by `0` outside `A`. -/
theorem realExtension_weightRotation [Fintype ι] [Fintype A] {θ : A → ℝ}
    (hr : ∀ j ∉ A, r (weightRotation θ w) j = r w j) :
    realExtension r (weightRotation θ w) =
      weightRotation (Function.extend Subtype.val θ 0) (realExtension r w) := by
  ext j <;> by_cases hj : j ∈ A <;>
    simp [hj, hr, Function.extend_val_apply]

/-- **The extension by zero is equivariant**: rotating the coordinates `z_j`, `j ∈ A`, by the angles
`θ_j` and extending by zero is extending by zero and rotating by the angles `θ`. -/
theorem realExtension_zero_weightRotation [Fintype ι] [Fintype A] (θ : ι → ℝ)
    (z : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    realExtension 0 (weightRotation (fun j : A ↦ θ j) z) =
      weightRotation θ (realExtension 0 z) := by
  ext j <;> by_cases hj : j ∈ A <;> simp [hj]

/-! ### Coordinates on a set of planes -/

section Coordinates

variable [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱] (s : Set ι) [Fintype s]

/-- The weight model moment map only sees the coordinates of nonzero weight: if `r` is a continuous
linear map with `βₖ ∘ r = 0` for `k ∉ s`, then `μ_β` composed with `r` is the weight model moment
map of the weights `βₖ ∘ r`, `k ∈ s`, read in the coordinates `zₖ`, `k ∈ s`. -/
theorem weightMomentMap_comp_eq {𝔥 : Type*} [NormedAddCommGroup 𝔥] [NormedSpace ℝ 𝔥]
    {β : ι → StrongDual ℝ 𝔥} (r : 𝔱 →L[ℝ] 𝔥) (hs : ∀ k ∉ s, (β k).comp r = 0)
    (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (weightMomentMap β v).comp r =
      weightMomentMap (fun k : s ↦ (β k).comp r) (coordRestrict s v) := by
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, weightMomentMap_apply, coordRestrict_apply_fst,
    coordRestrict_apply_snd]
  have h0 (k) (hk : k ∉ s) : β k (r ξ) = 0 := congr($(hs k hk) ξ)
  rw [Fintype.sum_of_injective ((↑) : s → ι) Subtype.val_injective _
    (fun k ↦ (β k) (r ξ) * (v.1 k ^ 2 + v.2 k ^ 2)) (fun k hk ↦ ?_) fun _ ↦ rfl]
  simp [h0 k (by simpa using hk)]

/-- **Dropping the zero weights.** If `βₖ = 0` for `k ∉ s`, the weight model of the weights `βₖ`,
`k ∈ s`, has the same moment image as the weight model of all the `βₖ`. -/
theorem range_weightMomentMap_of_forall_notMem_eq_zero {β : ι → StrongDual ℝ 𝔱}
    (hs : ∀ k ∉ s, β k = 0) :
    range (weightMomentMap fun k : s ↦ β k) = range (weightMomentMap β) := by
  have h (v) : weightMomentMap β v = weightMomentMap (fun k : s ↦ β k) (coordRestrict s v) := by
    simpa using weightMomentMap_comp_eq s (ContinuousLinearMap.id ℝ 𝔱) (by simpa using hs) v
  ext ν
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨realExtension 0 z, by rw [h, coordRestrict_realExtension, hz]⟩,
    fun ⟨v, hv⟩ ↦ ⟨coordRestrict s v, by rw [← h, hv]⟩⟩

end Coordinates

end TauCeti
