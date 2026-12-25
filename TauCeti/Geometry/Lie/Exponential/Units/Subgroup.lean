/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# The exponentials of a commuting subspace of a Banach algebra

Let `𝔱` be a real linear subspace of a Banach algebra `R` whose elements commute pairwise. The
exponentials of the elements of `𝔱` form a subgroup `exp 𝔱` of the group of units of `R`
(`Submodule.expSubgroup`), since `exp (x + y) = exp x * exp y` for `x, y ∈ 𝔱`. For a commuting
subspace of symmetric operators on a finite-dimensional real inner product space this is a split
torus: its elements are simultaneously diagonalizable with positive eigenvalues.

## Main definitions

* `Submodule.expSubgroup`: the subgroup `exp 𝔱` of the units of `R`.

## Main results

* `Submodule.coe_expSubgroup`: the underlying set of `exp 𝔱` is the image of `𝔱` under the
  units-valued exponential.
* `Submodule.mem_expSubgroup`: the elements of `exp 𝔱` are the exponentials of the elements of `𝔱`.
* `Submodule.expUnit_mem_expSubgroup`: the exponential of an element of `𝔱` lies in `exp 𝔱`.
* `Submodule.orbit_expSubgroup`: for a commuting subspace `𝔱` of operators on a Banach space `V`,
  the orbit of `v ∈ V` under `exp 𝔱` consists of the vectors `exp A v`, `A ∈ 𝔱`.
-/

public section

open NormedSpace

namespace Submodule

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {𝔱 : Submodule ℝ R}

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The subgroup `exp 𝔱` of the units of a Banach algebra formed by the exponentials of the
elements of a linear subspace `𝔱` whose elements commute pairwise. -/
noncomputable def expSubgroup (𝔱 : Submodule ℝ R) (h𝔱 : (𝔱 : Set R).Pairwise Commute) :
    Subgroup Rˣ where
  carrier := TauCeti.expUnit '' 𝔱
  one_mem' := ⟨0, 𝔱.zero_mem, TauCeti.expUnit_zero⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, 𝔱.add_mem hx hy,
      TauCeti.expUnit_add_of_commute (h𝔱.forall₂ hx hy)⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, 𝔱.neg_mem hx, TauCeti.expUnit_neg x⟩

variable {h𝔱 : (𝔱 : Set R).Pairwise Commute}

/-- The underlying set of `exp 𝔱` is the image of `𝔱` under the units-valued exponential. -/
@[simp]
theorem coe_expSubgroup : (𝔱.expSubgroup h𝔱 : Set Rˣ) = TauCeti.expUnit '' 𝔱 := by
  rfl

/-- A unit lies in `exp 𝔱` exactly when it is the exponential of an element of `𝔱`. -/
@[simp]
theorem mem_expSubgroup {g : Rˣ} : g ∈ 𝔱.expSubgroup h𝔱 ↔ ∃ x ∈ 𝔱, exp x = (g : R) := by
  rw [← SetLike.mem_coe, coe_expSubgroup, Set.mem_image]
  simp only [SetLike.mem_coe, ← TauCeti.expUnit_coe, Units.val_inj]

/-- The exponential of an element of `𝔱` lies in `exp 𝔱`. -/
theorem expUnit_mem_expSubgroup {x : R} (hx : x ∈ 𝔱) : TauCeti.expUnit x ∈ 𝔱.expSubgroup h𝔱 :=
  mem_expSubgroup.2 ⟨x, hx, (TauCeti.expUnit_coe x).symm⟩

/-- The elements of `𝔱` belong to the Lie algebra of `exp 𝔱`. -/
theorem subset_linearLieAlgebra_expSubgroup :
    (𝔱 : Set R) ⊆ (𝔱.expSubgroup h𝔱).linearLieAlgebra := fun _ hx ↦
  Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦ expUnit_mem_expSubgroup (𝔱.smul_mem t hx)

section Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {𝔱 : Submodule ℝ (V →L[ℝ] V)} {h𝔱 : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute}

/-- The orbit of `v` under `exp 𝔱` consists of the vectors `exp A v`, `A ∈ 𝔱`. -/
theorem orbit_expSubgroup (v : V) :
    MulAction.orbit (𝔱.expSubgroup h𝔱) v = (fun A : V →L[ℝ] V ↦ exp A v) '' 𝔱 := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨A, hA, hg⟩ := mem_expSubgroup.1 g.property
    exact ⟨A, hA, congr($hg v)⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨TauCeti.expUnit A, expUnit_mem_expSubgroup hA⟩, congr($(TauCeti.expUnit_coe A) v)⟩

end Orbit

end Submodule
