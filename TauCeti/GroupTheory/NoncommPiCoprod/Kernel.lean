/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# The kernel of a product of commuting homomorphisms

Let `ϕ i : H i →* G` be a finite family of injective homomorphisms whose ranges commute pairwise,
for instance the inclusions of pairwise commuting subgroups. The product homomorphism
`MonoidHom.noncommPiCoprod ϕ : (∀ i, H i) →* G` need not be injective, but its kernel is central.
If the ranges generate `G`, the components of an element of the kernel are central in `G`, so the
kernel is finite when moreover `G` has finite centre.

## Main results

* `MonoidHom.ker_noncommPiCoprod_le_center`: the kernel is central.
* `MonoidHom.apply_mem_center_of_mem_ker_noncommPiCoprod`: if the ranges generate `G`, the
  components of an element of the kernel are central in `G`.
* `MonoidHom.finite_ker_noncommPiCoprod`: the kernel is finite if moreover `G` has finite centre.
-/

public section

namespace MonoidHom

variable {ι G : Type*} [Fintype ι] {H : ι → Type*} [∀ i, Group (H i)] [Group G]
  {ϕ : ∀ i, H i →* G} {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (ϕ i x) (ϕ j y)}

/-- The kernel of the product of a family of injective homomorphisms with pairwise commuting ranges
is central. -/
theorem ker_noncommPiCoprod_le_center (hinj : ∀ i, Function.Injective (ϕ i)) :
    (noncommPiCoprod ϕ hcomm).ker ≤ Subgroup.center (∀ i, H i) := by
  classical
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  ext i
  -- Conjugating the element `y i` of the `i`-th factor by `x` conjugates it by `x i`.
  have hconj : x * Pi.mulSingle i (y i) * x⁻¹ = Pi.mulSingle i (x i * y i * (x i)⁻¹) := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have h := congrArg (noncommPiCoprod ϕ hcomm) hconj
  rw [map_mul, map_mul, map_inv, mem_ker.mp hx, one_mul, inv_one, mul_one,
    noncommPiCoprod_mulSingle, noncommPiCoprod_mulSingle] at h
  exact eq_mul_inv_iff_mul_eq.mp (hinj i h)

/-- If the ranges of a family of injective homomorphisms commute pairwise and generate `G`, then the
components of an element of the kernel of their product are central in `G`. -/
theorem apply_mem_center_of_mem_ker_noncommPiCoprod (hinj : ∀ i, Function.Injective (ϕ i))
    (hgen : ⨆ i, (ϕ i).range = ⊤) {x : ∀ i, H i} (hx : x ∈ (noncommPiCoprod ϕ hcomm).ker) (i : ι) :
    ϕ i (x i) ∈ Subgroup.center G := by
  classical
  have hsurj : Function.Surjective (noncommPiCoprod ϕ hcomm) := by
    rw [← range_eq_top, noncommPiCoprod_range, hgen]
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨y, rfl⟩ := hsurj g
  have hxy : y * Pi.mulSingle i (x i) = Pi.mulSingle i (x i) * y := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simpa using congrFun (Subgroup.mem_center_iff.mp
        (ker_noncommPiCoprod_le_center hinj hx) y) j
    · simp [hj]
  simpa only [map_mul, noncommPiCoprod_mulSingle] using congrArg (noncommPiCoprod ϕ hcomm) hxy

/-- If the ranges of a family of injective homomorphisms commute pairwise and generate a group with
finite centre, then the kernel of their product is finite. -/
theorem finite_ker_noncommPiCoprod [Finite (Subgroup.center G)]
    (hinj : ∀ i, Function.Injective (ϕ i)) (hgen : ⨆ i, (ϕ i).range = ⊤) :
    Finite (noncommPiCoprod ϕ hcomm).ker :=
  Finite.of_injective
    (fun x i ↦ (⟨ϕ i (x.val i),
      apply_mem_center_of_mem_ker_noncommPiCoprod hinj hgen x.property i⟩ : Subgroup.center G))
    fun _ _ h ↦ Subtype.ext <| funext fun i ↦ hinj i (congrArg Subtype.val (congrFun h i))

end MonoidHom
