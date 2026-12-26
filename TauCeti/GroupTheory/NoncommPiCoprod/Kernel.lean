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

Let `ϕ i : H i →* G` be a finite family of homomorphisms whose ranges commute pairwise, for instance
the inclusions of pairwise commuting subgroups, with product homomorphism
`MonoidHom.noncommPiCoprod ϕ : (∀ i, H i) →* G`. If the ranges generate `G`, then for an element `x`
of the kernel the elements `ϕ i (x i)` are central in `G`. If every `ϕ i` is injective, the product
homomorphism need not be, but its kernel is central, and it is finite when moreover the ranges
generate `G` and `G` has finite centre.

## Main results

* `MonoidHom.ker_noncommPiCoprod_le_center`: for injective `ϕ i`, the kernel is central.
* `MonoidHom.apply_mem_center_of_mem_ker_noncommPiCoprod`: if the ranges generate `G`, then
  `ϕ i (x i)` is central in `G` for every `x` in the kernel.
* `MonoidHom.finite_ker_noncommPiCoprod`: for injective `ϕ i` whose ranges generate `G`, the kernel
  is finite if `G` has finite centre.
* `Subgroup.ker_noncommPiCoprod_le_center`, `Subgroup.coe_mem_center_of_mem_ker_noncommPiCoprod` and
  `Subgroup.finite_ker_noncommPiCoprod`: the same for the product homomorphism
  `Subgroup.noncommPiCoprod` of a family of pairwise commuting subgroups.
-/

public section

namespace MonoidHom

variable {ι G : Type*} [Fintype ι] {H : ι → Type*} [∀ i, Group (H i)] [Group G]
  {ϕ : ∀ i, H i →* G} {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (ϕ i x) (ϕ j y)}

/-- For `x` in the kernel of the product homomorphism, `ϕ i` does not change when its argument is
conjugated by `x i`. -/
private theorem apply_conj_eq_of_mem_ker_noncommPiCoprod {x : ∀ i, H i}
    (hx : x ∈ (noncommPiCoprod ϕ hcomm).ker) (i : ι) (y : H i) :
    ϕ i (x i * y * (x i)⁻¹) = ϕ i y := by
  classical
  -- Conjugating the element `y` of the `i`-th factor by `x` conjugates it by `x i`.
  have hconj : x * Pi.mulSingle i y * x⁻¹ = Pi.mulSingle i (x i * y * (x i)⁻¹) := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have h := congrArg (noncommPiCoprod ϕ hcomm) hconj
  rw [map_mul, map_mul, map_inv, mem_ker.mp hx, one_mul, inv_one, mul_one,
    noncommPiCoprod_mulSingle, noncommPiCoprod_mulSingle] at h
  exact h.symm

/-- The kernel of the product of a family of injective homomorphisms with pairwise commuting ranges
is central. -/
theorem ker_noncommPiCoprod_le_center (hinj : ∀ i, Function.Injective (ϕ i)) :
    (noncommPiCoprod ϕ hcomm).ker ≤ Subgroup.center (∀ i, H i) := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  ext i
  exact (mul_inv_eq_iff_eq_mul.mp
    (hinj i (apply_conj_eq_of_mem_ker_noncommPiCoprod hx i (y i)))).symm

/-- If the ranges of a family of homomorphisms `ϕ i` commute pairwise and generate `G`, then for
every element `x` of the kernel of their product the elements `ϕ i (x i)` are central in `G`. -/
theorem apply_mem_center_of_mem_ker_noncommPiCoprod
    (hgen : ⨆ i, (ϕ i).range = ⊤) {x : ∀ i, H i} (hx : x ∈ (noncommPiCoprod ϕ hcomm).ker) (i : ι) :
    ϕ i (x i) ∈ Subgroup.center G := by
  -- It is enough to commute with the ranges, which generate `G`.
  have hle : ⨆ j, (ϕ j).range ≤ Subgroup.centralizer {ϕ i (x i)} := by
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨y, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    rcases eq_or_ne j i with rfl | hj
    · have h := apply_conj_eq_of_mem_ker_noncommPiCoprod hx j y
      rw [map_mul, map_mul, map_inv] at h
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    · exact hcomm hj y (x i)
  rw [Subgroup.mem_center_iff]
  exact fun g ↦ Subgroup.mem_centralizer_singleton_iff.mp (hle (hgen ▸ Subgroup.mem_top g))

/-- If the ranges of a family of injective homomorphisms commute pairwise and generate a group with
finite centre, then the kernel of their product is finite. -/
theorem finite_ker_noncommPiCoprod [Finite (Subgroup.center G)]
    (hinj : ∀ i, Function.Injective (ϕ i)) (hgen : ⨆ i, (ϕ i).range = ⊤) :
    Finite (noncommPiCoprod ϕ hcomm).ker :=
  Finite.of_injective
    (fun x i ↦ (⟨ϕ i (x.val i),
      apply_mem_center_of_mem_ker_noncommPiCoprod hgen x.property i⟩ : Subgroup.center G))
    fun _ _ h ↦ Subtype.ext <| funext fun i ↦ hinj i (congrArg Subtype.val (congrFun h i))

end MonoidHom

namespace Subgroup

variable {ι G : Type*} [Fintype ι] [Group G] {H : ι → Subgroup G}
  {hcomm : Pairwise fun i j ↦ ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y}

/-- The kernel of the product homomorphism of a family of pairwise commuting subgroups is
central. -/
theorem ker_noncommPiCoprod_le_center :
    (noncommPiCoprod hcomm).ker ≤ center (∀ i, H i) :=
  MonoidHom.ker_noncommPiCoprod_le_center fun i ↦ (H i).subtype_injective

/-- If pairwise commuting subgroups generate `G`, then the components of every element of the kernel
of their product homomorphism are central in `G`. -/
theorem coe_mem_center_of_mem_ker_noncommPiCoprod (hgen : ⨆ i, H i = ⊤) {x : ∀ i, H i}
    (hx : x ∈ (noncommPiCoprod hcomm).ker) (i : ι) : (x i : G) ∈ center G :=
  MonoidHom.apply_mem_center_of_mem_ker_noncommPiCoprod (ϕ := fun i ↦ (H i).subtype)
    (by simpa only [range_subtype] using hgen) hx i

/-- If pairwise commuting subgroups generate a group with finite centre, then the kernel of their
product homomorphism is finite. -/
theorem finite_ker_noncommPiCoprod [Finite (center G)] (hgen : ⨆ i, H i = ⊤) :
    Finite (noncommPiCoprod hcomm).ker :=
  MonoidHom.finite_ker_noncommPiCoprod (fun i ↦ (H i).subtype_injective)
    (by simpa only [range_subtype] using hgen)

end Subgroup
