/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The norm and the torsion of the coinvariants

Let `ρ` be a representation of a finite group `G` on a `k`-module `V`, with norm
`N = ∑ g, ρ g`. The class of `N x` in the coinvariants `V_G` is `|G|` times the class of `x`, and
`N` vanishes on the coinvariant kernel. So the class of an element of norm zero is killed by
`|G|`. Conversely, if a scalar `a` acts injectively on `V` and kills the class of `x` in `V_G`,
then `N x = 0`.

So, when multiplication by `|G|` is injective on `V`, the image of the kernel of `N` in `V_G` is
the `|G|`-torsion of `V_G`, and the kernel of `N` modulo the coinvariant kernel is linearly
equivalent to this torsion. When `V` is torsion-free and `|G|` is regular in `k`, the
`|G|`-torsion of `V_G` is the whole torsion of `V_G`. In Tate cohomology, these statements
describe degree `-1`.

## Main definitions

* `Representation.Coinvariants.kerNormQuotientEquivTorsionBy`: if multiplication by `|G|` is
  injective on `V`, the kernel of the norm modulo the coinvariant kernel is linearly equivalent
  to the `|G|`-torsion of the coinvariants.

## Main results

* `Representation.Coinvariants.norm_eq_zero_of_smul_mk_eq_zero`: if `a` acts injectively on `V`
  and `a` kills the class of `x` in the coinvariants, the norm of `x` is zero.
* `Representation.Coinvariants.mk_mem_torsionBy_iff`: if multiplication by `|G|` is injective on
  `V`, the class of `x` in the coinvariants is killed by `|G|` exactly when the norm of `x` is zero.
* `Representation.Coinvariants.map_mk_ker_norm_eq_torsionBy`: if multiplication by `|G|` is
  injective on `V`, the image of the kernel of the norm in the coinvariants is their
  `|G|`-torsion.
* `Representation.Coinvariants.torsion_eq_torsionBy`: for a torsion-free `V` and `|G|` regular in
  `k`, the torsion of the coinvariants is their `|G|`-torsion.
-/

public section

namespace Representation

namespace Coinvariants

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The class of the norm of `x` in the coinvariants is `|G|` times the class of `x`. -/
@[simp]
theorem mk_norm_apply (x : V) : mk ρ (ρ.norm x) = Nat.card G • mk ρ x := by
  simp [norm, Nat.card_eq_fintype_card]

/-- The norm vanishes on the coinvariant kernel. -/
theorem ker_le_ker_norm : ker ρ ≤ LinearMap.ker ρ.norm := fun x hx ↦ by
  rw [LinearMap.mem_ker, ← lift_mk ρ ρ.norm ρ.norm_comp_self, (mk_eq_zero ρ).2 hx, map_zero]

/-- The class of an element of norm zero is killed by `|G|`. -/
theorem mk_mem_torsionBy_of_norm_eq_zero {x : V} (hx : ρ.norm x = 0) :
    mk ρ x ∈ Submodule.torsionBy k ρ.Coinvariants (Nat.card G) := by
  rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, ← mk_norm_apply, hx, map_zero]

/-- If `a` acts injectively on `V` and `a` kills the class of `x` in the coinvariants, the norm
of `x` is zero. -/
theorem norm_eq_zero_of_smul_mk_eq_zero {a : k} (ha : IsSMulRegular V a) {x : V}
    (hx : a • mk ρ x = 0) : ρ.norm x = 0 := by
  refine ha (?_ : a • ρ.norm x = a • 0)
  rw [← map_smul, mk_eq_zero] at hx
  rw [smul_zero, ← map_smul]
  exact ker_le_ker_norm ρ hx

/-- If multiplication by `|G|` is injective on `V`, the class of `x` in the coinvariants is
killed by `|G|` exactly when the norm of `x` is zero. -/
theorem mk_mem_torsionBy_iff (hρ : IsSMulRegular V (Nat.card G : k)) (x : V) :
    mk ρ x ∈ Submodule.torsionBy k ρ.Coinvariants (Nat.card G) ↔ ρ.norm x = 0 :=
  ⟨fun h ↦ norm_eq_zero_of_smul_mk_eq_zero ρ hρ ((Submodule.mem_torsionBy_iff _ _).1 h),
    mk_mem_torsionBy_of_norm_eq_zero ρ⟩

/-- If multiplication by `|G|` is injective on `V`, the image of the kernel of the norm in the
coinvariants is their `|G|`-torsion. -/
theorem map_mk_ker_norm_eq_torsionBy (hρ : IsSMulRegular V (Nat.card G : k)) :
    (LinearMap.ker ρ.norm).map (mk ρ) = Submodule.torsionBy k ρ.Coinvariants (Nat.card G) := by
  rw [← Submodule.map_comap_eq_of_surjective (mk_surjective ρ)
    (Submodule.torsionBy k ρ.Coinvariants (Nat.card G))]
  congr 1
  ext x
  rw [Submodule.mem_comap, mk_mem_torsionBy_iff ρ hρ, LinearMap.mem_ker]

/-- If multiplication by `|G|` is injective on `V`, the kernel of the norm modulo the coinvariant
kernel is linearly equivalent to the `|G|`-torsion of the coinvariants. -/
noncomputable def kerNormQuotientEquivTorsionBy (hρ : IsSMulRegular V (Nat.card G : k)) :
    (LinearMap.ker ρ.norm ⧸ (ker ρ).submoduleOf (LinearMap.ker ρ.norm)) ≃ₗ[k]
      Submodule.torsionBy k ρ.Coinvariants (Nat.card G) :=
  Submodule.quotEquivOfEq _ (LinearMap.ker (mk ρ ∘ₗ (LinearMap.ker ρ.norm).subtype))
      (by ext x; simp [Submodule.submoduleOf, mk_eq_zero]) ≪≫ₗ
    (mk ρ ∘ₗ (LinearMap.ker ρ.norm).subtype).quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_comp, Submodule.range_subtype, map_mk_ker_norm_eq_torsionBy ρ hρ])

/-- `kerNormQuotientEquivTorsionBy` sends the class of a norm-zero element `x` to the class of
`x` in the coinvariants. -/
@[simp]
theorem coe_kerNormQuotientEquivTorsionBy_mk (hρ : IsSMulRegular V (Nat.card G : k))
    (x : LinearMap.ker ρ.norm) :
    (kerNormQuotientEquivTorsionBy ρ hρ (Submodule.Quotient.mk x) : ρ.Coinvariants) =
      mk ρ x := by
  simp [kerNormQuotientEquivTorsionBy]

omit [Fintype G] in
/-- If `V` is torsion-free and `|G|` is regular in `k`, the torsion of the coinvariants is
their `|G|`-torsion. -/
theorem torsion_eq_torsionBy [Finite G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) :
    Submodule.torsion k ρ.Coinvariants = Submodule.torsionBy k ρ.Coinvariants (Nat.card G) := by
  cases nonempty_fintype G
  refine le_antisymm (fun y hy ↦ ?_) (fun y hy ↦ ⟨⟨_, isRegular_iff_mem_nonZeroDivisors.1 hG⟩, hy⟩)
  induction y using induction_on with
  | h x =>
  have hx := (lift ρ ρ.norm ρ.norm_comp_self).torsion_le_ker hy
  rw [LinearMap.mem_ker, lift_mk] at hx
  exact mk_mem_torsionBy_of_norm_eq_zero ρ hx

end Coinvariants

end Representation
