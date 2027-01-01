/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Modules over a group algebra on which the kernel of a homomorphism acts trivially

Let `f : G →* H` be a group homomorphism and `M` a module over `k[G]` on which the kernel of `f`
acts trivially. Then the action of an element of `k[G]` on `M` depends only on its image in `k[H]`.
The coefficients `k` form an arbitrary semiring, and `f` need not be surjective.

## Main results

* `TauCeti.MonoidAlgebra.smul_eq_smul_of_mapDomainRingHom_eq`: two elements of `k[G]` with the same
  image in `k[H]` act in the same way on every module on which the kernel of `G →* H` acts
  trivially. In particular (`TauCeti.MonoidAlgebra.smul_eq_zero_of_mapDomainRingHom_eq_zero`) an
  element with zero image acts by zero on such a module.
-/

public section

namespace TauCeti.MonoidAlgebra

variable {k G H : Type*} [Group G] [Group H]

/-- **The action of `k[G]` factors through `k[H]` on modules fixed by the kernel.** Let
`f : G →* H` be a group homomorphism and `M` a `k[G]`-module on which every element of the kernel
of `f` acts trivially. Then two elements of `k[G]` with the same image in `k[H]` act in the same way
on `M`. -/
theorem smul_eq_smul_of_mapDomainRingHom_eq [Semiring k] (f : G →* H) {M : Type*}
    [AddCommMonoid M] [Module (MonoidAlgebra k G) M]
    (hM : ∀ n ∈ f.ker, ∀ m : M, MonoidAlgebra.of k G n • m = m) {x y : MonoidAlgebra k G}
    (hxy : MonoidAlgebra.mapDomainRingHom k f x = MonoidAlgebra.mapDomainRingHom k f y) (m : M) :
    x • m = y • m := by
  have : Nonempty G := ⟨1⟩
  -- Each group element acts on `M` as the chosen preimage `s (f g)` of its image.
  let s : H → G := Function.invFun f
  have key (y : MonoidAlgebra k G) :
      y • m = MonoidAlgebra.mapDomain s (MonoidAlgebra.mapDomain f y) • m := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [add_smul, hy, hz, MonoidAlgebra.mapDomain_add,
        MonoidAlgebra.mapDomain_add, add_smul]
    | single g r =>
      have hn : (s (f g))⁻¹ * g ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, Function.invFun_eq (f := ⇑f) ⟨g, rfl⟩,
          inv_mul_cancel]
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
      calc MonoidAlgebra.single g r • m
          = (MonoidAlgebra.single (s (f g)) r * MonoidAlgebra.of k G ((s (f g))⁻¹ * g)) • m := by
            rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel_left,
              mul_one]
        _ = MonoidAlgebra.single (s (f g)) r • m := by rw [mul_smul, hM _ hn]
  rw [key x, key y, ← MonoidAlgebra.mapDomainRingHom_apply, hxy,
    MonoidAlgebra.mapDomainRingHom_apply]

/-- Let `f : G →* H` be a group homomorphism and `M` a `k[G]`-module on which every element of the
kernel of `f` acts trivially. Then an element of `k[G]` whose image in `k[H]` vanishes acts by zero
on `M`. -/
theorem smul_eq_zero_of_mapDomainRingHom_eq_zero [Semiring k] (f : G →* H) {M : Type*}
    [AddCommMonoid M] [Module (MonoidAlgebra k G) M]
    (hM : ∀ n ∈ f.ker, ∀ m : M, MonoidAlgebra.of k G n • m = m) {x : MonoidAlgebra k G}
    (hx : MonoidAlgebra.mapDomainRingHom k f x = 0) (m : M) : x • m = 0 := by
  rw [smul_eq_smul_of_mapDomainRingHom_eq f hM (hx.trans (map_zero _).symm), zero_smul]

end TauCeti.MonoidAlgebra
