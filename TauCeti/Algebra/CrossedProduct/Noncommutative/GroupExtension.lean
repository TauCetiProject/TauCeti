/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection

/-!
# Crossed systems from sections of group extensions

Let `1 → M → E → G → 1` be a group extension, let `E` act on an algebra `D` by algebra
automorphisms `ψ`, and let `χ : M →* Dˣ` be equivariant for conjugation in `E`. Assume that
`ψ` restricts on `M` to conjugation by `χ`. A normalized section `s` with factor set `α` then
gives the crossed system with automorphisms `ψ (s g)` and factors `χ (α (g, h))`.

Let `E` act `ψ`-semilinearly on a left `D`-module, with `M` acting through `χ`. The operators
`s g` form a semilinear action of this crossed system, so the module is a left module over the
crossed product. Both conventions read `s g * s h = α (g, h) * s (g * h)`, so neither an inverse
factor nor the opposite algebra occurs.

## Main definitions

* `GroupExtension.Section.crossedSystem`: the crossed system of a normalized section.
* `GroupExtension.Section.semilinearAction`: the operators of the section on a module.

## References

* G. Karpilovsky, *Projective Representations of Finite Groups* (1985).
-/

public section

open TauCeti TauCeti.GroupExtension

namespace GroupExtension.Section

variable {k D M E G : Type*} [CommSemiring k] [Semiring D] [Algebra k D]
  [Group M] [Group E] [Group G] {S : GroupExtension M E G}
  (s : S.Section) (hs : s 1 = 1) (ψ : E →* (D ≃ₐ[k] D)) (χ : M →* Dˣ)
  (hconj : ∀ e m, (χ (S.conjAct e m) : D) = ψ e (χ m))
  (hinl : ∀ m d, ψ (S.inl m) d * χ m = χ m * d)

/-- The crossed system of a normalized section `s`: the automorphism at `g` is `ψ (s g)`, and the
factor at `(g, h)` is the value of `χ` on the factor set of `s`. -/
noncomputable def crossedSystem : CrossedSystem k D G where
  action g := ψ (s g)
  factor g h := χ (factorSetFun s (g, h))
  factor_one_one := by rw [s.factorSetFun_one_left hs, map_one]
  action_mul g h d := by
    rw [← AlgEquiv.mul_apply, ← map_mul, section_mul, map_mul, AlgEquiv.mul_apply, hinl]
  factor_assoc g h j := by
    rw [← hconj, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, s.factorSetFun_mul]

/-- The automorphisms are those of the values of the section. -/
@[simp]
theorem crossedSystem_action (g : G) :
    (s.crossedSystem hs ψ χ hconj hinl).action g = ψ (s g) := (rfl)

/-- The factors are the values of `χ` on the factor set of the section. -/
@[simp]
theorem crossedSystem_factor (g h : G) :
    (s.crossedSystem hs ψ χ hconj hinl).factor g h = χ (factorSetFun s (g, h)) := (rfl)

variable {V : Type*} [AddCommMonoid V] [Module k V] [Module D V] [IsScalarTower k D V]
  [DistribMulAction E V]
  (hsmul : ∀ (e : E) (d : D) (v : V), e • d • v = ψ e d • e • v)
  (hker : ∀ (m : M) (v : V), S.inl m • v = (χ m : D) • v)

/-- On a module with a `ψ`-semilinear action of the middle group and with the kernel acting
through `χ`, the values of the section are operators with the factors of `crossedSystem`. -/
noncomputable def semilinearAction :
    CrossedSystem.SemilinearAction (s.crossedSystem hs ψ χ hconj hinl) V where
  operator g :=
    { toFun := fun v ↦ s g • v
      map_add' := smul_add _
      map_smul' := fun r v ↦ by
        rw [← algebraMap_smul D r v, hsmul, AlgEquiv.commutes, algebraMap_smul, RingHom.id_apply] }
  operator_one := LinearMap.ext fun v ↦ by simp [hs]
  operator_smul g d v := hsmul (s g) d v
  operator_mul g h v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, crossedSystem_factor]
    rw [← mul_smul, section_mul, mul_smul, hker]

/-- The operator at `g` is the action of the value of the section. -/
@[simp]
theorem semilinearAction_operator_apply (g : G) (v : V) :
    (s.semilinearAction hs ψ χ hconj hinl hsmul hker).operator g v = s g • v := (rfl)

end GroupExtension.Section
