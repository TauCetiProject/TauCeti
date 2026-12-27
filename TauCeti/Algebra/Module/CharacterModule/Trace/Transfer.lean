/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Trace.Dual
public import TauCeti.LinearAlgebra.Dual.Transfer
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Algebra.Module.CharacterModule.MulOpposite

/-!
# Transfer of Matlis generators

Given a Matlis generator on a commutative ring `R`, composing it with a trace
`t : A →ₗ[R] R` on a commutative algebra gives a Matlis generator on `A` precisely
when the multiplication pairing of `t` is injective. For finite `A` this is equivalent
to perfectness. When both rings are finite, the induced comparison of linear duals with
additive characters agrees with transfer along `t` followed by the comparison over `R`.

In particular, for a Gorenstein order with a chosen perfect trace, apply this to the
reduced trace `Ideal.quotientTrace` and an additive generator of the base quotient
to obtain the additive duality on the quotient order.

## References

* D. Burns, R. Sakamoto and T. Sano, *On the theory of higher rank Euler, Kolyvagin
  and Stark systems, II*, §§3.1.1 and 4.3, for the finite duals and Gorenstein orders.
-/

public section

open LinearMap

namespace CharacterModule.IsMatlisGenerator

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {χ : CharacterModule R} (hχ : χ.IsMatlisGenerator) (t : A →ₗ[R] R)

include hχ in
/-- Composing a Matlis generator with a trace detects all nonzero ideals exactly when
the multiplication pairing has zero radical. -/
theorem dual_iff_injective :
    (dual t χ).IsMatlisGenerator ↔ Function.Injective ((mul R A).compr₂ t) := by
  rw [isMatlisGenerator_iff_injective, injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    apply h x
    ext a
    have he := DFunLike.congr_fun hx a
    simp only [compr₂_apply, mul_apply_apply, LinearMap.zero_apply] at he
    rw [toSpanSingleton_apply, CharacterModule.smul_apply, smul_eq_mul,
      coe_dual_eq_opDual, opDual_apply, zero_apply]
    exact (congrArg χ he).trans (map_zero χ)
  · intro h x hx
    apply h x
    ext a
    have hz : ∀ b ∈ (⊤ : Submodule R A), χ (((mul R A).compr₂ t) x b) = 0 := by
      intro b _
      have hb := DFunLike.congr_fun hx b
      rw [toSpanSingleton_apply, CharacterModule.smul_apply, smul_eq_mul,
        coe_dual_eq_opDual, opDual_apply, zero_apply] at hb
      rw [compr₂_apply, mul_apply_apply]
      exact hb
    exact (hχ.forall_apply_eq_zero_iff ⊤ _).mp hz a Submodule.mem_top

include hχ in
/-- Transfer a Matlis generator along a perfect trace. -/
theorem dual_of_isPerfPair [((mul R A).compr₂ t).IsPerfPair] :
    (dual t χ).IsMatlisGenerator :=
  (hχ.dual_iff_injective t).mpr (IsPerfPair.bijective_left _).injective

include hχ in
/-- For finite `A`, the additive generator criterion is equivalent to perfectness
of the relative trace. -/
theorem dual_iff_isPerfPair [Finite A] :
    (dual t χ).IsMatlisGenerator ↔ ((mul R A).compr₂ t).IsPerfPair := by
  refine ⟨fun h ↦ ?_, fun _ ↦ hχ.dual_of_isPerfPair t⟩
  have hbij : Function.Bijective ((mul R A).compr₂ t) := by
    refine ⟨(hχ.dual_iff_injective t).mp h, fun f ↦ ?_⟩
    obtain ⟨x, hx⟩ := h.linearEquiv.surjective (dual f χ)
    refine ⟨x, sub_eq_zero.mp ?_⟩
    have hz : ∀ a ∈ (⊤ : Submodule R A), χ ((((mul R A).compr₂ t) x - f) a) = 0 := by
      intro a _
      rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
      simpa only [linearEquiv_apply, CharacterModule.smul_apply, smul_eq_mul,
        coe_dual_eq_opDual, opDual_apply, compr₂_apply, mul_apply_apply] using
        DFunLike.congr_fun hx a
    exact LinearMap.ext fun a ↦ (hχ.forall_apply_eq_zero_iff ⊤ _).mp hz a Submodule.mem_top
  have hs : ((mul R A).compr₂ t).flip = (mul R A).compr₂ t := by ext; simp [mul_comm]
  exact ⟨hbij, by rw [hs]; exact hbij⟩

variable [Finite R] [Finite A]

/-- The additive dual comparison for the transferred generator factors through
the base-ring dual comparison, including on modules with torsion. -/
theorem dualEquiv_dual_of_isPerfPair [((mul R A).compr₂ t).IsPerfPair]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (f : Module.Dual A M) :
    (hχ.dual_of_isPerfPair t).dualEquiv M f = hχ.dualEquiv M (t.dualTransferEquiv f) := by
  ext m
  rw [dualEquiv_apply, dualEquiv_apply, dualTransferEquiv_apply,
    coe_dual_eq_opDual, opDual_apply]

end CharacterModule.IsMatlisGenerator
