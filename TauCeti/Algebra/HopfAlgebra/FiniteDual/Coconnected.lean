/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Coconnected
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Separation
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
import TauCeti.RingTheory.Artinian.Socle

/-!
# Coconnected finite bialgebras and their duals

A finite-dimensional bialgebra `H` over a field is coconnected exactly when the augmentation ideal
of its convolution dual is nilpotent. The augmentation ideal of the dual is the two-sided ideal of
the functionals vanishing at `1`.

For the coordinate algebra of a finite group scheme `G` over a field, coconnectedness is
unipotence. So `G` is unipotent exactly when the augmentation ideal of the convolution dual of its
coordinate algebra, the algebra of all linear functionals, is nilpotent. For commutative `G` this
dual is the coordinate ring of the Cartier dual, and the condition says that the Cartier dual is
infinitesimal.

## Main declarations

* `TauCeti.Bialgebra.isCoconnected_iff_isNilpotent_ker_counit_convolutionDual`: the equivalence.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 14.5 and Section 11.c.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §8.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.Bialgebra

open Comodule

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H] [Module.Finite k H]

/-- Functionals in the `(n + 1)`-st power of the augmentation ideal of the dual vanish on the
`n`-th step of a filtration witnessing coconnectedness. -/
private theorem ofConv_eq_zero_of_mem_pow_of_mem {F : ℕ → Submodule k H} (h0 : F 0 = 1)
    (hmono : Monotone F)
    (hΔ : ∀ n, (F n).map (Coalgebra.comul (R := k) (A := H)) ≤ tensorFiltration F F n) (n : ℕ)
    {φ : ConvolutionDual k H}
    (hφ : φ ∈ RingHom.ker (Bialgebra.counitAlgHom k (ConvolutionDual k H) :
      ConvolutionDual k H →+* k) ^ (n + 1)) {x : H} (hx : x ∈ F n) : φ.ofConv x = 0 := by
  have hone {ψ : ConvolutionDual k H} (hψ : ψ ∈ RingHom.ker
      (Bialgebra.counitAlgHom k (ConvolutionDual k H) : ConvolutionDual k H →+* k))
      {y : H} (hy : y ∈ F 0) : ψ.ofConv y = 0 := by
    rw [h0, Submodule.mem_one] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [RingHom.mem_ker, RingHom.coe_coe, Bialgebra.counitAlgHom_apply,
      ConvolutionDual.counit_apply] at hψ
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ, smul_zero]
  induction n generalizing φ x with
  | zero => exact hone (by rwa [zero_add, Submodule.pow_one] at hφ) hx
  | succ n ih =>
    rw [Submodule.pow_succ] at hφ
    induction hφ using Submodule.mul_induction_on' with
    | mem_mul_mem φ hφ ψ hψ =>
      have hle : tensorFiltration F F (n + 1) ≤
          LinearMap.ker (LinearMap.mul' k k ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv) := by
        refine tensorFiltration_le_iff.mpr fun i j hij a ha b hb ↦ ?_
        rw [LinearMap.mem_ker, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
        rcases Nat.lt_or_ge n i with h | h
        · rw [hone hψ (hmono (by omega : j ≤ 0) hb), mul_zero]
        · rw [ih hφ (hmono h ha), zero_mul]
      rw [LinearMap.convMul_apply]
      exact hle (hΔ _ (Submodule.mem_map_of_mem hx))
    | add φ _ ψ _ h₁ h₂ => rw [WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂, add_zero]

attribute [local instance] convolutionModule

/-- **Coconnected finite bialgebras.** A finite-dimensional bialgebra over a field is coconnected
exactly when the augmentation ideal of its convolution dual is nilpotent. -/
theorem isCoconnected_iff_isNilpotent_ker_counit_convolutionDual :
    IsCoconnected k H ↔ IsNilpotent (RingHom.ker
      (Bialgebra.counitAlgHom k (ConvolutionDual k H) : ConvolutionDual k H →+* k)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCoconnected_of_forall_hasNonzeroFixedVector fun V _ _ _ _ _ ↦ ?_⟩
  · obtain ⟨F, hmono, h0, htop, hΔ⟩ := (isCoconnected_iff k H).mp h
    obtain ⟨n, hFn⟩ : ∃ n, F n = ⊤ :=
      ⟨_, (WellFoundedGT.iSup_eq_monotonicSequenceLimit ⟨F, hmono⟩).symm.trans htop⟩
    refine ⟨n + 1, (Submodule.eq_bot_iff _).mpr fun φ hφ ↦ WithConv.ofConv_injective ?_⟩
    ext x
    exact ofConv_eq_zero_of_mem_pow_of_mem h0 hmono hΔ n hφ (hFn ▸ Submodule.mem_top)
  · -- A nonzero vector of `V` killed by the augmentation ideal of the dual is fixed.
    obtain ⟨v, hv0, hkill⟩ := Ideal.exists_ne_zero_forall_smul_eq_zero_of_isNilpotent (M := V) h
    refine hasNonzeroFixedVector_iff.mpr ⟨v, hv0, ?_⟩
    refine (coact_eq_tmul_iff_forall_convolutionAction_eq_smul (φ := fun f : Module.Dual k H ↦ f)
      (fun x hx ↦ (Module.forall_dual_apply_eq_zero_iff k x).mp hx)).mpr fun φ ↦ ?_
    have := hkill (WithConv.toConv φ - algebraMap k (ConvolutionDual k H) (φ 1))
      (by simp [RingHom.mem_ker, LinearMap.convAlgebraMap_apply])
    rw [sub_smul, sub_eq_zero, algebraMap_smul, convolutionModule_smul] at this
    simpa only [convolutionAction_apply] using this

end TauCeti.Bialgebra
