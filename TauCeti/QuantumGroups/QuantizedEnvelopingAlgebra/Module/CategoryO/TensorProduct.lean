/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
import Mathlib.RingTheory.Finiteness.Bilinear
import TauCeti.LinearAlgebra.LinearIndependent.NatSpan

/-!
# Tensor products in the category `O` of the quantized enveloping algebra

Let `U = QuantizedEnvelopingAlgebra D q`. The tensor product of two modules in the category `O(U)`
lies in `O(U)` (`TauCeti.QuantizedEnvelopingAlgebra.IsCategoryO.tensor`). If the weights of `M` lie
in the cones `λ - Q⁺` for `λ ∈ S` and those of `N` in the cones `μ - Q⁺` for `μ ∈ T`, then the
weights of `M ⊗ N` lie in the cones `λ + μ - Q⁺`. A weight space `(M ⊗ N)_ν` is the sum of the
images of the `M_a ⊗ N_(ν-a)`, and only finitely many of these are nonzero, since the simple roots
are linearly independent. The set of simple roots may be infinite, and `q` is arbitrary.

For generic `q` the dimensions of the weight spaces of `M ⊗ N` are given by
`TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.finrank_weightSpace_tensor`.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapters 3 and 5.
-/

public section

open TauCeti.BialgebraModule
open scoped Pointwise

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- **The tensor product of two modules in `O(U)` lies in `O(U)`.** -/
theorem IsCategoryO.tensor (hM : IsCategoryO D q M) (hN : IsCategoryO D q N) :
    IsCategoryO D q (Tensor K (QuantizedEnvelopingAlgebra D q) M N) := by
  have hMt := hM.isTypeOneWeightModule
  have hNt := hN.isTypeOneWeightModule
  obtain ⟨S, hS, hSw⟩ := hM.exists_finite_forall_sub_mem_closure
  obtain ⟨T, hT, hTw⟩ := hN.exists_finite_forall_sub_mem_closure
  let V (nu a : X) := Submodule.map₂ (TensorProduct.mk K M N) (weightSpace D q M a)
    (weightSpace D q N (nu - a))
  have hV {nu a : X} (h : V nu a ≠ ⊥) : ∃ lam ∈ S, ∃ mu ∈ T,
      lam - a ∈ AddSubmonoid.closure (Set.range D.root) ∧
        mu - (nu - a) ∈ AddSubmonoid.closure (Set.range D.root) := by
    obtain ⟨lam, hlam, h₁⟩ := hSw a fun h0 => h (by simp [V, h0])
    obtain ⟨mu, hmu, h₂⟩ := hTw (nu - a) fun h0 => h (by simp [V, h0])
    exact ⟨lam, hlam, mu, hmu, h₁, h₂⟩
  refine ⟨hMt.tensor hNt, fun nu => ?_, S + T, hS.add hT, fun nu hnu => ?_⟩
  · have hfin : {a | V nu a ≠ ⊥}.Finite := by
      refine (hS.biUnion fun lam _ => hT.biUnion fun mu _ =>
        ((D.linearIndependent_root.restrict_scalars' ℕ).finite_pairs_sub_mem_natSpan
          lam mu nu).image Prod.fst).subset fun a ha => ?_
      obtain ⟨lam, hlam, mu, hmu, h₁, h₂⟩ := hV ha
      rw [← Submodule.span_nat_eq_addSubmonoidClosure] at h₁ h₂
      exact Set.mem_biUnion hlam (Set.mem_biUnion hmu
        ⟨(a, nu - a), ⟨h₁, h₂, add_sub_cancel a nu⟩, rfl⟩)
    have := hfin.to_subtype
    have (a : X) : Module.Finite K (V nu a) :=
      Module.Finite.iff_fg.mpr (.map₂ _ (Module.Finite.iff_fg.mp
        (hM.finiteDimensional_weightSpace a)) (Module.Finite.iff_fg.mp
        (hN.finiteDimensional_weightSpace _)))
    have hsup : Module.Finite K ↥(⨆ a, V nu a) := by
      rw [← iSup_ne_bot_subtype]
      infer_instance
    rw [← hMt.map_tensorEquiv_weightSpace hNt] at hsup
    exact Module.Finite.equiv ((tensorEquiv K _ M N).submoduleMap _).symm
  · obtain ⟨a, ha⟩ : ∃ a, V nu a ≠ ⊥ := by
      by_contra! h
      exact hnu ((Submodule.map_eq_bot_iff (e := tensorEquiv K _ M N)).mp
        ((hMt.map_tensorEquiv_weightSpace hNt nu).trans (iSup_eq_bot.mpr h)))
    obtain ⟨lam, hlam, mu, hmu, h₁, h₂⟩ := hV ha
    exact ⟨lam + mu, Set.add_mem_add hlam hmu, by
      simpa only [← add_sub_add_comm, add_sub_cancel] using add_mem h₁ h₂⟩

end TauCeti.QuantizedEnvelopingAlgebra
