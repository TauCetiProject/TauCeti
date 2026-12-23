/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# Symmetric `2`-cocycles with divisible coefficients

A `2`-cocycle `f` of a commutative group `A`, with values in an abelian group `D` carrying the
trivial action, is *symmetric* when `f (a, b) = f (b, a)`. The extension of `A` by `D` that such a
cocycle builds (`TauCeti.FactorSet.groupExtension`) is commutative, and when `D` is divisible the
inclusion of `D` has a retraction, so the extension splits and `f` is a coboundary.

## Main results

* `TauCeti.isCoboundary₂_of_isCocycle₂_of_symm`: a symmetric `2`-cocycle of a commutative group,
  with values in a divisible abelian group with the trivial action, is a coboundary.
-/

public section

namespace TauCeti

open groupCohomology
open scoped commutatorElement

/-- **A symmetric `2`-cocycle of a commutative group with divisible coefficients is a
coboundary.** Let `A` be a commutative group acting trivially on a divisible abelian group `D`.
Every `2`-cocycle `f : A × A → D` with `f (a, b) = f (b, a)` is a `2`-coboundary. -/
theorem isCoboundary₂_of_isCocycle₂_of_symm {A D : Type*} [CommGroup A] [AddCommGroup D]
    [IsDivisibleBy D ℕ] [SMul A D] (htriv : ∀ (g : A) (d : D), g • d = d) {f : A × A → D}
    (hf : IsCocycle₂ f) (hsymm : ∀ a b, f (a, b) = f (b, a)) : IsCoboundary₂ f := by
  -- The central extension of `A` by `D` with the normalized factor set `f - f (1, 1)` is
  -- commutative, because its commutators are `f (a, b) - f (b, a)`
  -- (`TauCeti.FactorSet.commutatorElement_eq_inl`). As `D` is divisible, the inclusion of `D` has
  -- a retraction `r`, and `f` is the coboundary of `a ↦ r (σ a) + f (1, 1)`, for the canonical
  -- section `σ`.
  let _ := trivialMulDistribMulAction A (Multiplicative D)
  let α : FactorSet A (Multiplicative D) :=
    { toFun p := Multiplicative.ofAdd (f p - f (1, 1))
      isMulCocycle₂' g h j := by
        have hc := hf g h j
        rw [htriv] at hc
        simp only [trivialMulDistribMulAction_smul, ← ofAdd_add, sub_add_sub_comm, hc]
      map_one_one' := by simp }
  have hα (p : A × A) : (α p).toAdd = f p - f (1, 1) := by simp [α]
  have hcomm (x y : α.Extension) : x * y = y * x := by
    rw [← commutatorElement_eq_one_iff_mul_comm,
      FactorSet.commutatorElement_eq_inl α trivialMulDistribMulAction_smul]
    simp [α, hsymm x.right y.right]
  let _ : CommGroup α.Extension := { (inferInstance : Group α.Extension) with mul_comm := hcomm }
  -- as `D` is divisible, the inclusion of the kernel has a retraction `r`
  obtain ⟨r, hr⟩ := (Module.Baer.of_isDivisibleBy D).extension_property_addMonoidHom
    (FactorSet.inl α).toAdditive (FactorSet.inl_injective α)
    (AddEquiv.additiveMultiplicative D).toAddMonoidHom
  have hri (m : Multiplicative D) : r (Additive.ofMul (FactorSet.inl α m)) = m.toAdd := by
    simpa using DFunLike.congr_fun hr (Additive.ofMul m)
  refine ⟨fun a ↦ r (Additive.ofMul (α.canonicalSection a)) + f (1, 1), fun a b ↦ ?_⟩
  -- apply `r` to `σ a * σ b = inl (α (a, b)) * σ (a * b)`
  have h := congrArg (fun x ↦ r (Additive.ofMul x)) (α.canonicalSection_mul a b)
  simp only [ofMul_mul, map_add, hri, hα] at h
  simp only [htriv]
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

end TauCeti
