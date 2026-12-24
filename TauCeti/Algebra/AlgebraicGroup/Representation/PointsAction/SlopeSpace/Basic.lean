/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# Slope spaces of a representation

Let `G` be an affine group over a field `E`, let `L` be a field over `E` with an `E`-algebra
endomorphism `σ`, and let `b ∈ G(L)`. For a representation `V` of `G`, of any dimension, this file
studies the slope spaces of the `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of `L ⊗[E] V`
(`TauCeti.Comodule.semilinearEndOfPoint`), and gives two criteria for them to span.

Every representation is the union of its finite-dimensional subrepresentations, so the slope spaces
span as soon as they do so in finite dimension. If `σ` fixes `π ≠ 0`, it is also enough that they
span for the regular representation `H`, since the coaction embeds `V` into a sum of copies of `H`.

## Main results

* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular`: the slope spaces of
  every representation span if those of the regular representation do.
* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite`: the slope spaces
  of a representation span if those of its finite-dimensional subrepresentations do.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

section Regular

variable {E L H V : Type*} [CommSemiring E] [Field L] [Algebra E L] [Semiring H] [Algebra E H]
  [Coalgebra E H] [AddCommMonoid V] [Module E V] [Comodule E H V] {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {π : L}

/-- **Reduction to the regular representation.** Let `σ` fix `π ≠ 0`. If the slope spaces of
`b ∘ (σ ⊗ id)` span `L ⊗[E] H` for the regular representation `H`, then they span `L ⊗[E] V` for
every representation `V`. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular (hσπ : σ π = π)
    (hπ : π ≠ 0) (h : ⨆ q, (semilinearEndOfPoint H σ b).slopeSpace π q = ⊤) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace π q = ⊤ := by
  -- The coaction embeds `V` into the cofree comodule `V ⊗[E] H`, and the counit splits it.
  let := cofree E H V
  refine LinearMap.iSup_slopeSpace_eq_top_of_injective hσπ hπ
    ((Hom.cofreeLift (C := H) (LinearMap.id : V →ₗ[E] V)).toLinearMap.baseChange L)
    (baseChange_semilinearEndOfPoint σ _ b) ?_ ?_
  · refine LinearMap.injective_of_comp_eq_id _ ((cofreeCounit E H V).baseChange L) ?_
    rw [← LinearMap.baseChange_comp, Hom.cofreeCounit_comp_cofreeLift, LinearMap.baseChange_id]
  -- The scalar extension of `V ⊗[E] H` is spanned by the images of the morphisms `x ↦ v ⊗ x` from
  -- `H`.
  let F (v : V) : Hom E H H (V ⊗[E] H) :=
    Hom.cofreeLift (LinearMap.toSpanSingleton E V v ∘ₗ Coalgebra.counit)
  refine LinearMap.iSup_slopeSpace_eq_top_of_iSup_range (fun v ↦ (F v).toLinearMap.baseChange L)
    (fun v ↦ baseChange_semilinearEndOfPoint σ (F v) b) ?_ fun _ ↦ h
  refine (Submodule.eq_top_iff').2 fun x ↦ ?_
  induction x with
  | add x y hx hy => exact add_mem hx hy
  | tmul a t =>
    induction t with
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | tmul v x => exact Submodule.mem_iSup_of_mem v ⟨a ⊗ₜ x, by
      simp [F, LinearMap.rTensor_comp_apply]⟩

end Regular

section Subcomodule

variable {E L H V : Type*} [Field E] [Field L] [Algebra E L] [Ring H] [Algebra E H]
  [Coalgebra E H] [AddCommMonoid V] [Module E V] [Comodule E H V] {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {π : L}

/-- **Reduction to finite-dimensional representations.** If the slope spaces of `b ∘ (σ ⊗ id)` span
`L ⊗[E] N` for every finite-dimensional subrepresentation `N` of `V`, then they span `L ⊗[E] V`. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite
    (h : ∀ N : Subcomodule E H V, Module.Finite E N →
      ⨆ q, (semilinearEndOfPoint N σ b).slopeSpace π q = ⊤) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace π q = ⊤ := by
  -- `V` is the union of its finite-dimensional subcomodules.
  refine LinearMap.iSup_slopeSpace_eq_top_of_iSup_range
    (Θ := fun N : Subcomodule.finiteSubcomodules (R := E) (C := H) (M := V) ↦
      semilinearEndOfPoint N.val σ b)
    (fun N ↦ (Subcomodule.subtype N.val).toLinearMap.baseChange L)
    (fun N ↦ baseChange_semilinearEndOfPoint σ (Subcomodule.subtype N.val) b) ?_
    fun N ↦ h N.val (Subcomodule.mem_finiteSubcomodules.1 N.property)
  simp only [LinearMap.range_baseChange, Subcomodule.range_subtype_toLinearMap]
  rw [← Submodule.baseChange_iSup, ← Subcomodule.sSup_toSubmodule,
    Subcomodule.sSup_finiteSubcomodules_eq_top, Subcomodule.top_toSubmodule,
    Submodule.baseChange_top]

end Subcomodule

end TauCeti
