/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Slope spaces of a representation

Let `G` be an affine group over a commutative ring `E`, let `L` be a field over `E` with an
`E`-algebra endomorphism `σ`, and let `b ∈ G(L)`. For a representation `V` of `G`, of any dimension,
this file studies the slope spaces of the `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of `L ⊗[E] V`
(`TauCeti.Comodule.semilinearEndOfPoint`), and gives two criteria for them to span.

The space `L ⊗[E] V` is the union of its finite-dimensional subspaces which are stable under
`b ∘ (σ ⊗ id)`, so the slope spaces span as soon as they do so in finite dimension. If `σ` fixes
`π`, it is also enough that they span for the regular representation `H`, since the coaction embeds
`L ⊗[E] V` into a sum of copies of `L ⊗[E] H`.

## Main results

* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular`: the slope spaces of
  every representation span if those of the regular representation do.
* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite`: the slope spaces
  of a representation span if those of its finite-dimensional stable subspaces do.
* `TauCeti.Comodule.map_pointsAction_slopeSpace_semilinearEndOfPoint`: the action of `g` maps the
  slope spaces for `b` onto those for the `σ`-conjugate `g b σ(g)⁻¹`.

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

/-- **Reduction to the regular representation.** Let `σ` fix `π`. If the slope spaces of
`b ∘ (σ ⊗ id)` span `L ⊗[E] H` for the regular representation `H`, then they span `L ⊗[E] V` for
every representation `V`. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular (hσπ : σ π = π)
    (h : ⨆ q, (semilinearEndOfPoint H σ b).slopeSpace π q = ⊤) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace π q = ⊤ := by
  -- The coaction embeds `V` into the cofree comodule `V ⊗[E] H`, and the counit splits it.
  let := cofree E H V
  refine LinearMap.iSup_slopeSpace_eq_top_of_injective hσπ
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

section HopfAlgebra

variable {E L H V : Type*} [CommSemiring E] [Field L] [Algebra E L] [Semiring H] [HopfAlgebra E H]
  [AddCommMonoid V] [Module E V] [Comodule E H V] {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {π : L}

variable (V) in
/-- **Slope spaces under twisted conjugation.** The action of `g` on `L ⊗[E] V` maps the slope
spaces of `b ∘ (σ ⊗ id)` onto those attached to the `σ`-conjugate `g b σ(g)⁻¹`. -/
theorem Comodule.map_pointsAction_slopeSpace_semilinearEndOfPoint (g : WithConv (H →ₐ[E] L))
    (q : ℚ) :
    ((semilinearEndOfPoint V σ b).slopeSpace π q).map (pointsAction V g : L ⊗[E] V →ₗ[L] L ⊗[E] V) =
      (semilinearEndOfPoint V σ (g * b * (AlgHom.mapValue σ g)⁻¹)).slopeSpace π q :=
  LinearEquiv.map_slopeSpace_of_semiconj _ (fun x ↦ by
    simpa only [← pointsAction_toLinearMap, LinearEquiv.coe_toLinearMap] using
      endOfPoint_semilinearEndOfPoint σ g b x) q

/-- **Reduction to finite dimension.** The slope spaces of `b ∘ (σ ⊗ id)` span `L ⊗[E] V` if the
slope spaces of its restriction to every finite-dimensional stable subspace, which is injective,
span this subspace. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite
    (h : ∀ (N : Submodule L (L ⊗[E] V)) [Module.Finite L N]
      (hN : ∀ x ∈ N, semilinearEndOfPoint V σ b x ∈ N),
      Function.Injective ((semilinearEndOfPoint V σ b).restrict hN) →
        ⨆ q, ((semilinearEndOfPoint V σ b).restrict hN).slopeSpace π q = ⊤) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace π q = ⊤ := by
  -- For `v ∈ V`, let `N v` be the span of the values `y v φ` of the coaction of `v` at all linear
  -- maps `φ : H → L`. It is stable, of finite dimension, and contains `1 ⊗ v = y v ε`.
  let y (v : V) (φ : H →ₗ[E] L) : L ⊗[E] V :=
    TensorProduct.comm E V L (φ.lTensor V (coact (R := E) (C := H) v))
  let N (v : V) : Submodule L (L ⊗[E] V) := .span L (Set.range (y v))
  have hN (v : V) : ∀ x ∈ N v, semilinearEndOfPoint V σ b x ∈ N v := by
    refine Submodule.span_le (p := (N v).comap (semilinearEndOfPoint V σ b)).2 ?_
    rintro _ ⟨φ, rfl⟩
    exact Submodule.subset_span ⟨_, (semilinearEndOfPoint_comm_lTensor_coact σ b φ v).symm⟩
  have hfin (v : V) : Module.Finite L (N v) := by
    obtain ⟨P, hP, hy⟩ :=
      TensorProduct.exists_fg_forall_comm_lTensor_mem L (coact (R := E) (C := H) v)
    have := Module.Finite.iff_fg.2 hP
    exact Submodule.finiteDimensional_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 hy))
  have : Module.Flat L (L ⊗[E] V) :=
    let := Module.addCommMonoidToAddCommGroup L (M := L ⊗[E] V)
    inferInstance
  have hinj := semilinearEndOfPoint_injective (V := V) σ.injective b
  refine LinearMap.iSup_slopeSpace_eq_top_of_iSup_range
    (Θ := fun v ↦ (semilinearEndOfPoint V σ b).restrict (hN v)) (fun v ↦ (N v).subtype)
    (fun v ↦ LinearMap.coe_restrict_apply (hN v)) ?_
    fun v ↦ h (N v) (hN v) fun _ _ hx ↦ Subtype.ext (hinj (congrArg Subtype.val hx))
  simp only [Submodule.range_subtype]
  rw [eq_top_iff, ← Submodule.baseChange_top, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨v, -, rfl⟩
  refine Submodule.mem_iSup_of_mem v
    (Submodule.subset_span ⟨Algebra.linearMap E L ∘ₗ Coalgebra.counit, ?_⟩)
  simp [y, LinearMap.lTensor_comp_apply]

end HopfAlgebra

end TauCeti
