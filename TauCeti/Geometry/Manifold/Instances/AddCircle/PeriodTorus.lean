/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Prod
public import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# The torus of two periods in a quotient by a discrete submodule

Let `L` be a discrete submodule, over any ring, of a finite-dimensional real vector space `E`, for
instance a lattice. Two elements `a, b` of `L` define a smooth map of the oriented torus `ℝ² / ℤ²`
into `E / L`,

`(s, t) ↦ s a + t b`

(`Submodule.orbitRelQuotientPeriodTorus`). Its derivative is the linear map `(u, v) ↦ u a + v b`,
with the tangent spaces of `E / L` identified with `E` by the projection
(`Submodule.mfderiv_orbitRelQuotientPeriodTorus_apply`). The image of the fundamental class of the
torus is the class `[a, b] ∈ H₂(E / L; ℤ)` of the ordered pair of periods, on which integral classes
of degree two, such as the first Chern class of a line bundle on a complex torus, are evaluated.
The one-dimensional analogue is the loop of a period, `AddSubgroup.orbitRelQuotientPeriodLoop`,
which is stated for additive subgroups, here `L.toAddSubgroup`.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorems 1.17–1.18 and
  Corollary 1.20.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, Chapter 2.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Type*} [Ring R] [Module R E] (L : Submodule R E)

/-- The map `s ↦ s a` of the line into `E / L`, for a period `a ∈ L`, has period one. -/
private theorem periodic_mk_smul (a : L) :
    Periodic (fun s : ℝ ↦ _root_.Quotient.mk (AddAction.orbitRel L E) (s • (a : E))) 1 := fun s ↦ by
  refine L.orbitRelQuotient_mk_eq_mk_iff.2 ?_
  rw [add_smul, one_smul, add_sub_cancel_left]
  exact a.property

private theorem lift_add_lift_comp_prodMap (a b : L) :
    (fun x : UnitAddCircle × UnitAddCircle ↦
        (L.periodic_mk_smul a).lift x.1 + (L.periodic_mk_smul b).lift x.2) ∘
        Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) =
      _root_.Quotient.mk (AddAction.orbitRel L E) ∘
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a : E) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b : E)) := by
  funext x
  simp [Periodic.lift_coe, L.orbitRelQuotient_mk_add]

variable [LocallyCompactSpace E] [DiscreteTopology L]

/-- **The torus of two periods.** For `a, b` in the discrete submodule `L`, the smooth map
`(s, t) ↦ s a + t b` of the torus `ℝ / ℤ × ℝ / ℤ` into `E / L`
(`Submodule.orbitRelQuotientPeriodTorus_coe`). -/
def orbitRelQuotientPeriodTorus (a b : L) :
    C^∞⟮𝓘(ℝ).prod 𝓘(ℝ), UnitAddCircle × UnitAddCircle; 𝓘(ℝ, E),
      AddAction.orbitRel.Quotient L E⟯ :=
  ⟨fun x ↦ (L.periodic_mk_smul a).lift x.1 + (L.periodic_mk_smul b).lift x.2, by
    rw [← (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff_comp_iff
      (AddCircle.prodMap_coe_surjective 1 1) le_rfl, lift_add_lift_comp_prodMap]
    exact TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff.comp
      (ContinuousLinearMap.contDiff _).contMDiff⟩

/-- The underlying function of the torus of two periods, in terms of the lifts of the maps
`s ↦ s a` and `t ↦ t b` to the circle. -/
private theorem coe_orbitRelQuotientPeriodTorus (a b : L) :
    ⇑(L.orbitRelQuotientPeriodTorus a b) = fun x : UnitAddCircle × UnitAddCircle ↦
      (L.periodic_mk_smul a).lift x.1 + (L.periodic_mk_smul b).lift x.2 :=
  rfl

/-- The torus of the periods `a, b` sends `(s, t)` to the class of `s a + t b`. -/
@[simp]
theorem orbitRelQuotientPeriodTorus_coe (a b : L) (s t : ℝ) :
    L.orbitRelQuotientPeriodTorus a b ((s : UnitAddCircle), (t : UnitAddCircle)) =
      _root_.Quotient.mk (AddAction.orbitRel L E) (s • (a : E) + t • (b : E)) := by
  simp [coe_orbitRelQuotientPeriodTorus, Periodic.lift_coe, L.orbitRelQuotient_mk_add]

/-- **The derivative of the torus of two periods** is `(u, v) ↦ u a + v b`, with the tangent spaces
of `E / L` identified with `E` by the projection. -/
theorem mfderiv_orbitRelQuotientPeriodTorus_apply (a b : L) (x : UnitAddCircle × UnitAddCircle)
    (v : ℝ × ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) (L.orbitRelQuotientPeriodTorus a b) x v =
      v.1 • (a : E) + v.2 • (b : E) := by
  obtain ⟨z, rfl⟩ := AddCircle.prodMap_coe_surjective 1 1 x
  let A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a : E) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b : E)
  -- Both derivatives of coverings are the identity in the quotient charts.
  have h₁ := (((L.orbitRelQuotientPeriodTorus a b).contMDiff.mdifferentiable (by simp)
    _).hasMFDerivAt).comp z (AddCircle.hasMFDerivAt_prodMap_coe 1 1 z)
  have h₂ := (L.hasMFDerivAt_orbitRelQuotient_mk (𝕜 := ℝ) (A z)).comp z A.hasMFDerivAt
  have hc : (L.orbitRelQuotientPeriodTorus a b) ∘
      Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) =
      _root_.Quotient.mk (AddAction.orbitRel L E) ∘ A := by
    rw [coe_orbitRelQuotientPeriodTorus, lift_add_lift_comp_prodMap]
  rw [hc] at h₁
  exact congr($(hasMFDerivAt_unique h₁ h₂) v)

end Submodule
