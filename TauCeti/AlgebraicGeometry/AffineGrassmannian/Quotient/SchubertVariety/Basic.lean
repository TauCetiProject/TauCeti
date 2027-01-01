/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.ConstantLoop
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Orbit
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Closure
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.ResidueField

/-!
# Affine Schubert varieties in the loop Grassmannian

Let `G = Spec H` be an affine group over a commutative ring `k`, and let `x ∈ LG(k)` be a loop. The
*closure* of the orbit `L⁺G · x` in the loop Grassmannian `Gr_G` is the smallest closed subfunctor
of `Gr_G` which contains the orbit. For a cocharacter `μ` of `G` and `x = t^μ` this is the *affine
Schubert variety* `S_μ`. The orbit of `t^μ`, the open Schubert cell, is
`TauCeti.HopfAlgebra.positiveLoopOrbit`.

The coordinate ring of the positive loop group `L⁺G` is `positiveLoopHopfAlgebra k H`. If it is
projective as a `k`-module, for instance if `k` is a field, then the closure of the orbit is stable
under `L⁺G`. If it is reduced, then the closure is determined by the translates of `x` over fields:
a closed subfunctor contains the closure as soon as it contains `g x` for all positive loops `g`
over fields.

The closure is defined as a subfunctor. We do not prove here that it is representable.

## Main definitions

* `TauCeti.HopfAlgebra.positiveLoopOrbitClosure x`: the closure of the orbit of `x`.

## Main results

* `TauCeti.HopfAlgebra.isClosedSubfunctor_positiveLoopOrbitClosure` and
  `TauCeti.HopfAlgebra.positiveLoopOrbitClosure_le_iff`: it is the smallest closed subfunctor which
  contains the orbit.
* `TauCeti.HopfAlgebra.positiveLoopOrbitClosure_le_iff_of_isReduced`: containment in a closed
  subfunctor can be checked over fields.
* `TauCeti.HopfAlgebra.positiveLoopPerm_mapValue_mem_positiveLoopOrbitClosure`: stability under the
  specializations of a positive loop over a projective `k`-algebra.
* `TauCeti.HopfAlgebra.positiveLoopPerm_mem_positiveLoopOrbitClosure_iff`: stability under `L⁺G`.
* `TauCeti.HopfAlgebra.positiveLoopOrbitClosure_le_positiveLoopOrbitClosure_iff`: the closure for
  `x` contains the closure for `y` exactly when it contains the point `y`.
* `TauCeti.HopfAlgebra.isConstantLoopStable_positiveLoopOrbitClosure` and
  `TauCeti.HopfAlgebra.isConstantLoopStable_positiveLoopOrbitClosure_of_projective`: stability under
  constant loops, which is the hypothesis of the weight decomposition of tangent spaces. The second
  does not assume that the coordinate ring of `L⁺G` is projective.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), §2.1.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.
-/

public section

open CategoryTheory Opposite WithConv TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

section Closure

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- **The closure of an orbit of the positive loop group.** For `x ∈ LG(k)`, the smallest closed
subfunctor of `Gr_G` which contains the orbit `L⁺G · x`. For `x = t^μ` this is the affine Schubert
variety of the cocharacter `μ`. -/
def positiveLoopOrbitClosure (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    Subfunctor (loopGrassmannian k H).obj :=
  closedClosure _ (positiveLoopOrbit x)

variable (x : WithConv (H →ₐ[k] k⸨X⸩))

/-- The defining formula of `positiveLoopOrbitClosure`. -/
theorem positiveLoopOrbitClosure_def :
    positiveLoopOrbitClosure x = closedClosure _ (positiveLoopOrbit x) :=
  (rfl)

/-- The closure of the orbit is a closed subfunctor. -/
@[simp]
theorem isClosedSubfunctor_positiveLoopOrbitClosure :
    IsClosedSubfunctor (positiveLoopOrbitClosure x) :=
  isClosedSubfunctor_closedClosure _

/-- The closure of the orbit is a sheaf for the fpqc topology. -/
theorem isSheaf_positiveLoopOrbitClosure :
    Presieve.IsSheaf (CommAlgCat.fpqcTopology k) (positiveLoopOrbitClosure x).toFunctor :=
  (isClosedSubfunctor_positiveLoopOrbitClosure x).isSheaf_of_le le_rfl
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property)

/-- The orbit lies in its closure. -/
theorem positiveLoopOrbit_le_positiveLoopOrbitClosure :
    positiveLoopOrbit x ≤ positiveLoopOrbitClosure x :=
  (closedClosure _).le_closure _

/-- The point `x` lies in the closure of its orbit. -/
@[simp]
theorem constPt_loopGrassmannianClass_mem_positiveLoopOrbitClosure (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    constPt (loopGrassmannianClass x) A.unop.unop ∈ (positiveLoopOrbitClosure x).obj A :=
  positiveLoopOrbit_le_positiveLoopOrbitClosure x A
    (constPt_loopGrassmannianClass_mem_positiveLoopOrbit x A)

/-- The class of `x` over `k` lies in the closure of the orbit of `x`. -/
@[simp]
theorem loopGrassmannianClass_mem_positiveLoopOrbitClosure :
    loopGrassmannianClass x ∈ (positiveLoopOrbitClosure x).obj (op (op (.of k k))) := by
  simpa only [constPt_self] using
    constPt_loopGrassmannianClass_mem_positiveLoopOrbitClosure x (op (op (.of k k)))

variable {x}

/-- **The universal property of the closure.** A closed subfunctor of `Gr_G` contains the closure of
the orbit of `x` exactly when it contains the orbit. -/
theorem positiveLoopOrbitClosure_le_iff {Z : Subfunctor (loopGrassmannian k H).obj}
    (hZ : IsClosedSubfunctor Z) : positiveLoopOrbitClosure x ≤ Z ↔ positiveLoopOrbit x ≤ Z :=
  hZ.closedClosure_le_iff

/-- A closed subfunctor of `Gr_G` contains the closure of the orbit of `x` exactly when it contains
the points `g x` for all positive loops `g`. -/
theorem positiveLoopOrbitClosure_le_iff_forall_positiveLoopPerm_mem
    {Z : Subfunctor (loopGrassmannian k H).obj} (hZ : IsClosedSubfunctor Z) :
    positiveLoopOrbitClosure x ≤ Z ↔
      ∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)),
        positiveLoopPerm k H A g (constPt (loopGrassmannianClass x) A.unop.unop) ∈ Z.obj A :=
  (positiveLoopOrbitClosure_le_iff hZ).trans <| positiveLoopOrbit_le_iff <|
    hZ.isSheaf_of_le le_rfl ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property)

end Closure

section Stable

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]
  {x y : WithConv (H →ₐ[k] k⸨X⸩)}

/-- **The closure of the orbit is determined over fields.** If the coordinate ring of `L⁺G` is
reduced, then a closed subfunctor of `Gr_G` contains the closure of the orbit of `x` exactly when it
contains the points `g x` for all positive loops `g` over fields. -/
theorem positiveLoopOrbitClosure_le_iff_of_isReduced [IsReduced (positiveLoopHopfAlgebra k H)]
    {Z : Subfunctor (loopGrassmannian k H).obj} (hZ : IsClosedSubfunctor Z) :
    positiveLoopOrbitClosure x ≤ Z ↔
      ∀ (K : Type u) [Field K] [Algebra k K] (g : WithConv (H →ₐ[k] K⟦X⟧)),
        positiveLoopPerm k H (op (op (.of k K))) g
          (constPt (loopGrassmannianClass x) (.of k K)) ∈ Z.obj (op (op (.of k K))) := by
  refine (positiveLoopOrbitClosure_le_iff_forall_positiveLoopPerm_mem hZ).trans
    ⟨fun h K _ _ g ↦ h (op (op (.of k K))) g, fun h A g ↦ ?_⟩
  -- The translate of `x` by the universal positive loop lies in `Z`, because it does so at all
  -- residue fields of the coordinate ring of `L⁺G`.
  have hu : positiveLoopPerm k H (op (op (.of k (positiveLoopHopfAlgebra k H))))
      (universalPositiveLoop k H) (constPt (loopGrassmannianClass x) _) ∈ Z.obj _ :=
    (hZ.mem_iff_forall_map_toPrimeResidueField_mem _).mpr fun p ↦ by
      rw [loopGrassmannian_map_positiveLoopPerm, map_constPt]
      exact h p.asIdeal.ResidueField _
  obtain ⟨φ, rfl⟩ := (positiveLoopPointsMulEquiv k H A.unop.unop).surjective g
  have := Z.map (CommAlgCat.ofHom φ.ofConv).op.op hu
  rwa [Set.mem_preimage, loopGrassmannian_map_positiveLoopPerm, map_constPt, Quiver.Hom.unop_op,
    Quiver.Hom.unop_op, CommAlgCat.hom_ofHom, mapValue_universalPositiveLoop] at this

/-- **The closure of the orbit is stable under projective families of positive loops.** Let `g` be a
positive loop over a `k`-algebra `B` which is projective as a `k`-module. Then the closure of the
orbit is stable under the specializations of `g` along all homomorphisms `φ : B → A`. -/
theorem positiveLoopPerm_mapValue_mem_positiveLoopOrbitClosure {B : Type u} [CommRing B]
    [Algebra k B] [Module.Projective k B] (g : WithConv (H →ₐ[k] B⟦X⟧))
    {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (φ : B →ₐ[k] A.unop.unop) {z : (loopGrassmannian k H).obj.obj A}
    (hz : z ∈ (positiveLoopOrbitClosure x).obj A) :
    positiveLoopPerm k H A (AlgHom.mapValue (PowerSeries.mapAlgHom φ) g) z ∈
      (positiveLoopOrbitClosure x).obj A :=
  -- The orbit is stable, and the closure is compatible with products with the affine scheme
  -- `Spec B`.
  (isClosedSubfunctor_positiveLoopOrbitClosure x).app_mem_of_mem_closedClosure
    (fun C ψ z ↦ positiveLoopPerm k H (op (op C)) (AlgHom.mapValue (PowerSeries.mapAlgHom ψ) g) z)
    (fun f ψ z ↦ by
      rw [loopGrassmannian_map_positiveLoopPerm, Quiver.Hom.unop_op, Quiver.Hom.unop_op,
        AlgHom.mapValue_mapValue, PowerSeries.mapAlgHom_comp])
    (fun C ψ z hz ↦ positiveLoopOrbit_le_positiveLoopOrbitClosure x _
      ((positiveLoopPerm_mem_positiveLoopOrbit_iff _).mpr hz)) φ hz

/-- **The closure of the orbit is stable under constant loops** with values in a group whose
coordinate ring `K` is projective over `k`, for instance a split torus or `𝔾ₐ`. The coordinate ring
of `L⁺G` need not be projective. -/
theorem isConstantLoopStable_positiveLoopOrbitClosure_of_projective {K : Type u} [CommRing K]
    [_root_.Bialgebra k K] [Module.Projective k K] (π : H →ₐc[k] K)
    (x : WithConv (H →ₐ[k] k⸨X⸩)) : IsConstantLoopStable π (positiveLoopOrbitClosure x) := by
  refine isConstantLoopStable_iff.mpr fun R _ _ p y hy ↦ ?_
  -- The constant loop of `p` is a specialization of the constant loop of the universal point.
  have hp : AlgHom.mapValue (IsScalarTower.toAlgHom k R R⟦X⟧) (BialgHom.mapDomain π p) =
      AlgHom.mapValue (PowerSeries.mapAlgHom p.ofConv)
        (AlgHom.mapValue (IsScalarTower.toAlgHom k K K⟦X⟧)
          (BialgHom.mapDomain π (toConv (AlgHom.id k K)))) := by
    ext h : 2
    simp [PowerSeries.mapAlgHom_apply]
  rw [← positiveLoopPerm_mapValue_toAlgHom, hp]
  exact positiveLoopPerm_mapValue_mem_positiveLoopOrbitClosure _ p.ofConv hy

variable [Module.Projective k (positiveLoopHopfAlgebra k H)]

/-- **The closure of the orbit is stable under positive loops**, if the coordinate ring of `L⁺G` is
projective over `k`. -/
@[simp]
theorem positiveLoopPerm_mem_positiveLoopOrbitClosure_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) {z : (loopGrassmannian k H).obj.obj A} :
    positiveLoopPerm k H A g z ∈ (positiveLoopOrbitClosure x).obj A ↔
      z ∈ (positiveLoopOrbitClosure x).obj A := by
  have key (g) {z} (hz : z ∈ (positiveLoopOrbitClosure x).obj A) :
      positiveLoopPerm k H A g z ∈ (positiveLoopOrbitClosure x).obj A := by
    rw [← (positiveLoopPointsMulEquiv k H A.unop.unop).apply_symm_apply g,
      ← mapValue_universalPositiveLoop]
    exact positiveLoopPerm_mapValue_mem_positiveLoopOrbitClosure _ _ hz
  refine ⟨fun hz ↦ ?_, key g⟩
  have := key g⁻¹ hz
  rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at this

/-- **The closure order.** The closure of the orbit of `x` contains the closure of the orbit of `y`
exactly when it contains the point `y`, if the coordinate ring of `L⁺G` is projective over `k`. -/
theorem positiveLoopOrbitClosure_le_positiveLoopOrbitClosure_iff :
    positiveLoopOrbitClosure y ≤ positiveLoopOrbitClosure x ↔
      loopGrassmannianClass y ∈ (positiveLoopOrbitClosure x).obj (op (op (.of k k))) := by
  refine ⟨fun h ↦ h _ (loopGrassmannianClass_mem_positiveLoopOrbitClosure y), fun h ↦
    (positiveLoopOrbitClosure_le_iff_forall_positiveLoopPerm_mem
      (isClosedSubfunctor_positiveLoopOrbitClosure x)).mpr fun A g ↦
        (positiveLoopPerm_mem_positiveLoopOrbitClosure_iff g).mpr ?_⟩
  rw [constPt_def]
  exact (positiveLoopOrbitClosure x).map _ h

/-- The closure of the orbit is stable under constant loops, if the coordinate ring of `L⁺G` is
projective over `k`. -/
theorem isConstantLoopStable_positiveLoopOrbitClosure {K : Type*} [Semiring K]
    [_root_.Bialgebra k K] (π : H →ₐc[k] K) (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    IsConstantLoopStable π (positiveLoopOrbitClosure x) :=
  isConstantLoopStable_of_forall_positiveLoopPerm_mem π fun g _ hz ↦
    (positiveLoopPerm_mem_positiveLoopOrbitClosure_iff g).mpr hz

end Stable

end

end TauCeti.HopfAlgebra
