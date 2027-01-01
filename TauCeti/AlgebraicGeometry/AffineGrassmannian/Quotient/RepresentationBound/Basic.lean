/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RepresentationBounded.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Orbit
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Points
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc

/-!
# Bounds on the loop Grassmannian given by a representation

Let `G = Spec H` be an affine group over a commutative ring `k`, and `V` a representation of `G`. A
point of the loop Grassmannian `Gr_G = LG/L⁺G` over `R` is, locally for the fpqc topology, the class
of a loop `g`. Through `V` such a class gives the lattice `g (V ⊗ R⟦t⟧)` in `V ⊗ R⸨t⸩`. For smooth
`G` one can interpret the point as a `G`-torsor over `R⟦t⟧` with a trivialization over `R⸨t⸩`
(Zhu, Proposition 1.3.6); this is not used here.

This file defines the subfunctor `representationBound k H V a b` of `Gr_G` of the points whose
lattice `Λ'` satisfies `Λ' ⊆ tᵃ Λ` and `Λ ⊆ tᵇ Λ'` for the standard lattice `Λ = V ⊗ R⟦t⟧`. The
conditions are stated for loops: `g` has the bound `a`, and `g⁻¹` the bound `b`, in the sense of
`TauCeti.HopfAlgebra.representationBoundedLoops`.

If `V` is projective over `k`, this is a closed subfunctor, stable under the positive loop group
`L⁺G`. It contains the `L⁺G`-orbit of a loop `x` as soon as it contains the class of `x`. The bounds
are equations over the test ring itself, so they also restrict the points over nonreduced rings.

## Main definitions

* `TauCeti.HopfAlgebra.representationBound k H V a b`: the points of `Gr_G` that satisfy the bounds.

## Main results

* `TauCeti.HopfAlgebra.mem_representationBound_obj_iff` and
  `TauCeti.HopfAlgebra.mem_representationBound_iff`: membership in terms of loops.
* `TauCeti.HopfAlgebra.loopGrassmannianClass_mem_representationBound_iff`: the bounds for the class
  of a loop.
* `TauCeti.HopfAlgebra.loopGrassmannianClass_mapDomain_mem_representationBound_iff`: the bounds for
  the class of a loop in a diagonalizable subgroup, in terms of the weights of `V`.
* `TauCeti.HopfAlgebra.representationBound_dual`: the bounds given by the dual representation.
* `TauCeti.HopfAlgebra.isClosedSubfunctor_representationBound`: closedness.
* `TauCeti.HopfAlgebra.positiveLoopPerm_mem_representationBound_iff`: stability under `L⁺G`.
* `TauCeti.HopfAlgebra.positiveLoopOrbit_le_representationBound_iff`: the bounds for an orbit.
* `TauCeti.HopfAlgebra.positiveLoopOrbit_loopPoint_le_representationBound_iff`: the bounds for the
  orbit of `t^ψ` in terms of the weights of `V`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Definition 4.2.6 and Remark 4.2.8.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3.
-/

public section

open CategoryTheory Opposite TauCeti.Cocharacter TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v w

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [_root_.HopfAlgebra k H]
  (V : Type w) [AddCommGroup V] [Module k V] [Comodule k H V]

/-- **The bound on the loop Grassmannian given by a representation.** The points `z` of `Gr_G` such
that whenever `z` becomes the class of a loop `g` over an algebra `B`, the loop `g` has the bound
`a` on the representation `V`, and `g⁻¹` has the bound `b`. If `V` has a finite basis,
`Λ = V ⊗ B⟦t⟧` and `gΛ` is the lattice given by `z`, this says that `gΛ ⊆ tᵃ Λ` and
`Λ ⊆ tᵇ gΛ`. -/
def representationBound (a b : ℤ) : Subfunctor (loopGrassmannian k H).obj where
  obj A := {z | ∀ (B : CommAlgCat.{u} k) (f : A.unop.unop ⟶ B) (g : WithConv (H →ₐ[k] B⸨X⸩)),
    (loopGrassmannian k H).obj.map f.op.op z = loopGrassmannianClass g →
      g ∈ representationBoundedLoops k H V B a ∧ g⁻¹ ∈ representationBoundedLoops k H V B b}
  map φ z hz B f g hg := hz B (φ.unop.unop ≫ f) g <| by
    rw [← hg, op_comp, op_comp, Quiver.Hom.op_unop, Quiver.Hom.op_unop, Functor.map_comp_apply]

variable {k H V} {R : Type u} [CommRing R] [Algebra k R] {a b : ℤ}

/-- A point `z` over an object `A` of the site satisfies the bounds when every loop over an algebra
`B` with class the image of `z` under a morphism to `B` does. For an algebra `R` over `k` see
`mem_representationBound_iff`. -/
theorem mem_representationBound_obj_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k H).obj.obj A} :
    z ∈ (representationBound k H V a b).obj A ↔
      ∀ (B : CommAlgCat.{u} k) (f : A.unop.unop ⟶ B) (g : WithConv (H →ₐ[k] B⸨X⸩)),
        (loopGrassmannian k H).obj.map f.op.op z = loopGrassmannianClass g →
          g ∈ representationBoundedLoops k H V B a ∧
            g⁻¹ ∈ representationBoundedLoops k H V B b :=
  Iff.rfl

/-- A point `z` over `R` satisfies the bounds when every loop over an `R`-algebra with class the
image of `z` does. -/
theorem mem_representationBound_iff {z : LoopGrassmannianPoints k H R} :
    z ∈ (representationBound k H V a b).obj (op (op (.of k R))) ↔
      ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (g : WithConv (H →ₐ[k] S⸨X⸩)),
        loopGrassmannianMapValue f z = loopGrassmannianClass g →
          g ∈ representationBoundedLoops k H V S a ∧
            g⁻¹ ∈ representationBoundedLoops k H V S b := by
  simp_rw [mem_representationBound_obj_iff, loopGrassmannianMapValue_def]
  exact ⟨fun h S _ _ f ↦ h (.of k S) (CommAlgCat.ofHom f), fun h B f ↦ h B f.hom⟩

/-- **The bounds for the class of a loop.** The class of `g` satisfies the bounds given by a
projective representation `V` exactly when `g` has the bound `a` on `V` and `g⁻¹` has the bound
`b`. -/
@[simp]
theorem loopGrassmannianClass_mem_representationBound_iff [Module.Projective k V]
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    loopGrassmannianClass g ∈ (representationBound k H V a b).obj (op (op (.of k R))) ↔
      g ∈ representationBoundedLoops k H V R a ∧ g⁻¹ ∈ representationBoundedLoops k H V R b := by
  rw [mem_representationBound_iff]
  refine ⟨fun h ↦ h R (AlgHom.id k R) g (loopGrassmannianMapValue_id _), fun hg S _ _ f h hh ↦ ?_⟩
  -- The loop `h` differs from the image of `g` by a positive loop.
  rw [loopGrassmannianMapValue_loopGrassmannianClass, loopGrassmannianClass_eq_iff,
    ← mem_range_mapValue_ofPowerSeriesAlg_iff] at hh
  obtain ⟨p, hp⟩ := hh
  obtain rfl : h = AlgHom.mapValue (HahnSeries.mapAlgHom f) g *
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p := by
    rw [hp, mul_inv_cancel_left]
  rw [mul_inv_rev, ← map_inv, mul_mapValue_ofPowerSeriesAlg_mem_representationBoundedLoops_iff,
    mapValue_ofPowerSeriesAlg_mul_mem_representationBoundedLoops_iff, ← map_inv]
  exact hg.imp (mapValue_mapAlgHom_mem_representationBoundedLoops f)
    (mapValue_mapAlgHom_mem_representationBoundedLoops f)

/-- **The bounds for the class of a loop in a diagonalizable subgroup.** Let `V` be a representation
over a field. The class of the image under `D(X) → G` of a loop `g` of `D(X)` satisfies the bounds
`a` and `b` given by `V` exactly when `g(x) ∈ tᵃ R⟦t⟧` and `g(x⁻¹) ∈ tᵇ R⟦t⟧` for all weights `x` of
`V`. -/
theorem loopGrassmannianClass_mapDomain_mem_representationBound_iff {k : Type u} [Field k]
    {H : Type v} [CommRing H] [_root_.HopfAlgebra k H] {V : Type w} [AddCommGroup V] [Module k V]
    [Comodule k H V] {R : Type u} [CommRing R] [Algebra k R] {X : Type*} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {g : WithConv (MonoidAlgebra k X →ₐ[k] R⸨X⸩)} :
    loopGrassmannianClass (BialgHom.mapDomain π g) ∈
        (representationBound k H V a b).obj (op (op (.of k R))) ↔
      ∀ x, DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥ →
        g.ofConv (MonoidAlgebra.single x 1) ∈ LaurentSeries.lattice k R a ∧
          g.ofConv (MonoidAlgebra.single x⁻¹ 1) ∈ LaurentSeries.lattice k R b := by
  have hinv (x : X) :
      g⁻¹.ofConv (MonoidAlgebra.single x 1) = g.ofConv (MonoidAlgebra.single x⁻¹ 1) := by
    simp [WithConv.algHom_inv_apply]
  simp only [loopGrassmannianClass_mem_representationBound_iff, ← map_inv,
    mapDomain_mem_representationBoundedLoops_iff, hinv, ← forall₂_and]

variable (k H V) in
/-- Larger exponents are stronger bounds. -/
theorem representationBound_anti {a' b' : ℤ} (ha : a ≤ a') (hb : b ≤ b') :
    representationBound k H V a' b' ≤ representationBound k H V a b :=
  fun _ _ hz ↦ mem_representationBound_obj_iff.mpr fun B f g hg ↦
    (mem_representationBound_obj_iff.mp hz B f g hg).imp
      (fun h ↦ representationBoundedLoops_antitone k H V B ha h)
      (fun h ↦ representationBoundedLoops_antitone k H V B hb h)

attribute [local instance] Comodule.dual in
variable (k H V a b) in
/-- **Passing to the dual representation exchanges the two bounds.** -/
@[simp]
theorem representationBound_dual [Module.Finite k V] [Module.Projective k V] :
    representationBound k H (Module.Dual k V) a b = representationBound k H V b a := by
  ext A z
  simp_rw [mem_representationBound_obj_iff, mem_representationBoundedLoops_dual_iff, inv_inv,
    and_comm]

variable (k H V a b) in
/-- The points which satisfy the bounds form an fpqc sheaf. -/
theorem isSheaf_representationBound : Presieve.IsSheaf (CommAlgCat.fpqcTopology k)
    (representationBound k H V a b).toFunctor := by
  refine ((representationBound k H V a b).isSheaf_iff
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property)).mpr
      fun A z hz ↦ mem_representationBound_obj_iff.mpr fun C f g hg ↦ ?_
  -- Restrict the covering sieve of `z` along `f`.
  obtain ⟨n, B, p, hff, hp⟩ := CommAlgCat.mem_fpqcTopology_iff.mp
    ((CommAlgCat.fpqcTopology k).pullback_stable f.op hz)
  have hB (i : Fin n) :
      AlgHom.mapValue (HahnSeries.mapAlgHom (p i).hom) g ∈
          representationBoundedLoops k H V (B i) a ∧
        AlgHom.mapValue (HahnSeries.mapAlgHom (p i).hom) g⁻¹ ∈
          representationBoundedLoops k H V (B i) b := by
    rw [map_inv]
    refine mem_representationBound_obj_iff.mp (hp i) (B i) (𝟙 _) _ ?_
    rw [op_id, op_id, CategoryTheory.Functor.map_id_apply,
      ← loopGrassmannian_map_loopGrassmannianClass, ← hg, ← Functor.map_comp_apply, op_comp]
  have hinj (r : C) (hr : ∀ i, (p i).hom r = 0) : r = 0 :=
    hff.injective ((funext hr).trans (map_zero _).symm)
  exact ⟨mem_representationBoundedLoops_of_forall_mapValue _ hinj fun i ↦ (hB i).1,
    mem_representationBoundedLoops_of_forall_mapValue _ hinj fun i ↦ (hB i).2⟩

variable (k H V a b) in
/-- **The bounds given by a projective representation define a closed subfunctor of the loop
Grassmannian.** -/
theorem isClosedSubfunctor_representationBound [Module.Projective k V] :
    IsClosedSubfunctor (representationBound k H V a b) := by
  refine isClosedSubfunctor_of_isSheaf_of_exists_faithfullyFlat
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property).isSeparated
    (isSheaf_representationBound k H V a b) fun A z ↦ ?_
  -- Every point is the class of a loop over a faithfully flat algebra, and for the class of a loop
  -- the bounds are equations in the coefficients of the loop.
  obtain ⟨S, _, _, f, hf, g, hg⟩ :=
    exists_faithfullyFlat_loopGrassmannianMapValue_eq_loopGrassmannianClass (R := A) z
  obtain ⟨I, hI⟩ := exists_ideal_forall_mapValue_mem_representationBoundedLoops_iff V g a
  obtain ⟨J, hJ⟩ := exists_ideal_forall_mapValue_mem_representationBoundedLoops_iff V g⁻¹ b
  refine ⟨.of k S, CommAlgCat.ofHom f, hf, I ⊔ J, fun C ψ ↦ ?_⟩
  rw [loopGrassmannianMapValue_def] at hg
  rw [hg, loopGrassmannian_map_loopGrassmannianClass]
  refine loopGrassmannianClass_mem_representationBound_iff.trans ?_
  have hker (K : Ideal S) := (mem_closedSubfunctor_iff (I := K) ψ).symm.trans
    (mem_closedSubfunctor_iff_le_ker ψ)
  rw [← map_inv, hI, hJ, hker, hker, hker, sup_le_iff]

/-- The bounds given by a projective representation are stable under positive loops. -/
@[simp]
theorem positiveLoopPerm_mem_representationBound_iff [Module.Projective k V]
    {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (p : WithConv (H →ₐ[k] A.unop.unop⟦X⟧))
    {z : (loopGrassmannian k H).obj.obj A} :
    positiveLoopPerm k H A p z ∈ (representationBound k H V a b).obj A ↔
      z ∈ (representationBound k H V a b).obj A := by
  have hcancel {B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (q : WithConv (H →ₐ[k] B.unop.unop⟦X⟧)) (z) :
      positiveLoopPerm k H B q⁻¹ (positiveLoopPerm k H B q z) = z := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have key (q : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) {z}
      (hz : z ∈ (representationBound k H V a b).obj A) :
      positiveLoopPerm k H A q z ∈ (representationBound k H V a b).obj A := by
    refine mem_representationBound_obj_iff.mpr fun B f g hg ↦ ?_
    let q' := AlgHom.mapValue (PowerSeries.mapAlgHom f.hom) q
    have := mem_representationBound_obj_iff.mp hz B f
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) q'⁻¹ * g) <| by
      rw [← positiveLoopPerm_loopGrassmannianClass, ← hg, loopGrassmannian_map_positiveLoopPerm]
      exact (hcancel (B := op (op B)) q' _).symm
    rw [mul_inv_rev, map_inv, inv_inv] at this
    rwa [mul_mapValue_ofPowerSeriesAlg_mem_representationBoundedLoops_iff, ← map_inv,
      mapValue_ofPowerSeriesAlg_mul_mem_representationBoundedLoops_iff] at this
  refine ⟨fun h ↦ ?_, key p⟩
  have := key p⁻¹ h
  rwa [hcancel] at this

/-- The orbit of a loop `x` over the base ring under positive loops satisfies the bounds exactly
when `x` has the bound `a` and `x⁻¹` has the bound `b`. -/
theorem positiveLoopOrbit_le_representationBound_iff [Module.Projective k V]
    {x : WithConv (H →ₐ[k] k⸨X⸩)} :
    positiveLoopOrbit x ≤ representationBound k H V a b ↔
      x ∈ representationBoundedLoops k H V k a ∧ x⁻¹ ∈ representationBoundedLoops k H V k b := by
  rw [positiveLoopOrbit_le_iff (isSheaf_representationBound k H V a b),
    ← loopGrassmannianClass_mem_representationBound_iff]
  simp_rw [positiveLoopPerm_mem_representationBound_iff]
  refine ⟨fun h ↦ ?_, fun h A _ ↦ ?_⟩
  · simpa only [constPt_self] using h (op (op (.of k k))) 1
  · rw [constPt_def]
    exact (representationBound k H V a b).map _ h

/-- **The bounds for the orbit of `t^ψ`.** The orbit of the loop `t^ψ` of a cocharacter under
positive loops satisfies the bounds given by a projective representation `V` exactly when
`a ≤ ⟨x, ψ⟩ ≤ -b` for all weights `x` of `V`. -/
theorem positiveLoopOrbit_loopPoint_le_representationBound_iff [Module.Projective k V]
    {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ} :
    positiveLoopOrbit (loopPoint k (π.cocharacter ψ)) ≤ representationBound k H V a b ↔
      ∀ x, DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥ →
        a ≤ DiagonalizableGroup.pairing x ψ ∧ DiagonalizableGroup.pairing x ψ ≤ -b := by
  have hinv : (loopPoint k (π.cocharacter ψ))⁻¹ = loopPoint k (π.cocharacter ψ⁻¹) := by
    simpa only [BialgHom.cocharacterLoopHom_apply] using
      (map_inv (BialgHom.cocharacterLoopHom k π) ψ).symm
  rw [positiveLoopOrbit_le_representationBound_iff, hinv,
    loopPoint_mem_representationBoundedLoops_iff, loopPoint_mem_representationBoundedLoops_iff,
    ← forall₂_and]
  simp_rw [DiagonalizableGroup.pairing_inv_right, le_neg (a := b)]

end

end TauCeti.HopfAlgebra
