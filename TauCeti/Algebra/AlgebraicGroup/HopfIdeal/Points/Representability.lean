/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# A pointwise criterion for an ideal to be a Hopf ideal

If the points annihilating an ideal form a subgroup over every value algebra, then that
ideal is a Hopf ideal. Multiplication can be tested on the two universal quotient-valued
points over the tensor square of the quotient. Inversion can be tested on the universal
quotient-valued point, and the identity detects the counit condition.

This criterion turns equations representing a subgroup functor into a closed subgroup
scheme without separately calculating the comultiplication of each equation.

The criterion also applies to a parametrized family of points. If the specializations of a
surjective algebra map `p : H → P` form a subgroup over every value algebra, then `ker p` is a Hopf
ideal (`AlgHom.kerOfPointsSubgroup`). It is determined by that subgroup of points and not by the
parametrization (`TauCeti.HopfIdeal.toIdeal_eq_ker_of_forall_mem_iff`).

The comultiplication condition alone can also be tested on a single pair of points, for the kernel
of an algebra map `p : H → A`: if `A ⊗ A` embeds in an algebra `C` by `ι₁ ⊗ ι₂`, and `A` and
`H ⧸ ker p` are flat, then `Δ x ∈ ker p ⊗ H + H ⊗ ker p` as soon as the convolution product of
`ι₁ ∘ p` and `ι₂ ∘ p` kills `x` (`TauCeti.HopfIdeal.comul_mem_of_convMul_comp_eq_zero`). When `p`
is evaluation at a generic point, the product of two independent copies of it is the test.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H]

section HopfAlgebra

variable [HopfAlgebra R H]

/-- An ideal cutting out subgroups over every value algebra is a Hopf ideal. The subgroup
family need not be given separate naturality data: its equations already imply naturality. -/
noncomputable def ofIdealOfPointsSubgroup (I : Ideal H)
    (S : ∀ A : CommAlgCat.{v} R, Subgroup (WithConv (H →ₐ[R] A)))
    (hS : ∀ (A : CommAlgCat.{v} R) (g : WithConv (H →ₐ[R] A)),
      g ∈ S A ↔ I ≤ RingHom.ker (g.ofConv : H →+* A)) : HopfIdeal R H := by
  let Q := H ⧸ I
  let q : H →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  have hqker : RingHom.ker (q : H →+* Q) = I := Ideal.Quotient.mkₐ_ker R I
  have hq : I ≤ RingHom.ker (q : H →+* Q) := hqker.symm.le
  have hcomul {x : H} (hx : x ∈ I) :
      Coalgebra.comul (R := R) x ∈ Ideal.leftTensorIdeal R H I ⊔
        Ideal.rightTensorIdeal R H I := by
    let A := CommAlgCat.of R (Q ⊗[R] Q)
    let g : WithConv (H →ₐ[R] A) :=
      toConv ((Algebra.TensorProduct.includeLeft : Q →ₐ[R] Q ⊗[R] Q).comp q)
    let h : WithConv (H →ₐ[R] A) :=
      toConv ((Algebra.TensorProduct.includeRight : Q →ₐ[R] Q ⊗[R] Q).comp q)
    have hg : g ∈ S A := (hS A g).mpr fun y hy ↦ by
      simp only [g, RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply]
      rw [show q y = 0 from RingHom.mem_ker.mp (hq hy), map_zero]
    have hh : h ∈ S A := (hS A h).mpr fun y hy ↦ by
      simp only [h, RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply]
      rw [show q y = 0 from RingHom.mem_ker.mp (hq hy), map_zero]
    have hzero : (g * h).ofConv x = 0 :=
      RingHom.mem_ker.mp ((hS A (g * h)).mp ((S A).mul_mem hg hh) hx)
    have hmap := AlgHom.toConv_comp_convMul_toConv_comp_apply
      (Algebra.TensorProduct.includeLeft : Q →ₐ[R] Q ⊗[R] Q) q
      Algebra.TensorProduct.includeRight q x
    rw [Algebra.TensorProduct.lift_includeLeft_includeRight, AlgHom.id_apply] at hmap
    have hker := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
      (Ideal.Quotient.mkₐ_surjective R I) (Ideal.Quotient.mkₐ_surjective R I)
    rw [hqker] at hker
    rw [← hker]
    exact RingHom.mem_ker.mpr (hmap.symm.trans hzero)
  have hcounit {x : H} (hx : x ∈ I) : Coalgebra.counit (R := R) x = 0 := by
    have hz := RingHom.mem_ker.mp ((hS (CommAlgCat.of R H) 1).mp
      ((S (CommAlgCat.of R H)).one_mem) hx)
    have hc := congrArg (Bialgebra.counitAlgHom R H) hz
    simpa only [RingHom.coe_coe, AlgHom.convOne_apply, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, map_zero] using hc
  have hantipode {x : H} (hx : x ∈ I) : HopfAlgebra.antipode R x ∈ I := by
    have hg : toConv q ∈ S (CommAlgCat.of R Q) :=
      (hS _ _).mpr hq
    have hz := RingHom.mem_ker.mp ((hS _ _).mp ((S _).inv_mem hg) hx)
    rw [RingHom.coe_coe, WithConv.algHom_inv_apply] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  exact ofIdeal I (fun _ hx ↦ hcomul hx) (fun _ hx ↦ hcounit hx)
    (fun _ hx ↦ hantipode hx)

/-- The pointwise construction leaves the defining ideal unchanged. -/
@[simp]
theorem ofIdealOfPointsSubgroup_toIdeal (I : Ideal H) (S hS) :
    (ofIdealOfPointsSubgroup (R := R) I S hS).toIdeal = I := (rfl)

/-- The pointwise construction has the same elements as the defining ideal. -/
@[simp]
theorem mem_ofIdealOfPointsSubgroup_iff {I : Ideal H} {S hS} {x : H} :
    x ∈ ofIdealOfPointsSubgroup (R := R) I S hS ↔ x ∈ I := by
  rw [← mem_toIdeal, ofIdealOfPointsSubgroup_toIdeal]

/-- **The scheme-theoretic image of a point family is a closed subgroup.** Let `p : H →ₐ[R] P` be
an algebra map such that, over every value algebra `A`, the specializations `f ∘ p` of `p` along
algebra maps `f : P → A` form a subgroup `S A` of the points. If `p` is surjective, then its kernel
is a Hopf ideal. -/
noncomputable def _root_.AlgHom.kerOfPointsSubgroup {P : Type*} [CommRing P] [Algebra R P]
    (p : H →ₐ[R] P) (hp : Function.Surjective p)
    (S : ∀ A : CommAlgCat.{v} R, Subgroup (WithConv (H →ₐ[R] A)))
    (hS : ∀ (A : CommAlgCat.{v} R) (g : WithConv (H →ₐ[R] A)),
      g ∈ S A ↔ ∃ f : P →ₐ[R] A, f.comp p = g.ofConv) : HopfIdeal R H :=
  ofIdealOfPointsSubgroup (RingHom.ker (p : H →+* P)) S fun A g ↦ (hS A g).trans
    (Set.ext_iff.mp (AlgHom.range_comp_right_of_surjective p hp) g.ofConv)

/-- The Hopf ideal of a surjective point family is the kernel of the family. -/
@[simp]
theorem _root_.AlgHom.kerOfPointsSubgroup_toIdeal {P : Type*} [CommRing P] [Algebra R P]
    (p : H →ₐ[R] P) (hp : Function.Surjective p) (S hS) :
    (p.kerOfPointsSubgroup hp S hS).toIdeal = RingHom.ker (p : H →+* P) :=
  ofIdealOfPointsSubgroup_toIdeal _ _ _

/-- A function lies in the Hopf ideal of a surjective point family exactly when the family kills
it. -/
@[simp]
theorem _root_.AlgHom.mem_kerOfPointsSubgroup_iff {P : Type*} [CommRing P] [Algebra R P]
    (p : H →ₐ[R] P) (hp : Function.Surjective p) (S hS) {x : H} :
    x ∈ p.kerOfPointsSubgroup hp S hS ↔ p x = 0 := by
  rw [← mem_toIdeal, AlgHom.kerOfPointsSubgroup_toIdeal, RingHom.mem_ker, AlgHom.coe_toRingHom]

/-- The points of the Hopf ideal of a surjective point family are the specializations of the family,
over value algebras in every universe. -/
-- Rewrite first: plain `simp` unfolds the membership before this lemma can apply.
@[simp↓]
theorem _root_.AlgHom.mem_quotientPointsSubgroup_kerOfPointsSubgroup_iff
    {H : _root_.CommHopfAlgCat.{v} R} {P : Type*} [CommRing P] [Algebra R P] (p : H →ₐ[R] P)
    (hp : Function.Surjective p) (S hS) (A : CommAlgCat.{w} R) (g : WithConv (H →ₐ[R] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H (p.kerOfPointsSubgroup hp S hS) A ↔
      ∃ f : P →ₐ[R] A, f.comp p = g.ofConv := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    AlgHom.kerOfPointsSubgroup_toIdeal]
  exact (Set.ext_iff.mp (AlgHom.range_comp_right_of_surjective p hp) g.ofConv).symm

/-- If the points of the closed subgroup cut out by a Hopf ideal `I` are, over every value algebra,
the specializations of one algebra map `p`, then `I` is the kernel of `p`. So any two such maps have
the same kernel. -/
theorem toIdeal_eq_ker_of_forall_mem_iff {H : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H)
    {P : Type v} [CommRing P] [Algebra R P] (p : H →ₐ[R] P)
    (h : ∀ (A : CommAlgCat.{v} R) (g : WithConv (H →ₐ[R] A)),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
        ∃ f : P →ₐ[R] A, f.comp p = g.ofConv) :
    I.toIdeal = RingHom.ker (p : H →+* P) := by
  apply le_antisymm
  · exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker H I
      (CommAlgCat.of R P) (toConv p)).mp ((h (.of R P) (toConv p)).mpr ⟨AlgHom.id R P, p.id_comp⟩)
  · obtain ⟨f, hf⟩ := (h (.of R _) (H.universalPoint I)).mp
      (H.universalPoint_mem_quotientPointsSubgroup I)
    intro x hx
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hx
    rw [mem_toIdeal, ← H.universalPoint_apply_eq_zero_iff I, ← hf, AlgHom.comp_apply, hx, map_zero]

end HopfAlgebra

section Bialgebra

variable [Bialgebra R H]

/-- **The comultiplication condition tested on two independent points.** Let `p : H → A` be an
algebra map with `A` and `H ⧸ ker p` flat, and let `ι₁, ι₂ : A → C` be algebra maps whose joint
map `A ⊗ A → C` is injective. If the convolution product of the points `ι₁ ∘ p` and `ι₂ ∘ p`
vanishes at `x`, then `Δ x ∈ ker p ⊗ H + H ⊗ ker p`. -/
theorem comul_mem_of_convMul_comp_eq_zero {A : Type*} [CommRing A] [Algebra R A] {C : Type*}
    [CommRing C] [Algebra R C] (p : H →ₐ[R] A) (ι₁ ι₂ : A →ₐ[R] C) [Module.Flat R A]
    [Module.Flat R (H ⧸ RingHom.ker (p : H →+* A))]
    (hinj : Function.Injective (Algebra.TensorProduct.lift ι₁ ι₂ fun _ _ => .all _ _))
    {x : H} (hx : (toConv (ι₁.comp p) * toConv (ι₂.comp p)) x = 0) :
    Coalgebra.comul (R := R) x ∈
      Ideal.leftTensorIdeal R H (RingHom.ker (p : H →+* A)) ⊔
        Ideal.rightTensorIdeal R H (RingHom.ker (p : H →+* A)) := by
  have hmem : Coalgebra.comul (R := R) x ∈
      RingHom.ker (Algebra.TensorProduct.map p p : H ⊗[R] H →+* A ⊗[R] A) := by
    refine RingHom.mem_ker.mpr (hinj ?_)
    rw [AlgHom.coe_toRingHom, map_zero, ← AlgHom.toConv_comp_convMul_toConv_comp_apply]
    exact hx
  simpa only [Algebra.TensorProduct.map_ker_of_flat_flat, Ideal.leftTensorIdeal_def,
    Ideal.rightTensorIdeal_def, AlgHom.toRingHom_eq_coe] using hmem

end Bialgebra

end TauCeti.HopfIdeal
