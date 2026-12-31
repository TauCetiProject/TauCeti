/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.RingTheory.Flat.LocalCriterion

/-!
# Homomorphisms determined on flat subgroups that are dense in the geometric fibres

Let `G` be a flat affine group over a Noetherian ring `R`, and let `D → G` and `Kᵢ → G` be
homomorphisms from flat affine groups. Suppose that for every algebraically closed field `E` over
`R` the subgroup of `G(E)` that `D(E)` and all `Kᵢ(E)` generate is Zariski dense in `G_E`. This file
proves that a homomorphism from `G_S` to an affine monoid over `S` is determined by its restrictions
to `D_S` and `(Kᵢ)_S`, for every commutative `R`-algebra `S`. The algebra `S` need not be flat over
`R`, reduced or Noetherian.

As in `TauCeti.HopfIdeal.vanishingIdeal_eq_bot_iff`, a subgroup of `G(E)` is Zariski dense in `G_E`
if its vanishing ideal is zero, that is, if a function on `G_E` which vanishes at all its points is
zero. If `G_E` is not reduced, this is stronger than density in the underlying topological space,
which does not suffice here.

If `G` is smooth and `S` is reduced, then homomorphisms from `G_S` are determined on geometric
fibres. In general they are not: over the dual numbers of a field there are automorphisms of
`G_S` different from the identity that reduce to it. The proof uses flatness instead. The
product of points of `D` and of the `Kᵢ` with values in flat `R`-algebras is a point `g` of `G` with
values in a flat `R`-algebra `A`, by taking tensor products of the algebras. Two homomorphisms `f₁`,
`f₂` that agree on `D_S` and `(Kᵢ)_S` agree at all these points, over `S ⊗ A`. The points `g`, as
maps `H → A` of flat `R`-modules, are jointly injective on every fibre, because every point of the
dense subgroup of `G(E)` is a specialization of one of them. By
`Module.Flat.eq_zero_of_forall_lTensor_residueField` they are then jointly injective after tensoring
with `S`, so `f₁ = f₂`.

Homomorphisms are written contravariantly on coordinate rings.

## Main results

* `TauCeti.HopfIdeal.bialgHom_ext_baseChange_of_vanishingIdeal_eq_bot`: homomorphisms from `G_S` are
  determined on flat groups which generate a subgroup with vanishing ideal zero in every geometric
  fibre.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* IV₃, §11.10 (schematically
  dominant families of morphisms and their behaviour under base change).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Section 4.1 (the use of
  schematic density for homomorphisms from split groups).
-/

public section

open WithConv
open scoped TensorProduct

universe u v

namespace TauCeti.HopfIdeal

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

section Points

variable {S B : Type*} [CommRing S] [Algebra R S] [Semiring B] [Bialgebra S B]
  {f g : B →ₐc[S] S ⊗[R] H}

variable (f g) in
/-- The points of `G` with values in `A` at which `f` and `g` agree, over `S ⊗ A`. -/
private noncomputable def eqPoints (A : Type*) [CommRing A] [Algebra R A] :
    Subgroup (WithConv (H →ₐ[R] A)) :=
  MonoidHom.eqLocus (f.mapDomain.comp (AlgHom.pointsLTensor S))
    (g.mapDomain.comp (AlgHom.pointsLTensor S))

private theorem mem_eqPoints_iff {A : Type*} [CommRing A] [Algebra R A]
    {γ : WithConv (H →ₐ[R] A)} : γ ∈ eqPoints f g A ↔
      f.mapDomain (AlgHom.pointsLTensor S γ) = g.mapDomain (AlgHom.pointsLTensor S γ) :=
  .rfl

/-- If `f` and `g` agree at a point, then they agree at its images under maps of algebras. -/
private theorem mapValue_mem_eqPoints {A A' : Type*} [CommRing A] [Algebra R A] [CommRing A']
    [Algebra R A'] (φ : A →ₐ[R] A') {γ : WithConv (H →ₐ[R] A)} (h : γ ∈ eqPoints f g A) :
    AlgHom.mapValue φ γ ∈ eqPoints f g A' := by
  rw [mem_eqPoints_iff] at h ⊢
  rw [AlgHom.pointsLTensor_mapValue, BialgHom.mapDomain_mapValue_apply,
    BialgHom.mapDomain_mapValue_apply, h]

/-- If `f` and `g` agree on the group `Spec K` over `S`, then they agree at the images in `G` of all
points of `Spec K`. -/
private theorem mapDomain_mem_eqPoints {K : Type*} [CommRing K] [HopfAlgebra R K] {x : H →ₐc[R] K}
    (h : (Bialgebra.TensorProduct.map (.id S S) x).comp f =
      (Bialgebra.TensorProduct.map (.id S S) x).comp g) {A : Type*} [CommRing A] [Algebra R A]
    (t : WithConv (K →ₐ[R] A)) : x.mapDomain t ∈ eqPoints f g A := by
  rw [mem_eqPoints_iff, ← BialgHom.mapDomain_pointsLTensor, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, h, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

variable (f g) in
/-- The points of `G` with values in `E` that are specializations of a point with values in a flat
`R`-algebra at which `f` and `g` agree. They form a subgroup, since a tensor product of flat
algebras is flat. -/
private noncomputable def liftablePoints (E : Type*) [CommRing E] [Algebra R E] :
    Subgroup (WithConv (H →ₐ[R] E)) where
  carrier := {γ | ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (_ : Module.Flat R A)
    (δ : WithConv (H →ₐ[R] A)) (ε : A →ₐ[R] E), δ ∈ eqPoints f g A ∧ AlgHom.mapValue ε δ = γ}
  one_mem' := ⟨R, inferInstance, inferInstance, inferInstance, 1, Algebra.ofId R E, one_mem _,
    map_one _⟩
  inv_mem' := by
    rintro _ ⟨A, _, _, _, δ, ε, h, rfl⟩
    exact ⟨A, _, _, ‹_›, δ⁻¹, ε, inv_mem h, map_inv _ _⟩
  mul_mem' := by
    rintro _ _ ⟨A, _, _, _, δ, ε, h, rfl⟩ ⟨A', _, _, _, δ', ε', h', rfl⟩
    refine ⟨A ⊗[R] A', _, _, inferInstance,
      AlgHom.mapValue Algebra.TensorProduct.includeLeft δ *
        AlgHom.mapValue Algebra.TensorProduct.includeRight δ',
      Algebra.TensorProduct.productMap ε ε',
      mul_mem (mapValue_mem_eqPoints _ h) (mapValue_mem_eqPoints _ h'), ?_⟩
    rw [map_mul, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
      Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

/-- If `f` and `g` agree on a flat group `Spec K` over `S`, then the images in `G` of its points are
specializations of the image of its universal point, which has values in `K`. -/
private theorem range_mapDomain_le_liftablePoints {K : Type u} [CommRing K] [HopfAlgebra R K]
    [Module.Flat R K] {x : H →ₐc[R] K}
    (h : (Bialgebra.TensorProduct.map (.id S S) x).comp f =
      (Bialgebra.TensorProduct.map (.id S S) x).comp g) (E : Type*) [CommRing E] [Algebra R E] :
    (x.mapDomain (A := E)).range ≤ liftablePoints f g E := by
  rintro _ ⟨t, rfl⟩
  refine ⟨K, _, _, ‹_›, x.mapDomain (toConv (.id R K)), t.ofConv, mapDomain_mem_eqPoints h _, ?_⟩
  rw [← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
    toConv_ofConv]

/-- If the specializations of flat points at which `f` and `g` agree are dense in every geometric
fibre, then `f = g`. -/
private theorem eq_of_vanishingIdeal_map_liftablePoints_eq_bot [IsNoetherianRing R]
    [Module.Flat R H]
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      vanishingIdeal ((liftablePoints f g E).map
        (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥) : f = g := by
  -- The points with values in flat algebras at which `f` and `g` agree.
  let J := {j : Σ A : CommAlgCat.{u} R, WithConv (H →ₐ[R] A) //
    Module.Flat R j.1 ∧ j.2 ∈ eqPoints f g j.1}
  have (j : J) : Module.Flat R j.val.1 := j.property.1
  ext b
  refine sub_eq_zero.mp (Module.Flat.eq_zero_of_forall_lTensor_residueField
    (fun j : J ↦ j.val.2.ofConv.toLinearMap) (fun p _ x hx ↦ ?_) fun j ↦ ?_)
  · -- An element of a fibre of `H` killed by all points of `J` vanishes on the dense subgroup.
    let E := AlgebraicClosure p.ResidueField
    let i : p.ResidueField →ₗ[R] E :=
      (IsScalarTower.toAlgHom R p.ResidueField E).toLinearMap
    have hi : Function.Injective i := (algebraMap p.ResidueField E).injective
    refine (injective_iff_map_eq_zero _).mp
      (Module.Flat.rTensor_preserves_injective_linearMap (M := H) i hi) _
      (vanishingIdeal_eq_bot_iff.mp (h E) _ ?_)
    rintro _ ⟨_, ⟨A, _, _, _, δ, ε, hδ, rfl⟩, rfl⟩
    have key (y : p.ResidueField ⊗[R] H) :
        (AlgHom.baseChangePointsMulEquiv (K := E) (AlgHom.mapValue ε δ)).ofConv
          (i.rTensor H y) =
        AlgHom.liftEquiv R p.ResidueField A E ε (δ.ofConv.toLinearMap.lTensor _ y) := by
      induction y with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul s a => simp [i, Algebra.smul_def]
    refine (key x).trans ?_
    rw [hx ⟨⟨.of R A, δ⟩, ‹_›, hδ⟩, map_zero]
  · have hb (q : B →ₐc[S] S ⊗[R] H) :
        (q.mapDomain (AlgHom.pointsLTensor S j.val.2)).ofConv b =
          j.val.2.ofConv.toLinearMap.lTensor S (q b) := by
      rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.ofConv_pointsLTensor,
        BialgHom.coe_toAlgHom]
      induction q b with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul s a => simp
    rw [map_sub, sub_eq_zero, ← hb, ← hb, mem_eqPoints_iff.mp j.property.2]

end Points

/-- **Homomorphisms are determined on flat subgroups that are dense in the geometric fibres.** Let
`G` be a flat affine group over a Noetherian ring `R`, and let `π : D → G` and `xᵢ : Kᵢ → G` be
homomorphisms from flat affine groups over `R`. Suppose that for every algebraically closed field
`E` over `R` the subgroup of `G(E)` that the images of `D(E)` and of all `Kᵢ(E)` generate is Zariski
dense in `G_E`, in the sense that its vanishing ideal is zero. Let `S` be a commutative `R`-algebra.
Two homomorphisms from `G_S` to an affine monoid over `S` are equal if they agree on `D_S` and on
all `(Kᵢ)_S`. -/
theorem bialgHom_ext_baseChange_of_vanishingIdeal_eq_bot [IsNoetherianRing R] [Module.Flat R H]
    {S B : Type*} [CommRing S] [Algebra R S] [Semiring B] [Bialgebra S B]
    {L : Type u} [CommRing L] [HopfAlgebra R L] [Module.Flat R L] {π : H →ₐc[R] L}
    {ι : Sort*} {K : ι → Type u} [∀ i, CommRing (K i)] [∀ i, HopfAlgebra R (K i)]
    [∀ i, Module.Flat R (K i)] {x : ∀ i, H →ₐc[R] K i}
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      vanishingIdeal (((π.mapDomain (A := E)).range ⊔ ⨆ i, ((x i).mapDomain (A := E)).range).map
        (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥)
    {f g : B →ₐc[S] S ⊗[R] H}
    (hπ : (Bialgebra.TensorProduct.map (.id S S) π).comp f =
      (Bialgebra.TensorProduct.map (.id S S) π).comp g)
    (hx : ∀ i, (Bialgebra.TensorProduct.map (.id S S) (x i)).comp f =
      (Bialgebra.TensorProduct.map (.id S S) (x i)).comp g) : f = g :=
  eq_of_vanishingIdeal_map_liftablePoints_eq_bot fun E _ _ _ ↦ vanishingIdeal_eq_bot_of_le (h E) <|
    Subgroup.map_mono (sup_le (range_mapDomain_le_liftablePoints hπ E)
      (iSup_le fun i ↦ range_mapDomain_le_liftablePoints (hx i) E))

end TauCeti.HopfIdeal
