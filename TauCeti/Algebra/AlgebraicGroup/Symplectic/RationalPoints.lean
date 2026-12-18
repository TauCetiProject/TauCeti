/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Rational points of the symplectic group over an infinite field

A closed subgroup containing every rational point contains every geometric
root subgroup, by polynomial interpolation on each root line. The root
subgroups generate the geometric points and the symplectic group is smooth,
so the original subgroup is the whole symplectic group.
-/

public section

open Function WithConv

namespace TauCeti.Symplectic

universe u v

variable {k : Type u} [Field k] {m : ℕ}

private theorem mapValue_rootParameter (root : GLSymplecticFin.RootSubgroupIndex m)
    {A : Type v} [CommRing A] [Algebra k A] (c : A) :
    AlgHom.mapValue (H := coordinateHopfAlgebra k m) (Polynomial.aeval c)
      (rootSubgroupPoints root ((AdditiveGroup.gaPointsMulEquiv (R := k)).symm
        (Multiplicative.ofAdd Polynomial.X))) =
    (pointsMulEquiv k m (A := A)).symm (root.hom (Multiplicative.ofAdd c)) := by
  rw [mapValue_rootSubgroupPoints, AdditiveGroup.mapValue_gaPointsMulEquiv_symm_apply]
  apply (pointsMulEquiv k m (A := A)).injective
  rw [pointsMulEquiv_rootSubgroupPoints, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    toAdd_ofAdd, Polynomial.aeval_X]

variable [Infinite k]

private theorem eval_root_eq_zero (root : GLSymplecticFin.RootSubgroupIndex m)
    {K : Type v} [Field K] [Algebra k K] (c : Multiplicative K)
    {x : coordinateHopfAlgebra k m}
    (hx : ∀ p : WithConv (coordinateHopfAlgebra k m →ₐ[k] k), p.ofConv x = 0) :
    ((pointsMulEquiv k m (A := K)).symm (root.hom c)).ofConv x = 0 := by
  let p := rootSubgroupPoints root ((AdditiveGroup.gaPointsMulEquiv (R := k)).symm
    (Multiplicative.ofAdd (Polynomial.X : Polynomial k)))
  have hp : p.ofConv x = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro a
    have ha := hx (AlgHom.mapValue (H := coordinateHopfAlgebra k m) (Polynomial.aeval a) p)
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] at ha
    exact ha
  have he := mapValue_rootParameter (k := k) root c.toAdd
  rw [ofAdd_toAdd] at he
  rw [← he, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact (congrArg (Polynomial.aeval c.toAdd) hp).trans (map_zero _)

/-- Rational points of the symplectic group are schematically dense over any infinite field. -/
theorem vanishingIdeal_top (k : Type u) [Field k] [Infinite k] (m : ℕ) :
    HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (coordinateHopfAlgebra k m →ₐ[k] k))) = ⊥ := by
  let K := AlgebraicClosure k
  let H := coordinateHopfAlgebra k m
  let I := HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k)))
  let S := CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K)
  let e := pointsMulEquiv k m (A := K)
  have ht : S = ⊤ := by
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [Subgroup.map_top_of_surjective _ e.surjective]
    apply GLSymplecticFin.eq_top_of_root_subgroups
    intro root c
    rw [Subgroup.mem_map_equiv, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    apply eval_root_eq_zero
    exact fun p ↦ (HopfIdeal.mem_vanishingIdeal _ x).mp hx ⟨p, Subgroup.mem_top _⟩
  let _ : IsReduced H := isReduced_of_smooth k H
  apply le_bot_iff.mp
  intro x hx
  apply HopfIdeal.mem_bot.mpr
  apply eq_of_forall_algHom_apply_eq (k := k) (K := K)
  intro f
  have hf : toConv f ∈ S := ht.symm ▸ Subgroup.mem_top _
  exact ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ _).mp hf x hx).trans
    (map_zero f).symm

/-- A homomorphism to a symplectic group surjective on rational points over
an infinite field is dominant. The source can be any affine group scheme. -/
theorem injective_of_surjective_rational_points
    {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
    (f : coordinateHopfAlgebra k m →ₐc[k] H) (hf : Surjective (BialgHom.mapDomain (A := k) f)) :
    Injective f := by
  intro x y he
  apply sub_eq_zero.mp
  apply (HopfIdeal.mem_bot (R := k)).mp
  rw [← vanishingIdeal_top k m, HopfIdeal.mem_vanishingIdeal]
  intro p
  obtain ⟨q, hq⟩ := hf p.val
  rw [← hq, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, map_sub]
  exact (congrArg q.ofConv (sub_eq_zero.mpr he)).trans (map_zero _)

/-- For a source of finite type, surjectivity on rational points implies
surjectivity on points over any algebraically closed extension. -/
theorem surjective_geometric_points_of_surjective_rational_points
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    (f : coordinateHopfAlgebra k m →ₐc[k] H) (hf : Surjective (BialgHom.mapDomain (A := k) f))
    (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K] :
    Surjective (BialgHom.mapDomain (A := K) f) :=
  CommHopfAlgCat.mapDomain_surjective_of_injective K (_root_.CommHopfAlgCat.ofHom f)
    (injective_of_surjective_rational_points f hf)

end TauCeti.Symplectic
