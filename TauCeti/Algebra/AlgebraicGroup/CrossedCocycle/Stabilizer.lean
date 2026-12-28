/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Finitely many values with the stabilizer of a crossed cocycle

Let `H` be a commutative Hopf algebra of finite type over a Noetherian ring `k`. Let a monoid `Q`
act on the functor of points of `Spec H`, and let `c` be a crossed cocycle of a monoid `Γ` with
values in the points over `k`, for the action through a homomorphism `Γ →* Q`. The points over `k`
act on the crossed cocycles by gauge transformations. This file shows that finitely many values of
`c` decide whether a gauge transformation fixes `c`.

The coordinates of the gauge transform of `c` by the universal point of `Spec H` are elements of
`H`. A point `g` fixes `c` if and only if `g` and `1` agree on these elements. Since `H` is of
finite type over a Noetherian ring, finitely many of them are sufficient.

## Main results

* `TauCeti.CrossedCocycle.exists_fin_forall_smul_eq`: there is a tuple of elements of `Γ` such that
  a gauge transformation that fixes the values of `c` at this tuple fixes `c`.
-/

public section

open CategoryTheory WithConv

universe u v w

namespace TauCeti.CrossedCocycle

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Monoid Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}

include hφ in
/-- **Finitely many values have the stabilizer of the crossed cocycle.** Let `H` be of finite type
over a Noetherian ring `k`. There is a tuple `δ` of elements of `Γ` such that each gauge
transformation that fixes the values of `c` at `δ` fixes `c`. Here `Γ` can be any monoid. -/
theorem exists_fin_forall_smul_eq {Γ : Type w} [Monoid Γ] {q : Γ →* Q}
    (c : CrossedCocycle ((φ (.of k k)).comp q)) :
    ∃ (n : ℕ) (δ : Fin n → Γ), ∀ g : 𝐏[k, H].obj (.of k k),
      (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c := by
  classical
  -- The coordinates of a crossed cocycle `d` with values in the `R`-points.
  let F {R : CommAlgCat.{u} k} (d : CrossedCocycle ((φ R).comp q)) (x : Γ × H) : R :=
    WithConv.ofConv (A := H →ₐ[k] R) (d x.1) x.2
  -- The gauge transform `u • c'` of `c` by the universal point of `Spec H`.
  let j : CommAlgCat.of k k ⟶ .of k H := CommAlgCat.ofHom (Algebra.ofId k H)
  let u : 𝐏[k, H].obj (.of k H) := toConv (AlgHom.id k H)
  let c' : CrossedCocycle ((φ (.of k H)).comp q) :=
    c.map (𝐏[k, H].map j).hom fun γ n ↦ hφ j (q γ) n
  -- The values of its coordinates at a point `g` are the coordinates of `g • c`.
  have key (g : 𝐏[k, H].obj (.of k k)) (x : Γ × H) :
      WithConv.ofConv (A := H →ₐ[k] k) g (F (u • c') x) = F (g • c) x := by
    let p : CommAlgCat.of k H ⟶ .of k k := CommAlgCat.ofHom (WithConv.ofConv (A := H →ₐ[k] k) g)
    have hu : 𝐏[k, H].map p u = g :=
      (HopfAlgebra.mapPoints_toConv p (AlgHom.id k H)).trans (WithConv.ext (AlgHom.comp_id _))
    have hc : c'.map (𝐏[k, H].map p).hom (fun γ n ↦ hφ p (q γ) n) = c := by
      have hjp : j ≫ p = 𝟙 _ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
      refine CrossedCocycle.ext fun γ ↦ ?_
      simpa [c'] using congrArg (fun f ↦ (𝐏[k, H].map f).hom (c γ)) hjp
    have hp : (u • c').map (𝐏[k, H].map p).hom (fun γ n ↦ hφ p (q γ) n) = g • c :=
      (CrossedCocycle.map_smul _ _ u c').trans (congrArg₂ (· • ·) hu hc)
    refine .trans ?_ (congrArg (F · x) hp)
    exact congrArg (fun y ↦ WithConv.ofConv (A := H →ₐ[k] k) y x.2) <|
      (HopfAlgebra.mapPoints_apply p ((u • c') x.1)).symm.trans
        (CrossedCocycle.map_apply _ _ (u • c') x.1).symm
  obtain ⟨s, hs, h⟩ := Set.exists_finset_subset_forall_eqOn (R := k) (Set.range (F (u • c')))
  obtain ⟨t, rfl⟩ := Finset.subset_range_iff.1 hs
  refine ⟨t.card, fun i ↦ (t.equivFin.symm i).val.1, fun g hg ↦ CrossedCocycle.ext fun γ ↦ ?_⟩
  -- The points `g` and `1` agree on the coordinates in `t`, so they agree on all coordinates.
  have key₁ (x : Γ × H) :
      WithConv.ofConv (A := H →ₐ[k] k) (1 : 𝐏[k, H].obj (.of k k)) (F (u • c') x) = F c x :=
    (key 1 x).trans (congrArg (F · x) (one_smul _ c))
  refine WithConv.ext (AlgHom.ext fun a ↦ ?_)
  refine (key g (γ, a)).symm.trans <| (h _ _ (fun y hy ↦ ?_) ⟨(γ, a), rfl⟩).trans (key₁ (γ, a))
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  have hgx : (g • c) x.1 = c x.1 := by simpa using hg (t.equivFin ⟨x, hx⟩)
  exact (key g x).trans <|
    (congrArg (fun y ↦ WithConv.ofConv (A := H →ₐ[k] k) y x.2) hgx).trans (key₁ x).symm

end TauCeti.CrossedCocycle
