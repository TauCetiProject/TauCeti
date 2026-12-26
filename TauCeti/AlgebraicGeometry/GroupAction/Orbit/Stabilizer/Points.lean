/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Stabilizer
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Rational points of stabilizers

Let a group scheme `G` locally of finite type over an algebraically closed field act on `X` and on
`Y`, and let `x` and `y` be rational points of `X` and `Y`. The underlying set of the stabilizer of
`x` is a closed subset of `G`, and its rational points determine it. So if each rational point of
`G` that fixes `x` also fixes `y`, then this closed subset for `x` lies in the one for `y`. The
points `x` and `y` can lie on different schemes, and no equivariant morphism between these schemes
is necessary.

The stabilizer is not assumed to be reduced: only its underlying closed subset is used.

## Main declarations

* `TauCeti.SchemeAction.left_apply_mem_range_orbitFiber_incl_iff`: a rational point `g` of `G` lies
  in the orbit fibre of `x` over `y` exactly when `g • x = y`. For `y = x`, it lies in the
  stabilizer of `x` exactly when it fixes `x`.
* `TauCeti.SchemeAction.range_stabilizer_incl_subset_iff`: inclusions of the underlying closed
  subsets of stabilizers are tested on rational points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 1, §1.e and Chapter 7, §7.a.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Topology

namespace TauCeti.SchemeAction

universe u

section Field

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [MonObj G]
  [ModObj G X]

/-- A rational point `g` of `G` lies in the orbit fibre of `x` over the rational point `y` exactly
when `g • x = y`. -/
theorem left_apply_mem_range_orbitFiber_incl_iff (x y : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (a : (𝟙_ (Over (Spec (.of k)))).left) :
    g.left a ∈ Set.range (orbitFiber.incl G x y).left ↔ g • x = y := by
  rw [range_orbitFiber_incl, Set.mem_preimage, ← Scheme.Hom.comp_apply, left_comp_orbitMap_left]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨a, by rw [h]⟩⟩
  -- The unit object is the spectrum of the field `k`, so it has only one point.
  obtain rfl : b = a := Subsingleton.elim (α := Spec (.of k)) _ _
  exact (TauCeti.AlgebraicGeometry.left_apply_eq_iff_eq _ _ _).mp hb.symm

end Field

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] (G : Over (Spec (.of k)))
  {X Y : Over (Spec (.of k))} [GrpObj G] [ModObj G X] [ModObj G Y] [LocallyOfFiniteType G.hom]

/-- The underlying closed subset of the stabilizer of `x` lies in that of the stabilizer of `y`
exactly when each rational point of `G` that fixes `x` also fixes `y`. The two
points can lie on different schemes. -/
theorem range_stabilizer_incl_subset_iff (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    Set.range (stabilizer.incl G x).left ⊆ Set.range (stabilizer.incl G y).left ↔
      ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = x → g • y = y := by
  refine ⟨fun h g hg ↦ (left_apply_mem_range_orbitFiber_incl_iff G y y g
    (IsLocalRing.closedPoint k)).mp
      (h ((left_apply_mem_range_orbitFiber_incl_iff G x x g _).mpr hg)),
    fun h ↦ ?_⟩
  refine ((stabilizer.incl G x).left.range_subset_range_iff_forall_rationalPoint G.hom
    (stabilizer.incl G y).left).mpr fun p hp hx ↦ ?_
  rw [Scheme.Hom.exists_comp_eq_iff_mem_range] at hx ⊢
  let g : 𝟙_ (Over (Spec (.of k))) ⟶ G := Over.homMk p hp
  exact (left_apply_mem_range_orbitFiber_incl_iff G y y g _).mpr
    (h g ((left_apply_mem_range_orbitFiber_incl_iff G x x g _).mp hx))

end AlgClosed

end TauCeti.SchemeAction
