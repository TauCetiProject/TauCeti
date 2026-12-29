/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic

/-!
# Points of the loop Grassmannian over an algebra

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`. The loop
Grassmannian `TauCeti.HopfAlgebra.loopGrassmannian k H` is a sheaf on the opposite category of
commutative `k`-algebras, so its sections are indexed by objects of a double opposite category, and
loops enter as elements of the values of the functor `TauCeti.HopfAlgebra.loopGroup`. For
computations with loops over a given commutative `k`-algebra `R`, for instance the dual numbers
`R[ε]`, this file gives the set `Gr_G(R)` directly, with loops as points `H → R⸨t⸩` and changes of
coefficients as algebra homomorphisms `R → S`.

## Main definitions

* `TauCeti.HopfAlgebra.LoopGrassmannianPoints k H R`: the set `Gr_G(R)`, with the action of the
  loops `H → R⸨t⸩`.
* `TauCeti.HopfAlgebra.loopGrassmannianMapValue f`: the map `Gr_G(R) → Gr_G(S)` of a homomorphism
  `f : R →ₐ[k] S`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3.
-/

public section

open CategoryTheory Opposite TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R]

/-- The set `Gr_G(R)` of points of the loop Grassmannian over a commutative `k`-algebra `R`. -/
abbrev LoopGrassmannianPoints : Type (max (u + 1) v) :=
  (loopGrassmannian k H).obj.obj (op (op (CommAlgCat.of k R)))

/-- The action of `LG(R)` on `Gr_G(R)`, for loops given as points `H → R⸨t⸩`. This is the action
`instMulActionLoopGrassmannian`, in the form in which instance search finds it for such loops. -/
instance instMulActionLoopGrassmannianPoints :
    MulAction (WithConv (H →ₐ[k] R⸨X⸩)) (LoopGrassmannianPoints k H R) :=
  -- The group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after unfolding.
  instMulActionLoopGrassmannian k H (op (op (CommAlgCat.of k R)))

variable {k H R}

/-- A loop `g` sends the class of `h` to the class of `g * h`. -/
@[simp]
theorem smul_loopGrassmannianClass (g h : WithConv (H →ₐ[k] R⸨X⸩)) :
    g • loopGrassmannianClass h = loopGrassmannianClass (g * h) := by
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact smul_loopGrassmannianProjection_app k H (op (op (CommAlgCat.of k R))) g h

/-- A loop `g` sends the base point to the class of `g`. -/
@[simp]
theorem smul_loopGrassmannianBasePoint_eq_loopGrassmannianClass (g : WithConv (H →ₐ[k] R⸨X⸩)) :
    g • loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R))) = loopGrassmannianClass g := by
  rw [← loopGrassmannianClass_one, smul_loopGrassmannianClass, mul_one]

/-- The action `positiveLoopPerm` of a positive loop `g : H → R⟦t⟧` is the action of `g`, regarded
as a loop `H → R⸨t⸩`. -/
theorem positiveLoopPerm_eq_mapValue_ofPowerSeriesAlg_smul (g : WithConv (H →ₐ[k] R⟦X⟧))
    (z : LoopGrassmannianPoints k H R) :
    positiveLoopPerm k H (op (op (CommAlgCat.of k R))) g z =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g • z := by
  rw [← positiveLoopToLoop_app_apply k H (CommAlgCat.of k R) g]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact positiveLoopPerm_apply g z

section MapValue

variable {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The map `Gr_G(R) → Gr_G(S)` of a homomorphism `f : R →ₐ[k] S` of commutative `k`-algebras. -/
def loopGrassmannianMapValue (f : R →ₐ[k] S) (z : LoopGrassmannianPoints k H R) :
    LoopGrassmannianPoints k H S :=
  (loopGrassmannian k H).obj.map (CommAlgCat.ofHom f).op.op z

/-- The map of `f` is the restriction map of the sheaf `Gr_G` along `f`. -/
theorem loopGrassmannianMapValue_def (f : R →ₐ[k] S) (z : LoopGrassmannianPoints k H R) :
    loopGrassmannianMapValue f z = (loopGrassmannian k H).obj.map (CommAlgCat.ofHom f).op.op z :=
  (rfl)

/-- The identity of `R` induces the identity. -/
@[simp]
theorem loopGrassmannianMapValue_id (z : LoopGrassmannianPoints k H R) :
    loopGrassmannianMapValue (AlgHom.id k R) z = z := by
  rw [loopGrassmannianMapValue_def, CommAlgCat.ofHom_id, op_id, op_id,
    CategoryTheory.Functor.map_id_apply]

/-- The maps of homomorphisms of `k`-algebras compose. -/
@[simp]
theorem loopGrassmannianMapValue_loopGrassmannianMapValue (f' : S →ₐ[k] T) (f : R →ₐ[k] S)
    (z : LoopGrassmannianPoints k H R) : loopGrassmannianMapValue f'
      (loopGrassmannianMapValue f z) = loopGrassmannianMapValue (f'.comp f) z := by
  rw [loopGrassmannianMapValue_def, loopGrassmannianMapValue_def, loopGrassmannianMapValue_def,
    CommAlgCat.ofHom_comp, op_comp, op_comp, CategoryTheory.Functor.map_comp_apply]

/-- The map `Gr_G(k) → Gr_G(R)` of the structure homomorphism of `R` sends `z` to the constant point
with value `z`. -/
theorem loopGrassmannianMapValue_ofId (z : LoopGrassmannianPoints k H k) :
    loopGrassmannianMapValue (Algebra.ofId k R) z = constPt z (.of k R) := by
  rw [loopGrassmannianMapValue_def, constPt_def]

variable (f : R →ₐ[k] S)

/-- A homomorphism `f` sends the class of a loop `g` to the class of the image of `g`. -/
@[simp]
theorem loopGrassmannianMapValue_loopGrassmannianClass (g : WithConv (H →ₐ[k] R⸨X⸩)) :
    loopGrassmannianMapValue f (loopGrassmannianClass g) =
      loopGrassmannianClass (AlgHom.mapValue (HahnSeries.mapAlgHom f) g) := by
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact loopGrassmannian_map_projection_app k H (CommAlgCat.ofHom f).op.op g

/-- The base point is natural in the coefficient algebra. -/
@[simp]
theorem loopGrassmannianMapValue_basePoint :
    loopGrassmannianMapValue f (loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R)))) =
      loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k S))) := by
  rw [loopGrassmannianMapValue_def, loopGrassmannian_map_basePoint]

/-- The action of loops is natural in the coefficient algebra. -/
@[simp]
theorem loopGrassmannianMapValue_smul (g : WithConv (H →ₐ[k] R⸨X⸩))
    (z : LoopGrassmannianPoints k H R) : loopGrassmannianMapValue f (g • z) =
      AlgHom.mapValue (HahnSeries.mapAlgHom f) g • loopGrassmannianMapValue f z := by
  rw [loopGrassmannianMapValue_def, loopGrassmannianMapValue_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact loopGrassmannian_map_smul k H (CommAlgCat.ofHom f).op.op g z

/-- The map of `f` preserves the points of a subfunctor `Z` of `Gr_G`. -/
theorem loopGrassmannianMapValue_mem {Z : Subfunctor (loopGrassmannian k H).obj}
    {z : LoopGrassmannianPoints k H R} (hz : z ∈ Z.obj (op (op (CommAlgCat.of k R)))) :
    loopGrassmannianMapValue f z ∈ Z.obj (op (op (CommAlgCat.of k S))) :=
  loopGrassmannianMapValue_def f z ▸ Z.map _ hz

end MapValue

end

end TauCeti.HopfAlgebra
