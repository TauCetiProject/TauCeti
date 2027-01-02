/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.TateModule.Basic
public import TauCeti.Algebra.Module.Torsion.TateModule.Finite
public import TauCeti.Topology.Irreducible
import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Etale
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber

/-!
# The rank of the Tate module of a Barsotti–Tate group

Let `G` be a Barsotti–Tate group of height `h` over a scheme `S`, for a prime number `p`, and let
`x : X ⟶ S` be a point with values in a reduced scheme with finitely many irreducible components,
for example in an integral scheme such as the spectrum of a field. Each level has finitely many
points above `x`, so the Tate module of `G` at `x` is a free `ℤ_p`-module of finite rank. Both
properties are found by instance search from
`TauCeti.AlgebraicGeometry.BarsottiTate.finite_tateModuleLevel` and
`TauCeti.TateModule.finite_of_finite_torsionBy`.

If `X = Spec Ω` for a separably closed field `Ω` in which `p` is not zero, then the rank is the
height `h`: the group `G(Ω)` of points above `x` has `p ^ (h * v)` points killed by `p ^ v`, for
every `v`, and the level `Gᵥ(Ω)` is free of rank `h` over `ℤ / p ^ v`. Without these conditions the
rank can be smaller: for example, the group of points of `μ_{p^∞}` with values in a field of
characteristic `p` is trivial.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.finite_tateModuleLevel`: the group of points with values
  in a reduced scheme with finitely many irreducible components has finite `p ^ v`-torsion.
* `TauCeti.AlgebraicGeometry.BarsottiTate.nonempty_linearEquiv_tateModule` and
  `TauCeti.AlgebraicGeometry.BarsottiTate.finrank_tateModule`: at a geometric point of residue
  characteristic different from `p`, the Tate module is isomorphic to `ℤ_p ^ h`, so its rank is the
  height.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tateProj_surjective`: the Tate module then maps onto the
  points of every level.
* `TauCeti.AlgebraicGeometry.BarsottiTate.nonempty_tateModuleLevel_linearEquiv`: the
  `p ^ v`-torsion of the group of points is then isomorphic to `(ℤ / p ^ v) ^ h`.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.4.
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.2.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {S : Scheme.{u}} {p h : ℕ} (G : BarsottiTate S p h)

section Reduced

variable {X : Scheme.{u}} [IsReduced X] [Finite (irreducibleComponents X)] (x : X ⟶ S)

/-- The group of points of a Barsotti–Tate group with values in a reduced scheme with finitely many
irreducible components, for example an integral scheme, has finite `p ^ v`-torsion. -/
instance finite_tateModuleLevel (v : ℕ) :
    Finite (TateModuleLevel p (G.Points (Over.mk x)) v) :=
  .of_equiv _ (Additive.ofMul.trans (Points.levelEquiv G (Over.mk x) v).toEquiv)

end Reduced

section Geometric

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)

/-- At a geometric point in whose field `p` is not zero, the `p ^ v`-torsion of the group of points
of a Barsotti–Tate group of height `h` has `(p ^ v) ^ h` elements. -/
theorem natCard_tateModuleLevel (hp : (p : Ω) ≠ 0) (v : ℕ) :
    Nat.card (TateModuleLevel p (G.Points (Over.mk x)) v) = (p ^ v) ^ h := by
  rw [← Nat.card_congr (Points.levelEquiv G (Over.mk x) v).toEquiv,
    Nat.card_congr Additive.toMul, G.natCard_hom_level x hp, mul_comm, pow_mul]

/-- At a geometric point in whose field `p` is not zero, every point of a level `Gᵥ` is the
projection of an element of the Tate module. -/
theorem tateProj_surjective (hp : (p : Ω) ≠ 0) (v : ℕ) :
    Function.Surjective (tateProj (G := G) (Z := Over.mk x) v) := fun y ↦ by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp Nat.cast_zero
  obtain ⟨z, hz⟩ := TateModule.proj_surjective
    (TateModule.tateModuleTransition_surjective_of_natCard hp0 (G.natCard_tateModuleLevel x hp)) v
    (Points.levelEquiv G (Over.mk x) v y)
  exact ⟨z, by rw [← levelEquiv_symm_proj, hz, AddEquiv.symm_apply_apply]⟩

variable [Fact p.Prime]

/-- **The Tate module is isomorphic to `ℤ_p ^ h`** at a geometric point in whose field `p` is not
zero, for a Barsotti–Tate group of height `h`. The isomorphism is noncanonical, so the result
asserts its existence. -/
theorem nonempty_linearEquiv_tateModule (hp : (p : Ω) ≠ 0) :
    Nonempty (G.tateModule (Over.mk x) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) :=
  TateModule.nonempty_linearEquiv_of_natCard (G.natCard_tateModuleLevel x hp)

/-- **The rank of the Tate module is the height**: at a geometric point in whose field `p` is not
zero, the Tate module of a Barsotti–Tate group of height `h` has rank `h` over `ℤ_p`. -/
theorem finrank_tateModule (hp : (p : Ω) ≠ 0) :
    Module.finrank ℤ_[p] (G.tateModule (Over.mk x)) = h :=
  TateModule.finrank_eq_of_natCard (G.natCard_tateModuleLevel x hp)

/-- **The levels are free of rank the height**: above a geometric point in whose field `p` is not
zero, the `p ^ v`-torsion of the group of points of a Barsotti–Tate group of height `h` is
isomorphic to `(ℤ / p ^ v) ^ h`. By `Points.levelEquiv` it is the group of points of the
level `Gᵥ`. -/
theorem nonempty_tateModuleLevel_linearEquiv (hp : (p : Ω) ≠ 0) (v : ℕ) :
    Nonempty (TateModuleLevel p (G.Points (Over.mk x)) v ≃ₗ[ZMod (p ^ v)]
      (Fin h → ZMod (p ^ v))) :=
  TateModule.nonempty_tateModuleLevel_linearEquiv_of_natCard (G.natCard_tateModuleLevel x hp) v

end Geometric

end TauCeti.AlgebraicGeometry.BarsottiTate
