/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Barsotti–Tate groups over a base on which `p` is invertible

Let `G` be a Barsotti–Tate group of height `h` over a scheme `S`. If `p` is invertible on `S`, then
every level `Gᵥ` is étale over `S`, since it is flat and killed by `p ^ v`. So `Gᵥ` has
`p ^ (h * v)` points above a geometric point of `S` in whose field `p` is not zero.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.etale_level_structureMap`: the levels are étale if `p` is
  invertible on `S`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.natCard_hom_level`: the number of geometric points of a
  level.

## References

* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.2.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {S : Scheme.{u}} {p h : ℕ} (G : BarsottiTate S p h)

/-- **The levels of a Barsotti–Tate group are étale** over a base on which `p` is invertible. -/
instance etale_level_structureMap [S.IsInvertibleOn p] (v : ℕ) :
    Etale (G.level v).structureMap := by
  have : Flat (G.level v).toOver.hom := by simpa only [Over.mk_hom] using (G.level v).flat
  have : LocallyOfFinitePresentation (G.level v).toOver.hom := by
    simpa only [Over.mk_hom] using (G.level v).locallyOfFinitePresentation
  have hp : IsUnit (((p : ℤ) ^ v : ℤ) : Γ(S, ⊤)) := by
    simpa using ((Scheme.isInvertibleOn_iff_isUnit p S).1 inferInstance).pow v
  simpa only [Over.mk_hom] using
    GroupScheme.etale_hom_of_id_zpow_eq_one (G.level v).toOver hp (G.id_zpow_eq_one v)

/-- **The number of geometric points of a level**: above a point `x : Spec Ω ⟶ S` with values in a
separably closed field in which `p` is not zero, the level `Gᵥ` of a Barsotti–Tate group of height
`h` has `p ^ (h * v)` points. -/
theorem natCard_hom_level {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)
    (hp : (p : Ω) ≠ 0) (v : ℕ) :
    Nat.card (Over.mk x ⟶ (G.level v).toOver) = p ^ (h * v) := by
  have : (Spec (.of Ω)).IsInvertibleOn p := (Scheme.isInvertibleOn_Spec_iff _ _).2 hp.isUnit
  have : Etale ((G.level v).baseChange x).structureMap := by
    rw [← G.baseChange_level x v]
    infer_instance
  have : Etale (Limits.pullback.snd (G.level v).structureMap x) := by
    rw [← ((G.level v).isPullback_baseChangeπ x).isoPullback_inv_snd]
    infer_instance
  rw [(G.level v).structureMap.natCard_overHom_eq_finrank x default, G.finrank_level]

end TauCeti.AlgebraicGeometry.BarsottiTate
