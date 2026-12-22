/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.Algebra.Category.Grp.AddCircle
public import TauCeti.CategoryTheory.Sites.Limits

/-!
# The constant sheaves `0 → ℤ → 𝕜 → AddCircle p → 0`

On a site `(C, J)` on which abelian presheaves can be sheafified, applying the constant sheaf
functor to the short exact sequence `0 → ℤ → 𝕜 → AddCircle p → 0` of abelian groups
(`AddCommGrpCat.addCircleShortComplex`) gives the sequence of constant sheaves
`CategoryTheory.Sheaf.constantAddCircleShortComplex J p`. It is again short exact
(`CategoryTheory.Sheaf.constantAddCircleShortComplex_shortExact`), because the constant sheaf
functor preserves finite limits and colimits. For `𝕜 = ℝ` and `p = 1` this is the sequence
`0 → ℤ → ℝ → ℝ/ℤ → 0` of constant sheaves, whose connecting maps `CategoryTheory.Sheaf.H.δ` in
sheaf cohomology are the Bockstein maps `Hⁿ(X; ℝ/ℤ) → Hⁿ⁺¹(X; ℤ)`.

## Main definitions

* `CategoryTheory.Sheaf.constantAddCircleShortComplex J p`: the sequence of constant sheaves
  `ℤ → 𝕜 → AddCircle p`.

## Main results

* `CategoryTheory.Sheaf.constantAddCircleShortComplex_shortExact`: it is short exact when `𝕜` is
  torsion-free and `p ≠ 0`.
-/

public noncomputable section

open CategoryTheory

universe v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{0}] {𝕜 : Type} [AddCommGroup 𝕜] (p : 𝕜)

/-- The sequence `ℤ → 𝕜 → AddCircle p` of constant sheaves of abelian groups on `(C, J)`: the
image of `AddCommGrpCat.addCircleShortComplex p` under the constant sheaf functor. -/
abbrev constantAddCircleShortComplex : ShortComplex (Sheaf J AddCommGrpCat.{0}) :=
  -- Written with `ShortComplex.mk` rather than `ShortComplex.map`, so that its objects are
  -- reducibly the constant sheaves with values `ℤ`, `𝕜` and `AddCircle p`.
  ShortComplex.mk
    ((constantSheaf J AddCommGrpCat.{0}).map (AddCommGrpCat.ofHom (zmultiplesHom 𝕜 p)))
    ((constantSheaf J AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples p))))
    ((AddCommGrpCat.addCircleShortComplex p).map (constantSheaf J AddCommGrpCat.{0})).zero

/-- **The sequence `0 → ℤ → 𝕜 → AddCircle p → 0` of constant sheaves is short exact** when `𝕜`
is torsion-free and `p ≠ 0`. -/
theorem constantAddCircleShortComplex_shortExact [IsAddTorsionFree 𝕜] {p : 𝕜} (hp : p ≠ 0) :
    (constantAddCircleShortComplex J p).ShortExact :=
  (AddCommGrpCat.addCircleShortComplex_shortExact hp).map_of_exact _

end CategoryTheory.Sheaf
