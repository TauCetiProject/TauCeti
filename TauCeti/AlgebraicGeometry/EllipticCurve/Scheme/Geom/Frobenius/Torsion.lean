/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Frobenius.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.BarsottiTate
public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Frobenius

/-!
# Frobenius and Verschiebung on the torsion of an elliptic curve

Let `E` be an elliptic curve over a scheme `S` of characteristic `p`, with Frobenius twist
`E^{(p)}`. Relative Frobenius `F : E ⟶ E^{(p)}` and Verschiebung `V : E^{(p)} ⟶ E` restrict to the
torsion subgroups `E[n]` and `E^{(p)}[n]` for every integer `n`, and to the Barsotti–Tate groups
`E[p^∞]` and `E^{(p)}[p^∞]`. Both composites of the restrictions are multiplication by `p`, so `F`
and `V` are isomorphisms on `n`-torsion for `n` prime to `p`.

On `E[p^∞]` the restriction of `F` is the relative Frobenius of the Barsotti–Tate group, that is,
the relative Frobenius of each finite group scheme `E[p ^ v]`. In particular it depends only on
`E[p^∞]` and not on `E`. The base is arbitrary, possibly nonreduced.

## Main statements

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.torsionMap_relativeFrobenius_comp_verschiebung` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.torsionMap_verschiebung_comp_relativeFrobenius`:
  `V ∘ F = p` on `E[n]` and `F ∘ V = p` on `E^{(p)}[n]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isIso_torsionMap_relativeFrobenius` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isIso_torsionMap_verschiebung`: `F` and `V` are
  isomorphisms on `n`-torsion for `n` prime to `p`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.barsottiTateMap_relativeFrobenius`: on `E[p^∞]`, the
  relative Frobenius of `E` is the relative Frobenius of the Barsotti–Tate group.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 12, for Frobenius and
  Verschiebung on elliptic curves in characteristic `p`.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, (5.18)–(5.19), for
  Verschiebung on group schemes and `V ∘ F = p`.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0)

/-! ### The `n`-torsion -/

/-- **`V ∘ F = p` on `E[n]`**: relative Frobenius followed by Verschiebung is multiplication by `p`
on the `n`-torsion of `E`. -/
@[reassoc (attr := simp)]
theorem torsionMap_relativeFrobenius_comp_verschiebung (n : ℤ) :
    GroupScheme.torsionMap (E.relativeFrobenius p hS) n ≫
        GroupScheme.torsionMap (E.verschiebung p hS) n =
      𝟙 (GroupScheme.torsion E.toCommGrp n).X ^ p := by
  rw [← GroupScheme.torsionMap_comp, relativeFrobenius_verschiebung]
  simpa using GroupScheme.torsionMap_intCast E.toCommGrp p n

/-- **`F ∘ V = p` on `E^{(p)}[n]`**: Verschiebung followed by relative Frobenius is multiplication
by `p` on the `n`-torsion of the Frobenius twist of `E`. -/
@[reassoc (attr := simp)]
theorem torsionMap_verschiebung_comp_relativeFrobenius (n : ℤ) :
    GroupScheme.torsionMap (E.verschiebung p hS) n ≫
        GroupScheme.torsionMap (E.relativeFrobenius p hS) n =
      𝟙 (GroupScheme.torsion (E.baseChange (S.frobenius p hS)).toCommGrp n).X ^ p := by
  rw [← GroupScheme.torsionMap_comp, verschiebung_relativeFrobenius]
  simpa using GroupScheme.torsionMap_intCast (E.baseChange (S.frobenius p hS)).toCommGrp p n

/-- **Relative Frobenius is an isomorphism on `n`-torsion for `n` prime to `p`.** -/
theorem isIso_torsionMap_relativeFrobenius {n : ℤ} (hn : IsCoprime (p : ℤ) n) :
    IsIso (GroupScheme.torsionMap (E.relativeFrobenius p hS) n) :=
  GroupScheme.isIso_torsionMap_of_comp_eq_intCast _ (E.verschiebung p hS)
    (by simpa using E.relativeFrobenius_verschiebung p hS)
    (by simpa using E.verschiebung_relativeFrobenius p hS) hn

/-- **Verschiebung is an isomorphism on `n`-torsion for `n` prime to `p`.** -/
theorem isIso_torsionMap_verschiebung {n : ℤ} (hn : IsCoprime (p : ℤ) n) :
    IsIso (GroupScheme.torsionMap (E.verschiebung p hS) n) :=
  GroupScheme.isIso_torsionMap_of_comp_eq_intCast _ (E.relativeFrobenius p hS)
    (by simpa using E.verschiebung_relativeFrobenius p hS)
    (by simpa using E.relativeFrobenius_verschiebung p hS) hn

/-! ### The Barsotti–Tate group -/

/-- **The relative Frobenius of `E` restricts to the relative Frobenius of `E[p^∞]`**, under the
identification of the Frobenius twist of `E[p^∞]` with `E^{(p)}[p^∞]`. -/
theorem barsottiTateMap_relativeFrobenius :
    barsottiTateMap p (E.relativeFrobenius p hS) =
      (E.barsottiTate p).relativeFrobenius hS ≫
        (E.barsottiTateBaseChangeIso p (S.frobenius p hS)).hom := by
  rw [relativeFrobenius_eq_relativeFrobeniusCommGrpHom_comp, barsottiTateMap_eq_ofTorsionMap,
    barsottiTateBaseChangeIso_eq_ofTorsionBaseChangeIso]
  exact BarsottiTate.ofTorsionMap_relativeFrobeniusCommGrpHom_comp hS _ _
    (E.baseChangeCommGrpIso (S.frobenius p hS)).symm

/-- **`V ∘ F = p` on `E[p^∞]`.** -/
@[reassoc (attr := simp)]
theorem barsottiTateMap_relativeFrobenius_comp_verschiebung :
    barsottiTateMap p (E.relativeFrobenius p hS) ≫ barsottiTateMap p (E.verschiebung p hS) =
      barsottiTateMap p (p : End E.toCommGrp).asHom := by
  rw [← barsottiTateMap_comp, relativeFrobenius_verschiebung]

/-- **`F ∘ V = p` on `E^{(p)}[p^∞]`.** -/
@[reassoc (attr := simp)]
theorem barsottiTateMap_verschiebung_comp_relativeFrobenius :
    barsottiTateMap p (E.verschiebung p hS) ≫ barsottiTateMap p (E.relativeFrobenius p hS) =
      barsottiTateMap p (p : End (E.baseChange (S.frobenius p hS)).toCommGrp).asHom := by
  rw [← barsottiTateMap_comp, verschiebung_relativeFrobenius]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
