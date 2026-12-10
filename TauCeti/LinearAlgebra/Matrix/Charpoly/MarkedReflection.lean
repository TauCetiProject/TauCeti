/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.EigenlineReflection
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Marked reflections

Let `E` be a field, `φ : E → ℂ` an embedding and `n` a finite index set. The roots of the image
under `φ` of the characteristic polynomial of `y ∈ GL_n(E)` are numbered once and for all by `n`
(`Polynomial.rootEnumeration`); when they are distinct, for instance when that polynomial is
separable, this lists each of the `|n|` roots `r_1, …, r_n` once.

The **marked reflection** of `y` at `j ∈ n` (`TauCeti.markedReflection`) is `Q(φ(y))` for the
Lagrange interpolation polynomial `Q` of `j' ↦ if j' = j then 1 else -1` on the numbered roots;
when those roots are distinct, `Q` is `1` at `r_j` and `-1` at the other roots. When the
characteristic polynomial is separable the marked reflection is a negative reflection commuting
with `φ(y)`, `1` on the `r_j`-eigenline and `-1` on the others, and every negative reflection
commuting with `φ(y)` is the marked reflection at exactly one `j`.

## Main definitions

* `TauCeti.markedReflection φ y j`: the marked reflection of `y` at `j`.

## Main results

* `TauCeti.isNegReflection_markedReflection`: for separable characteristic polynomial, a marked
  reflection is a negative reflection.
* `TauCeti.commute_markedReflection`, `TauCeti.markedReflection_conj`: it commutes with `φ(y)`
  and is equivariant under conjugation of `y`.
* `TauCeti.exists_eq_markedReflection_of_commute`: every negative reflection commuting with
  `φ(y)` is the marked reflection at a unique index.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.numberedRoots`,
  `New.Variety.markedReflection`); Apache 2.0, descended from https://github.com/lsernau/grh-lean.
  The numbering of roots is Tau Ceti's `Polynomial.rootEnumeration` and the marked reflection is
  `Matrix.eigenlineReflection` at that numbering.
-/

public section

open Polynomial Matrix

namespace TauCeti

variable {E : Type*} [Field E] {n : Type*} [Fintype n] [DecidableEq n]

/-- The **marked reflection** of `y ∈ GL_n(E)` at `j ∈ n` for an embedding `φ : E → ℂ`: the
Lagrange interpolation polynomial of `j' ↦ if j' = j then 1 else -1` on the numbered roots of the
image under `φ` of the characteristic polynomial of `y`, evaluated at `φ(y)`. When those roots are
distinct (for instance when the characteristic polynomial is separable), the polynomial is `1` at
the `j`-th root and `-1` at the others. -/
noncomputable def markedReflection (φ : E →+* ℂ) (y : GL n E) (j : n) : Matrix n n ℂ :=
  (y : Matrix n n E).map φ |>.eigenlineReflection
    (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) j

/-- Unfolding `TauCeti.markedReflection`. -/
theorem markedReflection_def (φ : E →+* ℂ) (y : GL n E) (j : n) :
    markedReflection φ y j = ((y : Matrix n n E).map φ).eigenlineReflection
      (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) j := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

/-- A marked reflection of `y` commutes with `φ(y)`. -/
theorem commute_markedReflection (φ : E →+* ℂ) (y : GL n E) (j : n) :
    Commute ((y : Matrix n n E).map φ) (markedReflection φ y j) :=
  commute_eigenlineReflection _ _ _

/-- **Marked reflections under conjugation**: the marked reflection of `g y g⁻¹` is that of `y`
conjugated by `φ(g)`, as `y` and `g y g⁻¹` have the same characteristic polynomial. -/
theorem markedReflection_conj (φ : E →+* ℂ) (g y : GL n E) (j : n) :
    markedReflection φ (g * y * g⁻¹) j =
      ConjAct.toConjAct (GeneralLinearGroup.map φ g) • markedReflection φ y j := by
  have hchar : ((g * y * g⁻¹ : GL n E) : Matrix n n E).charpoly = (y : Matrix n n E).charpoly := by
    simp
  have hmap : ((g * y * g⁻¹ : GL n E) : Matrix n n E).map φ =
      (GeneralLinearGroup.map φ g).val * (y : Matrix n n E).map φ *
        (GeneralLinearGroup.map φ g)⁻¹.val := by
    simp [← map_inv, Matrix.map_mul]
  rw [markedReflection_def, markedReflection_def, hchar, hmap, eigenlineReflection_conj,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]

variable {φ : E →+* ℂ} {y : GL n E}

/-- **Marked reflections are reflections**: for `y` with separable characteristic polynomial,
every marked reflection of `y` is a negative reflection. -/
theorem isNegReflection_markedReflection (hy : (y : Matrix n n E).charpoly.Separable) (j : n) :
    IsNegReflection (markedReflection φ y j) :=
  isNegReflection_eigenlineReflection
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy.map)
    (isRoot_charpoly_map_rootEnumeration (IsAlgClosed.splits _)) j

/-- **Reflections commuting with `φ(y)` are marked reflections**: for `y` with separable
characteristic polynomial, a negative reflection `J` commuting with `φ(y)` is the marked
reflection of `y` at exactly one `j`, the index of the eigenvalue of `φ(y)` on the line where `J`
is `1`. -/
theorem exists_eq_markedReflection_of_commute (hy : (y : Matrix n n E).charpoly.Separable)
    {J : Matrix n n ℂ} (hJ : IsNegReflection J) (hcomm : Commute ((y : Matrix n n E).map φ) J) :
    ∃ i : n, (y : Matrix n n E).map φ * (J + 1) =
        (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) i • (J + 1) ∧
      ∀ j : n, J = markedReflection φ y j ↔ i = j :=
  exists_eq_eigenlineReflection_of_commute two_ne_zero
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy.map)
    (isRoot_charpoly_map_rootEnumeration (IsAlgClosed.splits _)) hJ hcomm

end TauCeti
