/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.HomComplex
public import TauCeti.Algebra.Homology.Periodic.Duplex.Basic
public import TauCeti.Algebra.Homology.Periodic.HomComplex

/-!
# The Hom complex of two-periodic complexes as even and odd maps

For two-periodic complexes `K` and `L`, the two pieces of the Hom complex
`TauCeti.PeriodicComplex.homComplex K L` are the even and the odd maps between the curved
duplexes of curvature zero attached to `K` and `L` (`TauCeti.CurvedDuplex.ofPeriodicComplex`):
a cochain of degree `0` is a pair of maps `K.X 0 ⟶ L.X 0`, `K.X 1 ⟶ L.X 1` preserving parity
(`TauCeti.PeriodicComplex.HomComplex.cochainZeroLinearEquiv`), and a cochain of degree `1` is a
pair of maps `K.X 0 ⟶ L.X 1`, `K.X 1 ⟶ L.X 0` reversing it
(`TauCeti.PeriodicComplex.HomComplex.cochainOneLinearEquiv`). Under these identifications the
differential of the periodic Hom complex is the graded commutator of the duplex Hom complex
`TauCeti.CurvedDuplex.homComplex`
(`TauCeti.PeriodicComplex.HomComplex.cochainOneLinearEquiv_δ`,
`TauCeti.PeriodicComplex.HomComplex.cochainZeroLinearEquiv_δ`), so the two constructions of the
Hom complex agree at period two.

## References

* I. Frenkel, M. Khovanov, O. Schiffmann, *Homological realization of Nakajima varieties and Weyl
  group actions*, Compos. Math. **141** (2005), 1479–1503, Sections 2–3.
-/

public section

universe v u

open CategoryTheory Preadditive

namespace TauCeti.PeriodicComplex.HomComplex

open CurvedDuplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type*} [CommRing R] [Linear R C]
  (K L : CochainComplex C (ZMod 2))

/-- Cochains of degree `0` between two-periodic complexes are the even maps between the
attached duplexes: pairs of maps in degrees `0` and `1`. -/
def cochainZeroLinearEquiv :
    Cochain K L 0 ≃ₗ[R]
      EvenCochain ((ofPeriodicComplex C R).obj K) ((ofPeriodicComplex C R).obj L) where
  toFun z := (z.v 0 0 (add_zero 0), z.v 1 1 (add_zero 1))
  invFun f := Cochain.ofHoms fun
    | 0 => f.fst
    | 1 => f.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext p
    match p with
    | 0 => simp
    | 1 => simp
  right_inv f := by
    ext <;> simp

@[simp]
theorem cochainZeroLinearEquiv_apply (z : Cochain K L 0) :
    cochainZeroLinearEquiv (R := R) K L z = (z.v 0 0 (add_zero 0), z.v 1 1 (add_zero 1)) :=
  (rfl)

@[simp]
theorem cochainZeroLinearEquiv_symm_v_zero_zero
    (f : EvenCochain ((ofPeriodicComplex C R).obj K) ((ofPeriodicComplex C R).obj L)) :
    ((cochainZeroLinearEquiv (R := R) K L).symm f).v 0 0 (add_zero 0) = f.1 :=
  Cochain.ofHoms_v _ 0

@[simp]
theorem cochainZeroLinearEquiv_symm_v_one_one
    (f : EvenCochain ((ofPeriodicComplex C R).obj K) ((ofPeriodicComplex C R).obj L)) :
    ((cochainZeroLinearEquiv (R := R) K L).symm f).v 1 1 (add_zero 1) = f.2 :=
  Cochain.ofHoms_v _ 1

/-- Cochains of degree `1` between two-periodic complexes are the odd maps between the attached
duplexes: pairs of maps from degree `0` to degree `1` and from degree `1` to degree `0`. -/
def cochainOneLinearEquiv :
    Cochain K L 1 ≃ₗ[R]
      OddCochain ((ofPeriodicComplex C R).obj K) ((ofPeriodicComplex C R).obj L) where
  toFun z := (z.v 0 1 (zero_add 1), z.v 1 0 (by decide))
  invFun f := Cochain.mk fun
    | 0, 1, _ => f.fst
    | 1, 0, _ => f.snd
    | 0, 0, h => absurd h (by decide)
    | 1, 1, h => absurd h (by decide)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext p q hpq
    match p, q, hpq with
    | 0, 1, _ => rfl
    | 1, 0, _ => rfl
    | 0, 0, h => exact absurd h (by decide)
    | 1, 1, h => exact absurd h (by decide)
  right_inv f := by
    ext <;> rfl

@[simp]
theorem cochainOneLinearEquiv_apply (z : Cochain K L 1) :
    cochainOneLinearEquiv (R := R) K L z = (z.v 0 1 (zero_add 1), z.v 1 0 (by decide)) :=
  (rfl)

@[simp]
theorem cochainOneLinearEquiv_symm_v_zero_one
    (f : OddCochain ((ofPeriodicComplex C R).obj K) ((ofPeriodicComplex C R).obj L)) :
    ((cochainOneLinearEquiv (R := R) K L).symm f).v 0 1 (zero_add 1) = f.1 :=
  (rfl)

@[simp]
theorem cochainOneLinearEquiv_symm_v_one_zero
    (f : OddCochain ((ofPeriodicComplex C R).obj K) ((ofPeriodicComplex C R).obj L)) :
    ((cochainOneLinearEquiv (R := R) K L).symm f).v 1 0 (by decide) = f.2 :=
  (rfl)

/-- On cochains of degree `0`, the differential of the periodic Hom complex is the even
differential of the duplex Hom complex. -/
theorem cochainOneLinearEquiv_δ (z : Cochain K L 0) :
    cochainOneLinearEquiv (R := R) K L (δ 0 1 z) =
      evenDifferential _ _ (cochainZeroLinearEquiv (R := R) K L z) := by
  ext <;> simp

/-- On cochains of degree `1`, the differential of the periodic Hom complex is the odd
differential of the duplex Hom complex. -/
theorem cochainZeroLinearEquiv_δ (z : Cochain K L 1) :
    cochainZeroLinearEquiv (R := R) K L (δ 1 0 z) =
      oddDifferential _ _ (cochainOneLinearEquiv (R := R) K L z) := by
  ext
  · rw [cochainZeroLinearEquiv_apply, δ_v 1 0 (by decide) z 0 0 (add_zero 0) 1 1 (by decide) rfl]
    simp [add_comm]
  · rw [cochainZeroLinearEquiv_apply, δ_v 1 0 (by decide) z 1 1 (add_zero 1) 0 0 (by decide)
      (by decide)]
    simp [add_comm]

end TauCeti.PeriodicComplex.HomComplex
