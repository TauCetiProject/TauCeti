/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Reductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# Reductivity of `SO_l^J`

Let `R` be a commutative ring in which `2` is invertible and which contains a square root `i`
of `-1`. The coordinate Hopf algebra of `SO_l^J`, the determinant-one subgroup scheme of `GL_l`
preserving the antidiagonal form `J_l`, is isomorphic to that of the special orthogonal group
`SO_l` of the identity form
(`TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSpecialOrthogonal`).

Now let `k` be a field of characteristic different from two. Its algebraic closure `K` contains a
square root of `-1`, so the geometric fibre of `SO_l^J` is isomorphic to `SO_l` over `K`, which
is reductive
(`TauCeti.SpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`).
Reductivity is tested on the geometric fibre, so `SO_l^J` is reductive over `k`, whether or not `k`
itself contains a square root of `-1`.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.finiteTypeCoordinateHopfAlgebraIsoSpecialOrthogonal`:
  the isomorphism of finite-type coordinate Hopf algebras `O(SO_l^J) ≅ O(SO_l)`.
* `AntidiagonalSpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`:
  `SO_l^J` is reductive over every field of characteristic different from two.
-/

public section

open CategoryTheory

open scoped TensorProduct

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u

variable {R : Type u} [CommRing R] [Invertible (2 : R)] (l : ℕ) {i : R}

/-- The isomorphism `O(SO_l^J) ≅ O(SO_l)` of finite-type coordinate Hopf algebras, over a ring
containing `1/2` and a square root `i` of `-1`. -/
noncomputable def finiteTypeCoordinateHopfAlgebraIsoSpecialOrthogonal (hi : i * i = -1) :
    finiteTypeCoordinateHopfAlgebra R l ≅ SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra R l :=
  ObjectProperty.isoMk _ (eqToIso (finiteTypeCoordinateHopfAlgebra_obj R l) ≪≫
    coordinateHopfAlgebraIsoSpecialOrthogonal l hi ≪≫
    eqToIso (SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra_obj R l).symm)

/-- The isomorphism of finite-type coordinate Hopf algebras has the isomorphism of coordinate
Hopf algebras as its underlying isomorphism. -/
theorem finiteTypeCoordinateHopfAlgebraIsoSpecialOrthogonal_def (hi : i * i = -1) :
    finiteTypeCoordinateHopfAlgebraIsoSpecialOrthogonal l hi =
      ObjectProperty.isoMk _ (eqToIso (finiteTypeCoordinateHopfAlgebra_obj R l) ≪≫
        coordinateHopfAlgebraIsoSpecialOrthogonal l hi ≪≫
        eqToIso (SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra_obj R l).symm) :=
  (rfl)

/-- **`SO_l^J` is reductive** over every field of characteristic different from two, whether or
not that field contains a square root of `-1`.

The hypothesis that `2` is invertible is not a limitation of the proof. This scheme is the
determinant-one group of the antidiagonal symmetric bilinear form, and in characteristic two it is
not the special orthogonal group of a nondegenerate quadratic form, so reductivity is not claimed
there and the statement is not expected to hold. The characteristic-free group, the kernel of the
Dickson invariant in even rank, is not yet in the library; see
`TauCeti/Algebra/AlgebraicGroup/QuadraticOrthogonal/` and
`TauCeti.SpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`. -/
theorem reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra (k : Type u) [Field k]
    [NeZero (2 : k)] (l : ℕ) :
    reductiveCommHopfAlgProperty k (finiteTypeCoordinateHopfAlgebra k l) := by
  -- The algebraic closure `K` contains a square root of `-1`, so the geometric fibre of `SO_l^J`
  -- is isomorphic to `SO_l` over `K`, which is reductive; reductivity then descends to `k`.
  let K := AlgebraicClosure k
  let _ : NeZero (2 : K) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).2 (NeZero.ne (2 : k))⟩
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  exact reductiveCommHopfAlgProperty.of_baseChange (K := K) <|
    (reductiveCommHopfAlgProperty K).prop_of_iso
      ((finiteTypeCoordinateHopfAlgebraIsoSpecialOrthogonal l (by rw [← hi, sq])).symm ≪≫
        (finiteTypeCoordinateHopfAlgebraBaseChangeIso k l K).symm)
      (SpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra K l)

end TauCeti.AntidiagonalSpecialOrthogonal
