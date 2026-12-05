/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Family
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.EulerCharacteristic
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.GroupTheory.DoubleCoset.Finite

/-!
# Critical orbits of heights on the full flag manifold of `U(n)`

Let `s ∈ ℝⁿ` have distinct entries, so that the coadjoint orbit of `U(n)` through `i diag(s)` is
the full flag manifold `U(n) / T`, where `T` is the diagonal torus. For `x ∈ ℝⁿ` the height
`f_X = ⟨·, X⟩` of `X = i diag(x)` is a component of the moment map of the orbit. When `x` has
repeated entries, `X` lies on a wall and the critical set of `f_X` has components of positive
dimension: the orbits `Z(X) · [n_w]` of the Weyl group points under the centralizer `Z(X)` of `X`,
indexed by the double coset space `W_X \ W / W_s`
(`TauCeti.Lie.doubleCosetQuotientEquivOrbitCriticalPoints`). This file counts them and computes
their Euler characteristics. If the entries of `x` take the distinct values `a` with
multiplicities `m_a`, then:

* the coadjoint stabilizer of `i diag(s)` is the diagonal torus `T`
  (`TauCeti.stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_eq_unitaryTorus`), so its
  Weyl stabilizer `W_s` is trivial
  (`TauCeti.stabilizer_weylAdjointRepresentation_unitaryTorus_eq_bot`);
* there are `n! / ∏_a m_a!` critical orbits
  (`TauCeti.natCard_doubleCosetQuotient_unitaryTorus_mul_prod`): `W_s` is trivial and the Weyl
  stabilizer `W_X ≅ ∏_a S_(m_a)` of `X` has `∏_a m_a!` elements;
* each critical orbit has Euler characteristic `∏_a m_a!`
  (`TauCeti.eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_unitaryTorus`): the critical
  orbits are homeomorphic to each other
  (`TauCeti.Lie.nonempty_homeomorph_doubleCosetQuotientEquivOrbitCriticalPoints`), and their Euler
  characteristics add up to `χ(U(n) / T) = n!`
  (`TauCeti.Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_natCard_mul`).

As a homogeneous space of `Z(X) ≅ ∏_a U(m_a)`, each critical orbit is the product of the full flag
manifolds `U(m_a) / T(m_a)`, whose Euler characteristic is `∏_a m_a!`; this identification is not
used here, where the Euler characteristic is obtained by counting. For `n = 3` and
`X = diag(i, i, 0)` there are three critical orbits, each of Euler characteristic `2`, and
`6 = 3 · 2`.

The statements hold for every `Ad`-invariant bilinear form `B` with trivial left radical, through
which the critical orbits are defined, such as the trace form.

## Main results

* `TauCeti.natCard_doubleCosetQuotient_unitaryTorus_mul_prod`: `|W_X \ W / W_s| ∏_a m_a! = n!`.
* `TauCeti.eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_unitaryTorus`: every critical
  orbit of `f_X` on the full flag manifold has Euler characteristic `∏_a m_a!`.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* J. J. Duistermaat, J. A. C. Kolk and V. S. Varadarajan, *Functions, flows and oscillatory
  integrals on flag manifolds and conjugacy classes in real semisimple Lie groups*, Compositio
  Math. 49 (1983), 309–398, Section 3.
-/

public section

noncomputable section

open Manifold Module Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : ℕ} {s : Fin n → ℝ}

/-- **The number of critical orbits of a height on the full flag manifold of `U(n)`.** Let `s ∈ ℝⁿ`
have distinct entries, and let the entries of `x ∈ ℝⁿ` take the distinct values `a` with
multiplicities `m_a`. The double coset space `W_x \ W / W_s` of the Weyl group `W = Sₙ` of `U(n)`,
which indexes the critical orbits of the height of `i diag(x)` on the coadjoint orbit of
`i diag(s)`, has `n! / ∏_a m_a!` elements. -/
theorem natCard_doubleCosetQuotient_unitaryTorus_mul_prod
    (hs : Function.Injective s) (x : Fin n → ℝ) :
    Nat.card (DoubleCoset.Quotient
        (((unitaryTorus (Fin n)).weylAdjointRepresentation
          (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus x⟩ :
          Set (unitaryTorus (Fin n)).normalizerQuotient)
        (((unitaryTorus (Fin n)).weylAdjointRepresentation
          (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
          Set (unitaryTorus (Fin n)).normalizerQuotient)) *
        ∏ a ∈ Finset.univ.image x, (Fintype.card {j // x j = a}).factorial =
      n.factorial := by
  rw [stabilizer_weylAdjointRepresentation_unitaryTorus_eq_bot hs,
    Subgroup.natCard_doubleCosetQuotient_bot,
    ← natCard_stabilizer_weylAdjointRepresentation_unitaryTorus, Subgroup.index_mul_card,
    natCard_normalizerQuotient_unitaryTorus]

-- The group is written `unitaryGroup (Fin n) ℂ`, the carrier of `unitaryTorus (Fin n)`, so that the
-- critical orbits are literally those of the general theorem, without unfolding instances.
/-- **The Euler characteristic of a critical orbit of a height on the full flag manifold of
`U(n)`.** Let `s ∈ ℝⁿ` have distinct entries, so that the coadjoint orbit of `i diag(s)` is the
full flag manifold `U(n) / T`, read through an invariant form `B` with trivial left radical, and let
the entries of `x ∈ ℝⁿ` take the distinct values `a` with multiplicities `m_a`. Then every orbit
`Z(X) · [n_w]` of critical points of the height of `X = i diag(x)` under its centralizer `Z(X)` has
Euler characteristic `∏_a m_a!`. -/
theorem eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_unitaryTorus
    (hs : Function.Injective s) (x : Fin n → ℝ)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitaryGroup (Fin n) ℂ))}
    (hB : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ
      (Unitary.model (Matrix (Fin n) (Fin n) ℂ)) (unitaryGroup (Fin n) ℂ)) B)
    (hsep : B.SeparatingLeft)
    (d : DoubleCoset.Quotient
      (((unitaryTorus (Fin n)).weylAdjointRepresentation
        (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus x⟩ :
        Set (unitaryTorus (Fin n)).normalizerQuotient)
      (((unitaryTorus (Fin n)).weylAdjointRepresentation
        (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
        Set (unitaryTorus (Fin n)).normalizerQuotient)) :
    ∃ _ : FiniteCWType
        (Lie.doubleCosetQuotientEquivOrbitCriticalPoints B isMaximalTorus_unitaryTorus hB hsep
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus x⟩ d :
          Set (unitaryGroup (Fin n) ℂ ⧸
            (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
              (unitaryGroup (Fin n) ℂ)).stabilizer
              (B (leftInvariantDerivationLieEquivGroupLieAlgebra
                (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
                (G := unitaryGroup (Fin n) ℂ) BoundarylessManifold.isInteriorPoint
                ((⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
                  (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
                    (unitaryTorus (Fin n))).toSubmodule) : LeftInvariantDerivation _ _))))),
      eulerChar
          (Lie.doubleCosetQuotientEquivOrbitCriticalPoints B isMaximalTorus_unitaryTorus hB hsep
            ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
            ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus x⟩ d :
            Set (unitaryGroup (Fin n) ℂ ⧸
              (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
                (unitaryGroup (Fin n) ℂ)).stabilizer
                (B (leftInvariantDerivationLieEquivGroupLieAlgebra
                  (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
                  (G := unitaryGroup (Fin n) ℂ) BoundarylessManifold.isInteriorPoint
                  ((⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
                    (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
                      (unitaryTorus (Fin n))).toSubmodule) : LeftInvariantDerivation _ _))))) =
        ∏ a ∈ Finset.univ.image x, ((Fintype.card {j // x j = a}).factorial : ℤ) := by
  -- The coadjoint stabilizer of `i diag(s)` is the diagonal torus, both read through `B` and
  -- through the trace pairing.
  have hstab := stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_eq_unitaryTorus hs
  have hμ : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitaryGroup (Fin n) ℂ)).stabilizer
      (B (leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (G := unitaryGroup (Fin n) ℂ) BoundarylessManifold.isInteriorPoint
        ((⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
          (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitaryTorus (Fin n))).toSubmodule) : LeftInvariantDerivation _ _))) =
      unitaryTorus (Fin n) := by
    rw [Lie.stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep,
      LieEquiv.apply_symm_apply, hstab]
  obtain ⟨_, hd, h⟩ := Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_natCard_mul
    isMaximalTorus_unitaryTorus hB hsep
    ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
    ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus x⟩ hμ d
  refine ⟨hd, ?_⟩
  -- The full flag manifold has Euler characteristic `n!`. Its `FiniteCWType` instance depends on
  -- the subgroup, which is equal, not syntactically identical, to the one in the `U(n)` formula,
  -- so we state that formula for every subgroup equal to the diagonal torus.
  have hflag : ∀ (K : Subgroup (unitaryGroup (Fin n) ℂ))
      [FiniteCWType (unitaryGroup (Fin n) ℂ ⧸ K)],
      K = unitaryTorus (Fin n) → eulerChar (unitaryGroup (Fin n) ℂ ⧸ K) =
        n.factorial := by
    intro K _ hK
    obtain rfl : K = (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitaryGroup (Fin n) ℂ)).stabilizer
        (unitaryTorusDualInclusion (Fin n) s ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) := by
      rw [hK, stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq, hstab]
    exact eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_of_injective hs
  rw [hflag _ hμ] at h
  -- Both `|W_x \ W / W_s| χ(Z(X) · [n_w])` and `|W_x \ W / W_s| ∏_a m_a!` are `n!`.
  have hcount := natCard_doubleCosetQuotient_unitaryTorus_mul_prod hs x
  have hN := left_ne_zero_of_mul (hcount ▸ n.factorial_ne_zero)
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN) (h.symm.trans ?_)
  exact_mod_cast hcount.symm

end TauCeti
