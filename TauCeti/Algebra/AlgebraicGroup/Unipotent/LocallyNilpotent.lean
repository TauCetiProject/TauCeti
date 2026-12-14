/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Locally nilpotent actions of a unipotent group

Let `G` be a unipotent affine group over a field `k`, with coordinate Hopf algebra `H`
(`TauCeti.unipotentCommHopfAlgProperty`: every nonzero representation has a nonzero fixed vector).
A linear functional `f` on `H` acts on every representation `M` of `G` by contracting the
coaction (`TauCeti.Comodule.convolutionAction`). If `f` vanishes at `1`, this action is locally
nilpotent: every vector of `M` lies in a finite-dimensional subrepresentation, which has a basis
with upper-unitriangular coefficient matrix, and there `f` acts by a strictly upper-triangular
matrix.

Two kinds of functionals vanish at `1`.

* A tangent vector `d` at the identity. Its action on the regular representation is its
  left-invariant vector field, which is therefore a locally nilpotent derivation of `H`.
* The difference `g - ε` of a rational point `g` and the identity point. So right translation by
  `g` is a locally unipotent automorphism of `H`.

These statements hold in every characteristic, and `G` need not be reduced, connected or of
finite type. They are the hypotheses under which the polynomial exponential
`TauCeti.Bialgebra.expPoint` of a tangent vector and the logarithm
`TauCeti.HopfAlgebra.logPoint` of a point are defined.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.exists_pow_convolutionAction_apply_eq_zero`: a functional
  vanishing at `1` acts locally nilpotently on every representation of a unipotent group.
* `TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_eq_zero`: the
  left-invariant vector fields of a unipotent group are locally nilpotent.
* `TauCeti.unipotentCommHopfAlgProperty.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  the rational points of a unipotent group are locally unipotent.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.3 and §14.d.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §§15 and 17.
-/

public section

open WithConv

namespace TauCeti

open Comodule

universe u v w

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

section Representation

variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **Functionals vanishing at `1` act locally nilpotently on the representations of a unipotent
group.** Every vector of a representation of a unipotent group is killed by a power of the action
of a linear functional `f` on the coordinate ring with `f 1 = 0`. -/
theorem exists_pow_convolutionAction_apply_eq_zero {f : WithConv (H →ₗ[k] k)}
    (hf : f.ofConv 1 = 0) (m : M) :
    ∃ n : ℕ, (convolutionAction (R := k) (C := H) (M := M) f ^ n) m = 0 := by
  -- The vector lies in a finite-dimensional subcomodule, on which the action is nilpotent.
  obtain ⟨N, hN, hm⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) (M := M) m
  have : FiniteDimensional k N := hN
  obtain ⟨r, b, hb⟩ := exists_basis_coefficientMatrix_isUpperUnitriangular hH (M := N)
  obtain ⟨n, hn⟩ := isNilpotent_convolutionAction_of_isUpperUnitriangular b hb hf
  -- The inclusion of the subcomodule intertwines the two actions, and so their powers.
  have hcomm := Module.End.commute_pow_left_of_commute (f := N.subtype.toLinearMap)
    (g := convolutionAction (R := k) (C := H) (M := N) f)
    (g₂ := convolutionAction (R := k) (C := H) (M := M) f)
    (LinearMap.ext fun x ↦ (N.subtype.map_convolutionAction f x).symm) n
  refine ⟨n, ?_⟩
  have h := LinearMap.congr_fun hcomm ⟨m, hm⟩
  rw [hn] at h
  simpa using h

end Representation

/-- **The left-invariant vector fields of a unipotent group are locally nilpotent.** For every
tangent vector `d` at the identity of a unipotent group, every function on the group is killed by
a power of the left-invariant derivation of `d`. The characteristic is arbitrary, and the group
need not be reduced or of finite type. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (h : H) :
    ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0 := by
  -- The left-invariant derivation is the action of the tangent vector on the regular
  -- representation, and a tangent vector vanishes at `1`.
  have hd : (Bialgebra.leftInvariantDerivation d).toLinearMap =
      convolutionAction (R := k) (C := H) (M := H)
        (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H k).toLinearMap ∘ₗ d.toLinearMap)) :=
    LinearMap.ext fun x ↦ by simp [Bialgebra.leftInvariantDerivation_apply]
  have hone : (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H k).toLinearMap ∘ₗ
      d.toLinearMap)).ofConv 1 = 0 := by
    rw [ofConv_toConv, LinearMap.comp_apply, Derivation.coeFn_coe, d.map_one_eq_zero, map_zero]
  obtain ⟨n, hn⟩ := exists_pow_convolutionAction_apply_eq_zero hH hone h
  exact ⟨n, by rwa [← hd, pow_apply_eq_iterate] at hn⟩

/-- **The rational points of a unipotent group are locally unipotent.** Right translation by a
rational point `g` of a unipotent group is a locally unipotent automorphism of the coordinate
ring: every function is killed by a power of `ρ_g - 1`. The characteristic is arbitrary, and the
group need not be reduced or of finite type. -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero (g : WithConv (H →ₐ[k] k))
    (x : H) :
    ∃ n : ℕ, (((HopfAlgebra.rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0 := by
  -- Right translation is the action of the point on the regular representation, and the
  -- identity is the action of the counit.
  have hg : (HopfAlgebra.rightTranslationAlgHom g).toLinearMap - 1 =
      convolutionAction (R := k) (C := H) (M := H) (toConv g.ofConv.toLinearMap - 1) := by
    ext y
    simp [HopfAlgebra.rightTranslationAlgHom_apply_eq_tensorComponent]
  rw [hg]
  exact exists_pow_convolutionAction_apply_eq_zero hH (by simp) x

end unipotentCommHopfAlgProperty

end TauCeti
