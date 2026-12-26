/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.Algebra.Module.Torsion.ZMod
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint

import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.GroupTheory.Index.Two
import TauCeti.LinearAlgebra.SpecialLinearGroup

/-!
# Large mod `p` image is invariant under the quadratic twists `B_t`

Let `E` be an elliptic curve over a field `K` of characteristic other than `2`, let `t ∈ K` with
`d = Ψ₂Sq(t) ≠ 0`, and let `B_t = E.quadraticTwistAt t` be the quadratic twist of `E` by `d`, the
twist `h(t) y² = h(x)` of `E : y² = h(x)`. Let `Ω` be an extension of `K` containing a square
root `s` of `d`, for instance a separable closure of `K`. Over `Ω` the twist becomes isomorphic
to `E` (`WeierstrassCurve.quadraticTwistAtPointEquiv`), and on `n`-torsion this is a
`ZMod n`-linear isomorphism `B_t[n] ≃ E[n]` (`AddEquiv.torsionByZModLinearEquiv`). A
`K`-automorphism `σ` of `Ω` sends `s` to `±s`. The isomorphism commutes with the Galois actions
when `σ s = s`, and anticommutes with them when `σ s = -s`: the mod `n` representation of `B_t` is
that of `E` twisted by the quadratic character of `K(√d) / K`.

The main result is that, for every prime `p`, the image of the Galois action on `B_t[p]` contains
the special linear group of `B_t[p]` exactly when the image of the Galois action on `E[p]` contains
that of `E[p]`. This is the theorem
`range_toGeneralLinearGroup_le_range_asGroupHom_torsionGaloisRepresentation_quadraticTwistAt_iff`
of the namespace `WeierstrassCurve`.
For `p` odd, the two actions agree, through the isomorphism, on the stabilizer of `s`, a subgroup of
index at most two, and `SL(E[p])` has no subgroup of index two, even for `p = 3` where it is
solvable (`Subgroup.index_specialLinearGroup_ne_two`). So its image lies in the image of the
stabilizer as soon as it lies in the image of the whole group
(`TauCeti.range_le_map_of_index_dvd_two`). For `p = 2` the twist does not change the action at
all, as `-P = P` on `E[2]`.

This is how the large image of `E[p]` given by Serre's open image theorem passes to every member
`B_t` of the family of quadratic twists of `E` with a marked point of abscissa `t`.

## Main results

* `WeierstrassCurve.quadraticTwistAtPointEquiv_torsionGaloisRepresentation_of_apply_eq` and
  `WeierstrassCurve.quadraticTwistAtPointEquiv_torsionGaloisRepresentation_of_apply_eq_neg`:
  the isomorphism `B_t[n] ≃ₗ[ZMod n] E[n]` induced by `quadraticTwistAtPointEquiv` commutes with an
  automorphism fixing the square root, and anticommutes with one negating it.
* `range_toGeneralLinearGroup_le_range_asGroupHom_torsionGaloisRepresentation_quadraticTwistAt_iff`:
  in the namespace `WeierstrassCurve`, the mod `p` image of `B_t` contains `SL(B_t[p])` exactly
  when the mod `p` image of `E` contains `SL(E[p])`.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026,
  Lemma 8.2, p. 22: the residual image of `E` passes to the quadratic twists `B_t`.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.§2.
-/

public section

namespace WeierstrassCurve

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [NeZero (2 : K)]
  (E : WeierstrassCurve K) {t : K} {s : Ω}

/-! ### The isomorphism of torsion and the Galois actions -/

/-- `quadraticTwistAtPointEquiv` depends on the square root only through its value. -/
private theorem quadraticTwistAtPointEquiv_congr (ht : E.Ψ₂Sq.eval t ≠ 0) {s₁ s₂ : Ω}
    (h : s₁ = s₂) (hs₁ : s₁ ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t))
    (hs₂ : s₂ ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t)) :
    E.quadraticTwistAtPointEquiv t ht hs₁ = E.quadraticTwistAtPointEquiv t ht hs₂ := by
  subst h
  rfl

/-- **The isomorphism commutes with an automorphism fixing the square root**: if `σ s = s`, then
the restriction `B_t[n] ≃ₗ[ZMod n] E[n]` of `quadraticTwistAtPointEquiv` intertwines the Galois
actions of `σ` on the torsion of the twist and of `E`. -/
theorem quadraticTwistAtPointEquiv_torsionGaloisRepresentation_of_apply_eq
    (ht : E.Ψ₂Sq.eval t ≠ 0) (hs : s ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t)) {n : ℕ}
    {σ : Ω ≃ₐ[K] Ω} (hσ : σ s = s)
    (P : AddSubgroup.torsionBy ((E.quadraticTwistAt t)⁄Ω).toAffine.Point (n : ℤ)) :
    (E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n
        ((E.quadraticTwistAt t).torsionGaloisRepresentation Ω n σ P) =
      E.torsionGaloisRepresentation Ω n σ
        ((E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n P) := by
  apply Subtype.ext
  rw [coe_torsionGaloisRepresentation_apply, AddEquiv.coe_torsionByZModLinearEquiv_apply,
    AddEquiv.coe_torsionByZModLinearEquiv_apply, coe_torsionGaloisRepresentation_apply,
    map_quadraticTwistAtPointEquiv]
  exact DFunLike.congr_fun (quadraticTwistAtPointEquiv_congr E ht hσ.symm hs _) _

/-- **The isomorphism anticommutes with an automorphism negating the square root**: if
`σ s = -s`, then the restriction `B_t[n] ≃ₗ[ZMod n] E[n]` of `quadraticTwistAtPointEquiv` carries
the Galois action of `σ` on the torsion of the twist to minus its action on the torsion of `E`. -/
theorem quadraticTwistAtPointEquiv_torsionGaloisRepresentation_of_apply_eq_neg
    (ht : E.Ψ₂Sq.eval t ≠ 0) (hs : s ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t)) {n : ℕ}
    {σ : Ω ≃ₐ[K] Ω} (hσ : σ s = -s)
    (P : AddSubgroup.torsionBy ((E.quadraticTwistAt t)⁄Ω).toAffine.Point (n : ℤ)) :
    (E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n
        ((E.quadraticTwistAt t).torsionGaloisRepresentation Ω n σ P) =
      -E.torsionGaloisRepresentation Ω n σ
        ((E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n P) := by
  apply Subtype.ext
  rw [AddSubgroup.coe_neg, AddEquiv.coe_torsionByZModLinearEquiv_apply,
    coe_torsionGaloisRepresentation_apply, coe_torsionGaloisRepresentation_apply,
    AddEquiv.coe_torsionByZModLinearEquiv_apply, map_quadraticTwistAtPointEquiv,
    ← neg_eq_iff_eq_neg]
  exact (quadraticTwistAtPointEquiv_neg_root_apply ht hs _).symm.trans
    (DFunLike.congr_fun (quadraticTwistAtPointEquiv_congr E ht hσ.symm _ _) _)

/-! ### Large image -/

/-- The action of `σ` on the torsion of the twist, transported to `E[n]` along
the restriction of `quadraticTwistAtPointEquiv` to `n`-torsion. -/
private theorem congrLinearEquiv_asGroupHom_apply (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t)) (n : ℕ) (σ : Ω ≃ₐ[K] Ω)
    (P : AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (n : ℤ)) :
    (LinearMap.GeneralLinearGroup.congrLinearEquiv
        ((E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n)
        (((E.quadraticTwistAt t).torsionGaloisRepresentation Ω n).asGroupHom σ) :
          _ →ₗ[ZMod n] _) P =
      (E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n
        ((E.quadraticTwistAt t).torsionGaloisRepresentation Ω n σ
          (((E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n).symm P)) := by
  simp [Representation.asGroupHom_apply]

/-- On the stabilizer of the square root, the action on the torsion of the twist, transported to
`E[n]`, is the action on `E[n]`. -/
private theorem eqOn_stabilizer (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t)) (n : ℕ) :
    Set.EqOn (E.torsionGaloisRepresentation Ω n).asGroupHom
      ((LinearMap.GeneralLinearGroup.congrLinearEquiv
        ((E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv n)).toMonoidHom.comp
          ((E.quadraticTwistAt t).torsionGaloisRepresentation Ω n).asGroupHom)
      (MulAction.stabilizer (Ω ≃ₐ[K] Ω) s) := by
  intro σ hσ
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hσ
  refine Units.ext <| LinearMap.ext fun P ↦ ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, congrLinearEquiv_asGroupHom_apply,
    quadraticTwistAtPointEquiv_torsionGaloisRepresentation_of_apply_eq E ht hs hσ,
    LinearEquiv.apply_symm_apply, Representation.asGroupHom_apply]

/-- On `2`-torsion, the action on the torsion of the twist, transported to `E[2]`, is the action
on `E[2]`: every automorphism fixes or negates the square root, and `-P = P` on `E[2]`. -/
private theorem comp_eq_of_two (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t)) :
    (LinearMap.GeneralLinearGroup.congrLinearEquiv
        ((E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv 2)).toMonoidHom.comp
          ((E.quadraticTwistAt t).torsionGaloisRepresentation Ω 2).asGroupHom =
      (E.torsionGaloisRepresentation Ω 2).asGroupHom := by
  ext σ P
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, congrLinearEquiv_asGroupHom_apply,
    Representation.asGroupHom_apply]
  rcases σ.apply_eq_or_eq_neg_of_sq_eq hs with h | h
  · rw [quadraticTwistAtPointEquiv_torsionGaloisRepresentation_of_apply_eq E ht hs h,
      LinearEquiv.apply_symm_apply]
  · rw [quadraticTwistAtPointEquiv_torsionGaloisRepresentation_of_apply_eq_neg E ht hs h,
      LinearEquiv.apply_symm_apply, ← neg_one_smul (ZMod 2), ZMod.neg_eq_self_mod_two, one_smul]

/-- **Large mod `p` image is invariant under the twist at `t`.** Let `E` be an elliptic curve over
a field `K` of characteristic other than `2`, `t ∈ K` with `Ψ₂Sq(t) ≠ 0`, `Ω` an extension of `K`
containing a square root `s` of `Ψ₂Sq(t)` and `p` a prime. The image of the Galois action of the
`K`-automorphisms of `Ω` on the `p`-torsion of the twist `E.quadraticTwistAt t` contains its
special linear group exactly when the image of the Galois action on the `p`-torsion of `E`
contains the special linear group of `E[p]`. -/
theorem
    range_toGeneralLinearGroup_le_range_asGroupHom_torsionGaloisRepresentation_quadraticTwistAt_iff
    [E.IsElliptic]
    (ht : E.Ψ₂Sq.eval t ≠ 0) (hs : s ^ 2 = algebraMap K Ω (E.Ψ₂Sq.eval t)) (p : ℕ)
    [Fact p.Prime] :
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p)
        (V := AddSubgroup.torsionBy ((E.quadraticTwistAt t)⁄Ω).toAffine.Point (p : ℤ))).range ≤
      ((E.quadraticTwistAt t).torsionGaloisRepresentation Ω p).asGroupHom.range ↔
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p)
        (V := AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (p : ℤ))).range ≤
      (E.torsionGaloisRepresentation Ω p).asGroupHom.range := by
  -- transport the left side to `E[p]` along the isomorphism `B_t[p] ≃ E[p]` given by `s`
  rw [← SpecialLinearGroup.range_toGeneralLinearGroup_le_range_comp_congrLinearEquiv_iff
    ((E.quadraticTwistAtPointEquiv t ht hs).torsionByZModLinearEquiv p)]
  rcases eq_or_ne p 2 with rfl | hp
  · rw [comp_eq_of_two E ht hs]
  -- for odd `p`, `SL(E[p])` has no subgroup of index two
  have : NeZero (2 : ZMod p) := ⟨by
    rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)⟩
  have : Finite (AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (p : ℤ)) :=
    (E⁄Ω).toAffine.finite_torsionBy (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  exact (TauCeti.range_le_range_iff_of_eqOn_of_index_dvd_two
    Subgroup.index_specialLinearGroup_ne_two
    (TauCeti.index_stabilizer_dvd_two_of_sq_eq (F := K) hs) (eqOn_stabilizer E ht hs p)).symm

end WeierstrassCurve
