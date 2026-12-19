/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification

import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.GroupTheory.Commutator.Twist

/-!
# Surjectivity of the mod `n` Galois action is a property of the `j`-invariant

Let `E` be an elliptic curve over a field `K`, let `Ω` be a separably closed extension of `K` and
let `n` be invertible in `Ω`. The group of `K`-automorphisms of `Ω` acts on the `n`-torsion `E[n]`
of `E` over `Ω` (`WeierstrassCurve.torsionGaloisAction`), and one asks whether every additive
automorphism of `E[n]` arises in this way; for `K = ℚ`, `Ω` an algebraic closure of `ℚ` and
`n = p` prime this is surjectivity of the mod `p` representation onto `GL₂(𝔽_p)`.

This file shows that the answer depends only on the `j`-invariant of `E` when `j ≠ 0, 1728`
(`WeierstrassCurve.surjective_torsionGaloisAction_iff_of_j_eq`). An isomorphism over `K`
transports the Galois action (`WeierstrassCurve.surjective_torsionGaloisAction_smul_iff`), and
for a separable quadratic extension `L/K` the Galois action on the twist `Eᴸ[n]` is that on `E[n]`
multiplied by the quadratic character of `L/K`
(`WeierstrassCurve.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map`). Since `E[n]` is
isomorphic to `ℤ/nℤ × ℤ/nℤ`, the sign `-1` is a central commutator in its automorphism group, so
twisting by a sign character does not change surjectivity
(`MonoidHom.surjective_iff_of_inv_mul_mem_center_inf_commutator`). This holds for every `n`
invertible in `Ω`, including `n = 2` and `n = 3`.

## Main results

* `WeierstrassCurve.surjective_torsionGaloisAction_smul_iff`: surjectivity of the Galois action
  on `n`-torsion is invariant under isomorphism over `K`.
* `WeierstrassCurve.surjective_torsionGaloisAction_quadraticTwist_iff`: it is invariant under
  quadratic twist by a separable quadratic extension.
* `WeierstrassCurve.surjective_torsionGaloisAction_iff_of_j_eq`: two elliptic curves over `K`
  with the same `j`-invariant `j ≠ 0, 1728` have surjective Galois actions on their `n`-torsion
  simultaneously.

## References

* E. Lemos, *Some cases of Serre's uniformity problem*, Math. Z. 292 (2019), §2, proof of
  Theorem 1.1.
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. 15 (1972), 259–331, §5.
-/

public section

open Subgroup Algebra.IsQuadraticExtension

namespace WeierstrassCurve

variable {K : Type*} [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω] [DecidableEq Ω]

/-- **Surjectivity of the Galois action on torsion is invariant under isomorphism over `K`.** The
change of variables `C` is defined over `K`, so the isomorphism `(C • W)(Ω) ≃ W(Ω)` it induces
commutes with every `K`-automorphism of `Ω`. -/
theorem surjective_torsionGaloisAction_smul_iff (W : WeierstrassCurve K) (C : VariableChange K)
    (n : ℤ) :
    Function.Surjective ((C • W).torsionGaloisAction (K := Ω) n) ↔
      Function.Surjective (W.torsionGaloisAction (K := Ω) n) := by
  set e :=
    AddEquiv.toMultiplicative (AddAut.congr ((W.pointEquivVariableChange Ω C).torsionByCongr n))
  have he : W.torsionGaloisAction (K := Ω) n =
      e.toMonoidHom.comp ((C • W).torsionGaloisAction (K := Ω) n) := by
    ext σ P
    simp [e, AddAut.congr_apply]
  rw [he, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, EquivLike.comp_surjective]

/-- **Surjectivity of the Galois action on torsion is invariant under quadratic twist.** For a
separable quadratic extension `L/K` inside the separably closed field `Ω`, and `n` invertible in
`Ω`, the `K`-automorphisms of `Ω` act on the `n`-torsion of the twist `Eᴸ` through all additive
automorphisms exactly when they do so on the `n`-torsion of `E`. -/
theorem surjective_torsionGaloisAction_quadraticTwist_iff [IsSepClosed Ω] (E : WeierstrassCurve K)
    [E.IsElliptic] (L : Type*) [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L] [Algebra L Ω] [IsScalarTower K L Ω] {n : ℕ} (hn : (n : Ω) ≠ 0) :
    Function.Surjective ((E.quadraticTwist L).torsionGaloisAction (K := Ω) n) ↔
      Function.Surjective (E.torsionGaloisAction (K := Ω) n) := by
  set φ := (E.quadraticTwistPointEquiv L Ω).torsionByCongr n
  set e := AddEquiv.toMultiplicative (AddAut.congr φ)
  set f := E.torsionGaloisAction (K := Ω) n
  set f' := e.toMonoidHom.comp ((E.quadraticTwist L).torsionGaloisAction (K := Ω) n)
  -- transported to `E[n]`, the action on the twist is the action on `E` times the character
  have hf' (σ : Ω ≃ₐ[K] Ω) (P : AddSubgroup.torsionBy (E⁄Ω).toAffine.Point n) :
      (Multiplicative.toAdd (f' σ) P : (E⁄Ω).toAffine.Point) =
        (quadraticCharacter K L (σ.restrictNormal L) : ℤ) •
          (Multiplicative.toAdd (f σ) P : (E⁄Ω).toAffine.Point) := by
    simp [f, f', e, φ, AddAut.congr_apply,
      quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map]
  -- `E[n] ≅ ℤ/nℤ × ℤ/nℤ`, so negation is a central commutator of its additive automorphisms
  obtain ⟨eB⟩ : Nonempty (AddSubgroup.torsionBy (E⁄Ω).toAffine.Point n ≃+ ZMod n × ZMod n) := by
    convert (E⁄Ω).torsion_addEquiv_prod n hn
  rw [← EquivLike.comp_surjective _ e, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.coe_comp]
  refine (MonoidHom.surjective_iff_of_inv_mul_mem_center_inf_commutator (f := f) (f' := f')
    fun σ ↦ ?_).symm
  rcases Int.units_eq_one_or (quadraticCharacter K L (σ.restrictNormal L)) with h | h
  · have : f' σ = f σ := by
      apply Multiplicative.toAdd.injective
      ext P
      simp [hf', h]
    rw [this, inv_mul_cancel]
    exact one_mem _
  · have : f' σ = f σ * Multiplicative.ofAdd (AddEquiv.neg _) := by
      apply Multiplicative.toAdd.injective
      ext P
      simp [hf', h]
    rw [this, inv_mul_cancel_left]
    exact mem_inf.2 ⟨AddAut.ofAdd_neg_mem_center _, AddAut.ofAdd_neg_mem_commutator eB⟩

/-- **Surjectivity of the Galois action on torsion depends only on the `j`-invariant**, away from
`j = 0, 1728`. Two elliptic curves over `K` with the same `j`-invariant `j ≠ 0, 1728` are
isomorphic over `K` or quadratic twists of one another, so for every `n` invertible in a separable
closure `Ω` of `K` the `K`-automorphisms of `Ω` act on the `n`-torsion of one through all
additive automorphisms exactly when they do so on the `n`-torsion of the other. -/
theorem surjective_torsionGaloisAction_iff_of_j_eq [IsSepClosure K Ω] {E E' : WeierstrassCurve K}
    [E.IsElliptic] [E'.IsElliptic] (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728) (hj : E'.j = E.j)
    {n : ℕ} (hn : (n : Ω) ≠ 0) :
    Function.Surjective (E'.torsionGaloisAction (K := Ω) n) ↔
      Function.Surjective (E.torsionGaloisAction (K := Ω) n) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  rcases E.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq (Ω := Ω) hj₀ hj₁₇₂₈ E' hj with
    ⟨C, hC⟩ | ⟨L, _, C, hC⟩
  · rw [← surjective_torsionGaloisAction_smul_iff Ω E' C, hC]
  · rw [← surjective_torsionGaloisAction_smul_iff Ω E' C, hC,
      surjective_torsionGaloisAction_quadraticTwist_iff Ω E L hn]

end WeierstrassCurve
