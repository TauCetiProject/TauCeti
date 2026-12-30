/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.Langlands.WeylTwist
public import TauCeti.RepresentationTheory.Langlands.Pseudoroot.RootDatum
import Mathlib.Algebra.CharP.Two
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Checks for pseudoroots

* For `GL₂` over `ℚ` and `q = 4`, the point `a = diag(1/2, 2)` is a pseudoroot. For the scalar
  `z = 2` the point `a z` is fixed by the twisted action, but it is not a pseudoroot.
* When the action and the cocycle are trivial, `1/2` is a pseudoroot for `4`.
* The parameter of evaluation at the twisted orbit of `θ`, with respect to a pseudoroot `a`, is the
  ordinary orbit of `a⁻¹ θ`.
* For a torus, `1` is a pseudoroot. In general `1` is a pseudoroot only if `Σ(q) = 1`.
* Over a reduced semiring of characteristic two, if `q` is the image of a natural number, then `1`
  is the only pseudoroot.
-/

public section

open RootPairing TauCeti TauCeti.GeneralLinear TauCeti.Examples.WeylTwist

namespace TauCeti.Examples.Pseudoroot

section Rational

/-- The sum of the positive roots of `GL₂`, as a cocharacter of the dual torus. -/
noncomputable abbrev sigma : ULift.{0} (Fin 2) →₀ ℤ :=
  twoWeylVector (diagonalRootDatum.{0} 2) (diagonalRootBase 1)

/-- The unit `2` of `ℚ`. -/
abbrev two : ℚˣ := .mk0 2 (by norm_num)

/-- The unit `4` of `ℚ`. -/
abbrev four : ℚˣ := .mk0 4 (by norm_num)

/-- The point `diag(1/2, 2)` of the dual torus of `GL₂`. -/
noncomputable def a : Multiplicative (ULift.{0} (Fin 2) → ℤ) →* ℚˣ :=
  ((diagonalRootDatum.{0} 2).flip.cocharacterHom sigma two)⁻¹

/-- The scalar point `diag(2, 2)` of the dual torus of `GL₂`. -/
noncomputable def z : Multiplicative (ULift.{0} (Fin 2) → ℤ) →* ℚˣ :=
  (diagonalRootDatum.{0} 2).flip.cocharacterHom (Finsupp.equivFunOnFinite.symm 1) two

example : a x₁ = two⁻¹ ∧ a x₂ = two := by
  constructor <;>
  · rw [a, _root_.inv_apply, cocharacterHom_apply, flip_toLinearMap, LinearMap.flip_apply,
      toLinearMap_twoWeylVector_diagonalRootBase_apply]
    simp [x₁, x₂, Pi.single_apply]

theorem z_x₁ : z x₁ = two := by
  simp [z, x₁, SplitTorus.dotPairing_apply, Finsupp.sum_fintype]

example : z x₂ = two := by
  simp [z, x₂, SplitTorus.dotPairing_apply, Finsupp.sum_fintype]

/-- The point `diag(1/2, 2)` is a pseudoroot of `GL₂` for `q = 4`. -/
theorem isPseudoroot_a :
    IsPseudoroot ((diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) four)
      ((diagonalRootDatum.{0} 2).flip.cocharacterHom sigma four) a :=
  isPseudoroot_of_sq_eq _ _ (Units.ext (by norm_num))

/-- The scalar point is invariant under the Weyl group. -/
theorem dualAction_z (w : (diagonalRootDatum.{0} 2).weylGroup) :
    (diagonalRootDatum.{0} 2).weylCoweightAction.dualAction ℚˣ w z = z := by
  have h : Finsupp.equivFunOnFinite.symm 1 ∈ (diagonalRootDatum.{0} 2).corootKer :=
    mem_corootKer.mpr fun i ↦ by rw [diagonalRootDatum_coroot'_apply]; simp
  rw [z, dualAction_weylCoweightAction_cocharacterHom,
    weylGroup_smul_eq_self_of_mem_corootKer h]

/-- **The square condition is needed**: `diag(1/2, 2) • 2` is fixed by the twisted action, but it is
not a pseudoroot. -/
example : (∀ w, ((diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) four).affineAction w
      (a * z) = a * z) ∧
    ¬ IsPseudoroot ((diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) four)
      ((diagonalRootDatum.{0} 2).flip.cocharacterHom sigma four) (a * z) := by
  refine ⟨fun w ↦ ?_, fun h ↦ ?_⟩
  · rw [isPseudoroot_a.eq_smul_one, CrossedCocycle.affineAction_smul_mul,
      CrossedCocycle.affineAction_one_apply, dualAction_z]
  · have h := congr((($((isPseudoroot_a.mul_iff.mp h).1) x₁ : ℚˣ) : ℚ))
    rw [_root_.pow_apply, z_x₁] at h
    norm_num at h

end Rational

/-- For the trivial action and the trivial cocycle, `1/2` is a pseudoroot for `4`. -/
example : IsPseudoroot (1 : CrossedCocycle ((1 : Unit →* MulAut (Multiplicative ℤ)).dualAction ℚˣ))
    (zpowersHom ℚˣ four) (zpowersHom ℚˣ two⁻¹) where
  sq_eq := by
    ext
    norm_num
  affineAction_eq _ := by simp

/-- **The parameter with respect to a pseudoroot `a`**: the character of the algebra of twisted
invariants given by evaluation at the twisted orbit of `θ` has as parameter the ordinary orbit of
`a⁻¹ * θ`. -/
example {Γ X k : Type*} [Group Γ] [Finite Γ] [CommGroup X] [Field k] [IsAlgClosed k]
    {α : Γ →* MulAut X} {c : CrossedCocycle (α.dualAction kˣ)} {s a : X →* kˣ}
    (h : IsPseudoroot c s a) (θ : X →* kˣ) :
    CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul h.eq_smul_one
        (c.evalAffineOrbit (Quotient.mk'' θ)) =
      Quotient.mk'' (a⁻¹ * θ) := by
  simp

section General

variable {ι M N k : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base)

omit [Finite ι] in
/-- For a torus, `1` is a pseudoroot. -/
example [IsEmpty ι] [CommMonoid k] (q : kˣ) :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q) 1 :=
  isPseudoroot_one_of_isEmpty P b q

/-- If `Σ(q) ≠ 1`, then `1` fails the square condition. -/
example [CommMonoid k] (q : kˣ) (hq : P.flip.cocharacterHom (twoWeylVector P b) q ≠ 1) :
    ¬ IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q) 1 :=
  fun h ↦ hq (by simpa using h.sq_eq)

/-- Over a reduced semiring of characteristic two, if `q` is the image of a natural number, then `1`
is the only pseudoroot. -/
example [CommSemiring k] [IsReduced k] [CharP k 2] (q : kˣ) {n : ℕ} (hq : (q : k) = n)
    (a : Multiplicative N →* kˣ) :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q) a ↔ a = 1 := by
  have := CharP.nontrivial_of_char_ne_one (R := k) (v := 2) (by decide)
  obtain rfl : q = 1 := Units.ext (by
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · exact absurd hq (by simp [CharTwo.two_eq_zero])
    · simp [hq, CharTwo.two_eq_zero])
  have h := P.isPseudoroot_of_sq_eq b (one_pow 2 : (1 : kˣ) ^ 2 = 1)
  rw [map_one, inv_one] at h
  rw [map_one]
  exact ⟨fun h' ↦ h'.eq_of_charTwo h, fun h' ↦ h' ▸ h⟩

end General

end TauCeti.Examples.Pseudoroot
