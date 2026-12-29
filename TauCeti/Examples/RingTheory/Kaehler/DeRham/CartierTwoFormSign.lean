/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism
public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Lift
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Polynomial.Basic

/-!
# Local two-form sign check for Katz's `p`-curvature congruence

Over `B = 𝔽₃[x, y]` with `P = ∂_x`, `Q = 0`, and `τ = dx ∧ dy`, `ℱ(τ) = x² y² dx ∧ dy`,
`L_P² (ι_P (ℱ(τ))) = 2 y² dy`, and `ℱ(ι_P τ) = y² dy`. Thus `L_P² (ι_P (ℱ(τ))) + ℱ(ι_P τ) = 0`,
whereas flipping the sign leaves `y² dy`, whose de Rham cohomology class is nonzero.

## Main results

* `TauCeti.Examples.CartierTwoFormSign.sum_eq_zero`: `L_P² (ι_P (ℱ(τ))) + ℱ(ι_P τ) = 0`.
* `TauCeti.Examples.CartierTwoFormSign.sub_ne_exact`: flipping the sign gives a non-exact class.
-/

public section
open scoped KaehlerDifferential
open MvPolynomial _root_.ExteriorAlgebra TauCeti.KaehlerDeRham
namespace TauCeti.Examples.CartierTwoFormSign

/-- The polynomial ring `𝔽₃[x, y]`. -/
abbrev B := MvPolynomial (Fin 2) (ZMod 3)
/-- The coordinate `x` in `𝔽₃[x, y]`. -/
noncomputable abbrev x : B := X (0 : Fin 2)
/-- The coordinate `y` in `𝔽₃[x, y]`. -/
noncomputable abbrev y : B := X (1 : Fin 2)
/-- The `1`-form `dx` in `Ω•(𝔽₃[x, y] / 𝔽₃)`. -/
noncomputable def dx : _root_.ExteriorAlgebra B Ω[B⁄ZMod 3] := ι B (KaehlerDifferential.D _ B x)
/-- The `1`-form `dy` in `Ω•(𝔽₃[x, y] / 𝔽₃)`. -/
noncomputable def dy : _root_.ExteriorAlgebra B Ω[B⁄ZMod 3] := ι B (KaehlerDifferential.D _ B y)
/-- The coordinate Cartier lift `ℱ` on `Ω•(𝔽₃[x, y] / 𝔽₃)`. -/
noncomputable def lift :
    _root_.ExteriorAlgebra B Ω[B⁄ZMod 3] →+* _root_.ExteriorAlgebra B Ω[B⁄ZMod 3] :=
  cartierLift (R := ZMod 3) (p := 3) (KaehlerDifferential.mvPolynomialBasis (ZMod 3) (Fin 2)) X
/-- Contraction along `∂_x` on `Ω•(𝔽₃[x, y] / 𝔽₃)`. -/
noncomputable def contr : Module.End B (_root_.ExteriorAlgebra B Ω[B⁄ZMod 3]) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄ZMod 3]))
    (pderiv (R := ZMod 3) (0 : Fin 2)).liftKaehlerDifferential
/-- Lie derivative along `∂_x` on `Ω•(𝔽₃[x, y] / 𝔽₃)`. -/
noncomputable def lie : Module.End (ZMod 3) (_root_.ExteriorAlgebra B Ω[B⁄ZMod 3]) :=
  (pderiv (R := ZMod 3) (0 : Fin 2)).deRhamLieDeriv (R := ZMod 3) fun _ ↦ by simp

/-- `L_{∂_x}² (ι_{∂_x} (ℱ(dx ∧ dy))) = 2 y² dy` in `Ω•(𝔽₃[x, y] / 𝔽₃)`. -/
theorem lie_sq_contr_lift : lie^[2] (contr (lift (dx * dy))) = (2 : B) • (y ^ 2 • dy) := by
  have hlift : lift (dx * dy) = (x ^ 2 * y ^ 2) • (dx * dy) := by
    rw [lift, map_mul, dx, dy]
    simp only [x, y, ← KaehlerDifferential.mvPolynomialBasis_apply, cartierLift_ι_basis,
      Algebra.smul_def, map_mul, mul_assoc, Nat.reduceSub]
    rw [← mul_assoc (ι B _), ← Algebra.commutes, mul_assoc]
  have h1 : contr ((x ^ 2 * y ^ 2) • (dx * dy)) = (x ^ 2 * y ^ 2) • dy := by
    rw [LinearMap.map_smul, contr, dx, dy, CliffordAlgebra.contractLeft_ι_mul]; simp [x, y]
  have hsmul : ∀ f : B, lie (f • dy) = pderiv (R := ZMod 3) (0 : Fin 2) f • dy := fun f ↦ by
    simp [lie, dy, y, Derivation.deRhamLieDeriv_smul, Derivation.deRhamLieDeriv_ι,
      Derivation.kaehlerLieDeriv_D]
  rw [hlift, h1, Function.iterate_succ_apply', Function.iterate_one, hsmul, hsmul]
  have hp : pderiv (R := ZMod 3) (0 : Fin 2)
      (pderiv (R := ZMod 3) (0 : Fin 2) (x ^ 2 * y ^ 2)) = 2 * y ^ 2 := by simp [x, y]; ring
  rw [hp, mul_smul]

/-- `ℱ(ι_{∂_x} (dx ∧ dy)) = y² dy` in `Ω•(𝔽₃[x, y] / 𝔽₃)`. -/
theorem lift_contr : lift (contr (dx * dy)) = y ^ 2 • dy := by
  have h1 : contr (dx * dy) = dy := by
    rw [contr, dx, dy, CliffordAlgebra.contractLeft_ι_mul]; simp [x, y]
  rw [h1, lift, dy]
  simp only [y, ← KaehlerDifferential.mvPolynomialBasis_apply, cartierLift_ι_basis]

/-- `L_{∂_x}² (ι_{∂_x} (ℱ(dx ∧ dy))) + ℱ(ι_{∂_x} (dx ∧ dy)) = 0`. -/
theorem sum_eq_zero : lie^[2] (contr (lift (dx * dy))) + lift (contr (dx * dy)) = 0 := by
  rw [lie_sq_contr_lift, lift_contr]
  nth_rw 2 [← one_smul B (y ^ 2 • dy)]
  have h21 : (2 : B) + 1 = 0 := by
    rw [show (2 : B) + 1 = ((3 : ℕ) : B) by norm_num, CharP.cast_eq_zero]
  rw [← add_smul, h21, zero_smul]

/-- Flipping the sign leaves `y² dy`, whose de Rham cohomology class is nonzero. -/
theorem sub_ne_exact :
    ∃ h : lie^[2] (contr (lift (dx * dy))) - lift (contr (dx * dy)) ∈
        (isDGAlgebra (ZMod 3) B).cycles,
      (Submodule.Quotient.mk ⟨_, h⟩ : (isDGAlgebra (ZMod 3) B).Cohomology) ≠ 0 := by
  have heq : lie^[2] (contr (lift (dx * dy))) - lift (contr (dx * dy)) = y ^ 2 • dy := by
    rw [lie_sq_contr_lift, lift_contr]; nth_rw 2 [← one_smul B (y ^ 2 • dy)]
    rw [← sub_smul]; norm_num
  refine ⟨heq.symm ▸ pow_smul_ι_D_mem_cycles (R := ZMod 3) y 2, fun h0 ↦ ?_⟩
  have hne := (mvPolynomialCohomologyBasis 3 (ZMod 3) (Fin 2)).ne_zero (0, {1})
  rw [mvPolynomialCohomologyBasis_apply] at hne
  have h1 : mvPolynomialFormBasis (ZMod 3) (Fin 2) (0, {1}) = dy := by simp [dy, y]
  rw [← mvPolynomialFormBasis_apply, h1, dy, inverseCartier_ι_D] at hne
  exact hne ((congrArg Submodule.Quotient.mk (Subtype.ext heq)).symm.trans h0)
end TauCeti.Examples.CartierTwoFormSign
