/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Hom
public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
public import TauCeti.Algebra.Vertex.BetaGamma.Basic
public import TauCeti.Algebra.Vertex.StateFieldProduct
public import TauCeti.Algebra.Vertex.TensorProduct.Basic

/-!
# The Wakimoto homomorphism of `sl₂`

Let `M` be the beta-gamma system with one pair of fields `β(z)`, `γ(z)`
(`TauCeti.BetaGamma.formalVertexAxioms`), and let `π` be the Heisenberg vertex algebra of one boson
`b(z)` with `b(z) b(w) ∼ 2 (k + 2) / (z - w)²`, the Heisenberg vertex algebra of the form
`TauCeti.CurrentAlgebra.slTwoWakimotoForm k`. The **Wakimoto realization** of `sl₂` at level `k`
is given by the fields

`e(z) = β(z)`, `h(z) = -2 :γ(z)β(z): + b(z)`, `f(z) = -:γ(z)²β(z): + k ∂γ(z) + γ(z) b(z)`

of `M ⊗ π` (`TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra`). Their states
(`TauCeti.CurrentAlgebra.slTwoWakimotoCurrent`) satisfy the operator product expansion of the
affine currents of `sl₂` at level `κ = k tr`
(`TauCeti.CurrentAlgebra.isAffineCurrentMap_slTwoWakimotoCurrent`). By the universal property of
the affine vertex algebra they therefore define a morphism of formal vertex algebras
`V_κ(sl₂) → M ⊗ π`, the **Wakimoto homomorphism** (`TauCeti.CurrentAlgebra.slTwoWakimotoHom`).
The level is encoded, as in `TauCeti.CurrentAlgebra.IsAffineCurrentMap`, by an invariant form `Φ`
and a central value `a` with `a • Φ = -k tr`.

The level enters twice. The double pole of `h(z) h(w)` is the self-contraction `-4` of the
Cartan field `-2 :γβ:` plus the boson contraction `2 (k + 2)`, which is `2 k = k tr(h h)`; at the
critical level `k = -2` the boson is commutative. The derivative correction `k ∂γ` supplies the
double pole `k = k tr(e f)` of `e(z) f(w)`.

The products are computed with the explicit modes of the beta-gamma and boson fields, and the
operator product expansion is checked on the pairs `(e, e)`, `(e, h)`, `(e, f)`, `(h, h)`,
`(h, f)` and `(f, f)`; the remaining pairs follow by skew symmetry
(`TauCeti.CurrentAlgebra.IsAffineCurrentMap.of_basis`).

## Main definitions

* `TauCeti.CurrentAlgebra.slTwoWakimotoForm`: the form `2 (k + 2) x y` of the Wakimoto boson.
* `TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra`: the free field algebra `M ⊗ π`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoCurrent`: the Wakimoto states of `e`, `f` and `h`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoHom`: the Wakimoto homomorphism `V_κ(sl₂) → M ⊗ π`.

## Main results

* `TauCeti.CurrentAlgebra.isAffineCurrentMap_slTwoWakimotoCurrent`: the Wakimoto states satisfy
  the affine operator product expansion at level `k`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoHom_vacuumCurrentState`: the Wakimoto homomorphism sends
  the generating state `x₋₁|0⟩` to the Wakimoto state of `x`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §6.2, formula (6.2-3) and
  Theorem 6.2.1, for the Wakimoto realization of `sl₂`.
-/

public section

noncomputable section

open scoped VertexOperator TensorProduct
open MvPolynomial VertexOperator Finset TauCeti.BetaGamma

namespace TauCeti.CurrentAlgebra

variable {R : Type*} [CommRing R]

local notation "𝔐" => MvPolynomial (Unit × (ℕ ⊕ ℕ)) R
local notation "βF" => betaField (R := R) ()
local notation "γF" => gammaField (R := R) ()
local notation "JF" => normalOrder (gammaField (R := R) ()) (betaField (R := R) ())
local notation "J2F" => normalOrder (gammaField (R := R) ())
  (normalOrder (gammaField (R := R) ()) (betaField (R := R) ()))

/-- The beta variable `β₋₁₋ⱼ` of the beta-gamma system with one pair. -/
private abbrev xβ (j : ℕ) : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R := X ((), Sum.inl j)

/-- The gamma variable `γ₋ⱼ` of the beta-gamma system with one pair. -/
private abbrev xγ (j : ℕ) : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R := X ((), Sum.inr j)

/-! ### Modes of the beta-gamma fields -/

section BetaGamma

private theorem ncoeff_betaField_natCast_apply (j : ℕ) (p : 𝔐) :
    (βF[[(j : ℤ)]]) p = pderiv ((), Sum.inr j) p := by
  rw [ncoeff_betaField, betaMode_apply_of_nonneg _ (by omega), Int.toNat_natCast]

private theorem ncoeff_betaField_neg_apply (j : ℕ) (p : 𝔐) :
    (βF[[-(j : ℤ) - 1]]) p = xβ j * p := by
  rw [ncoeff_betaField, betaMode_apply_of_neg _ (by omega),
    show (-(-(j : ℤ) - 1) - 1).toNat = j by omega]

private theorem ncoeff_gammaField_natCast_apply (j : ℕ) (p : 𝔐) :
    (γF[[(j : ℤ)]]) p = -pderiv ((), Sum.inl j) p := by
  rw [ncoeff_gammaField, gammaMode_apply_of_pos _ (by omega),
    show ((j : ℤ) + 1 - 1).toNat = j by omega]

private theorem ncoeff_gammaField_neg_apply (j : ℕ) (p : 𝔐) :
    (γF[[-(j : ℤ) - 1]]) p = xγ j * p := by
  rw [ncoeff_gammaField, gammaMode_apply_of_nonpos _ (by omega),
    show (-(-(j : ℤ) - 1 + 1)).toNat = j by omega]

private theorem ncoeff_betaField_sub_apply (n i : ℕ) (p : 𝔐) :
    (βF[[(n : ℤ) - i - 1]]) p =
      if i < n then pderiv ((), Sum.inr (n - 1 - i)) p else xβ (i - n) * p := by
  split_ifs with h
  · rw [show (n : ℤ) - i - 1 = ((n - 1 - i : ℕ) : ℤ) by omega, ncoeff_betaField_natCast_apply]
  · rw [show (n : ℤ) - i - 1 = -((i - n : ℕ) : ℤ) - 1 by omega, ncoeff_betaField_neg_apply]

/-- The modes of a normal-ordered product with the gamma field on the left. -/
private theorem ncoeff_normalOrder_gammaField_apply (B : VertexOperator R 𝔐) (m : ℤ) (v : 𝔐)
    {P Q : ℕ} (hP : ∀ i : ℕ, P ≤ i → (B[[m + i]]) v = 0)
    (hQ : ∀ i : ℕ, Q ≤ i → pderiv ((), Sum.inl i) v = 0) :
    ((normalOrder γF B)[[m]]) v = ∑ i ∈ range P, xγ i * (B[[m + i]]) v -
      ∑ i ∈ range Q, (B[[m - i - 1]]) (pderiv ((), Sum.inl i) v) := by
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum γF B m v hP (Q := Q)
    (fun i hi ↦ by rw [ncoeff_gammaField_natCast_apply, hQ i hi, neg_zero])]
  simp only [ncoeff_gammaField_neg_apply]
  simp only [ncoeff_gammaField_natCast_apply, map_neg, sum_neg_distrib, sub_eq_add_neg]

/-- The nonnegative modes of the normal-ordered product `:γβ:`. -/
private theorem ncoeff_J_natCast_apply (n : ℕ) (v : 𝔐) {P Q : ℕ}
    (hP : ∀ i : ℕ, P ≤ i → pderiv ((), Sum.inr (n + i)) v = 0)
    (hQ : ∀ i : ℕ, Q ≤ i → pderiv ((), Sum.inl i) v = 0) :
    (JF[[(n : ℤ)]]) v = ∑ i ∈ range P, xγ i * pderiv ((), Sum.inr (n + i)) v -
      ∑ i ∈ range Q, if i < n then pderiv ((), Sum.inr (n - 1 - i)) (pderiv ((), Sum.inl i) v)
        else xβ (i - n) * pderiv ((), Sum.inl i) v := by
  rw [ncoeff_normalOrder_gammaField_apply _ _ _
    (fun i hi ↦ by rw [← Nat.cast_add, ncoeff_betaField_natCast_apply, hP i hi]) hQ]
  simp only [← Nat.cast_add, ncoeff_betaField_natCast_apply, ncoeff_betaField_sub_apply]

private theorem ncoeff_J_apply_γβ (n : ℕ) :
    (JF[[(n : ℤ)]]) (xγ 0 * xβ 0) = if n = 1 then -1 else 0 := by
  rw [ncoeff_J_natCast_apply n _ (P := 1) (Q := 1)
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega)
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega)]
  rcases n with _ | _ | n <;> simp [pderiv_X]
  ring

private theorem ncoeff_J_apply_γγβ (n : ℕ) :
    (JF[[(n : ℤ)]]) (xγ 0 ^ 2 * xβ 0) =
      if n = 0 then xγ 0 ^ 2 * xβ 0 else if n = 1 then -2 * xγ 0 else 0 := by
  rw [ncoeff_J_natCast_apply n _ (P := 1) (Q := 1)
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega)
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega)]
  rcases n with _ | _ | n <;> simp [pderiv_X]
  ring

private theorem ncoeff_J_apply_γ₁ (n : ℕ) :
    (JF[[(n : ℤ)]]) (xγ 1) = if n = 0 then xγ 1 else if n = 1 then xγ 0 else 0 := by
  rw [ncoeff_J_natCast_apply n _ (P := 2) (Q := 0)
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega) (fun i _ ↦ by simp [pderiv_X])]
  rcases n with _ | _ | n <;> simp [pderiv_X, Pi.single_apply, sum_range_succ]

private theorem ncoeff_J_apply_γ (n : ℕ) :
    (JF[[(n : ℤ)]]) (xγ 0) = if n = 0 then xγ 0 else 0 := by
  rw [ncoeff_J_natCast_apply n _ (P := 1) (Q := 0)
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega) (fun i _ ↦ by simp [pderiv_X])]
  rcases n with _ | n <;> simp [pderiv_X]

private theorem ncoeff_J_apply_γγ (n : ℕ) :
    (JF[[(n : ℤ)]]) (xγ 0 ^ 2) = if n = 0 then 2 * xγ 0 ^ 2 else 0 := by
  rw [ncoeff_J_natCast_apply n _ (P := 1) (Q := 0)
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega) (fun i _ ↦ by simp [pderiv_X])]
  rcases n with _ | n <;> simp [pderiv_X]
  ring

private theorem ncoeff_J_apply_one (n : ℕ) : (JF[[(n : ℤ)]]) (1 : 𝔐) = 0 := by
  rw [ncoeff_J_natCast_apply n _ (P := 0) (Q := 0) (fun i _ ↦ by simp) (fun i _ ↦ by simp)]
  simp

private theorem ncoeff_J_neg_one_apply_γγ :
    (JF[[-1]]) (xγ 0 ^ 2) = xγ 0 ^ 3 * xβ 0 + 2 * xγ 0 * xγ 1 := by
  rw [ncoeff_normalOrder_gammaField_apply _ _ _ (P := 2) (Q := 0) (fun i hi ↦ by
    rw [show (-1 : ℤ) + i = ((i - 1 : ℕ) : ℤ) by omega, ncoeff_betaField_natCast_apply]
    simp [pderiv_X, Pi.single_apply]; omega) (fun i _ ↦ by simp [pderiv_X])]
  simp [sum_range_succ, betaMode_apply_of_nonneg, betaMode_apply_of_neg, pderiv_X]
  ring

private theorem ncoeff_J2_apply_γγβ (n : ℕ) :
    (J2F[[(n : ℤ)]]) (xγ 0 ^ 2 * xβ 0) =
      if n = 0 then -4 * xγ 0 * xγ 1 else if n = 1 then -4 * xγ 0 ^ 2 else 0 := by
  rw [ncoeff_normalOrder_gammaField_apply _ _ _ (P := 2) (Q := 1)
    (fun i hi ↦ by
      rw [← Nat.cast_add, ncoeff_J_apply_γγβ, ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega)]
  rw [sum_range_succ, sum_range_one, sum_range_one, ← Nat.cast_add, ← Nat.cast_add,
    ncoeff_J_apply_γγβ, ncoeff_J_apply_γγβ]
  have hd : pderiv ((), Sum.inl 0) (xγ 0 ^ 2 * xβ 0 : 𝔐) = xγ 0 ^ 2 := by simp [pderiv_X]
  rw [hd]
  rcases n with _ | _ | n
  · rw [show ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = -1 by simp, ncoeff_J_neg_one_apply_γγ]
    simp
    ring
  · rw [show ((0 + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by simp, ncoeff_J_apply_γγ]
    simp
    ring
  · rw [show ((n + 1 + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      ncoeff_J_apply_γγ]
    simp

private theorem ncoeff_J2_apply_γ₁ (n : ℕ) :
    (J2F[[(n : ℤ)]]) (xγ 1) =
      if n = 0 then 2 * xγ 0 * xγ 1 else if n = 1 then xγ 0 ^ 2 else 0 := by
  rw [ncoeff_normalOrder_gammaField_apply _ _ _ (P := 2) (Q := 0)
    (fun i hi ↦ by
      rw [← Nat.cast_add, ncoeff_J_apply_γ₁, ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun i _ ↦ by simp [pderiv_X])]
  simp only [sum_range_succ, sum_range_zero, ← Nat.cast_add, ncoeff_J_apply_γ₁]
  rcases n with _ | _ | n <;> simp
  · ring
  · ring

private theorem ncoeff_J2_apply_γ (n : ℕ) :
    (J2F[[(n : ℤ)]]) (xγ 0) = if n = 0 then xγ 0 ^ 2 else 0 := by
  rw [ncoeff_normalOrder_gammaField_apply _ _ _ (P := 1) (Q := 0)
    (fun i hi ↦ by rw [← Nat.cast_add, ncoeff_J_apply_γ, ite_eq_right (by omega)])
    (fun i _ ↦ by simp [pderiv_X])]
  simp only [sum_range_succ, sum_range_zero, ← Nat.cast_add, ncoeff_J_apply_γ]
  rcases n with _ | n <;> simp
  ring

private theorem ncoeff_derivative_gammaField_natCast_apply (n : ℕ) (p : 𝔐) :
    ((derivative γF)[[(n : ℤ)]]) p = (n : R) • pderiv ((), Sum.inl (n - 1)) p := by
  rcases n with _ | n
  · simp [ncoeff_derivative]
  · rw [ncoeff_derivative, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
      LinearMap.smul_apply, ncoeff_gammaField_natCast_apply, smul_neg, ← neg_smul,
      ← Int.cast_smul_eq_zsmul R]
    simp

end BetaGamma

/-! ### The free field states -/

section Fields

variable [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)]

private theorem field_γβ :
    (BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field (xγ 0 * xβ 0) = JF := by
  have h := formalVertexAxioms_field_gammaMode_apply (R := R) () (-1) (xβ 0)
  rw [neg_add_cancel, gammaMode_apply_of_nonpos _ le_rfl, formalVertexAxioms_field_X_inl_zero,
    nthProduct_neg_one, normalOrderₗ_apply] at h
  simpa using h

private theorem field_γγβ :
    (BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field (xγ 0 ^ 2 * xβ 0) = J2F := by
  have h := formalVertexAxioms_field_gammaMode_apply (R := R) () (-1) (xγ 0 * xβ 0)
  rw [neg_add_cancel, gammaMode_apply_of_nonpos _ le_rfl, field_γβ, nthProduct_neg_one,
    normalOrderₗ_apply] at h
  rw [← h]
  simp only [neg_zero, Int.toNat_zero]
  ring_nf

private theorem field_γ₁ :
    (BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field (xγ 1) = derivative γF := by
  have h := (BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field_translation (xγ 0)
  simp only [BetaGamma.formalVertexAxioms_translation, Derivation.coeFn_coe, translation_X,
    formalVertexAxioms_field_X_inr_zero] at h
  simpa using h

end Fields

/-! ### The Wakimoto realization of `sl₂` -/

/-- The bilinear form `(x, y) ↦ 2 (k + 2) x y` on `R`. Its Heisenberg vertex algebra carries the
boson `b(z)` of the Wakimoto realization of `sl₂` at level `k`, with operator product expansion
`b(z) b(w) ∼ 2 (k + 2) / (z - w)²`. At the critical level `k = -2` it vanishes. -/
def slTwoWakimotoForm (k : R) : LinearMap.BilinForm R R := (2 * (k + 2)) • LinearMap.mul R R

@[simp]
theorem slTwoWakimotoForm_apply (k x y : R) : slTwoWakimotoForm k x y = 2 * (k + 2) * (x * y) := by
  simp [slTwoWakimotoForm]

theorem slTwoWakimotoForm_isSymm (k : R) : (slTwoWakimotoForm k).IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm x y]⟩

/-- The boson state `b₋₁|0⟩`. -/
private abbrev bos : HeisenbergFockSpace R R := SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1)

/-- The boson state `b₋₁|0⟩` in the tensor product, as an opaque element of the tensor product
ring, so that tensor expressions can be compared by `ring`. -/
private def bosT : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R := 1 ⊗ₜ bos

private theorem tmul_bos (m : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R) :
    m ⊗ₜ bos = Algebra.TensorProduct.includeLeft (S := R) m * bosT := by
  simp [bosT]

/-- The Wakimoto state of `e`: `β₋₁|0⟩`. -/
private abbrev stE : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R := xβ 0 ⊗ₜ 1

/-- The Wakimoto state of `h`: `-2 γ₀β₋₁|0⟩ + b₋₁|0⟩`. -/
private abbrev stH : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R :=
  (-2 : R) • ((xγ 0 * xβ 0) ⊗ₜ 1) + 1 ⊗ₜ bos

/-- The Wakimoto state of `f` at level `k`: `-γ₀²β₋₁|0⟩ + k γ₋₁|0⟩ + γ₀b₋₁|0⟩`. -/
private abbrev stF (k : R) : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R :=
  -((xγ 0 ^ 2 * xβ 0) ⊗ₜ 1) + k • (xγ 1 ⊗ₜ 1) + xγ 0 ⊗ₜ bos

/-- **The Wakimoto currents of `sl₂` at level `k`**: the linear map from `sl₂` to the beta-gamma
system tensored with a Heisenberg vertex algebra sending
`e ↦ β₋₁|0⟩`, `h ↦ -2 γ₀β₋₁|0⟩ + b₋₁|0⟩` and `f ↦ -γ₀²β₋₁|0⟩ + k γ₋₁|0⟩ + γ₀b₋₁|0⟩`, the
states of the fields `β(z)`, `-2 :γ(z)β(z): + b(z)` and
`-:γ(z)²β(z): + k ∂γ(z) + γ(z)b(z)`. Here `β₋₁|0⟩` and `γ₋ⱼ|0⟩` are the variables
`X ((), Sum.inl 0)` and `X ((), Sum.inr j)` of the beta-gamma system. -/
def slTwoWakimotoCurrent (k : R) :
    LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ[R]
      MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R :=
  (slFinTwoBasis R).constr R ![X ((), Sum.inl 0) ⊗ₜ 1,
    -((X ((), Sum.inr 0) ^ 2 * X ((), Sum.inl 0)) ⊗ₜ 1) + k • (X ((), Sum.inr 1) ⊗ₜ 1) +
      X ((), Sum.inr 0) ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1),
    (-2 : R) • ((X ((), Sum.inr 0) * X ((), Sum.inl 0)) ⊗ₜ 1) +
      1 ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1)]

/-- The Wakimoto currents on the standard basis `e, f, h` of `sl₂`. -/
theorem slTwoWakimotoCurrent_slFinTwoBasis (k : R) (i : Fin 3) :
    slTwoWakimotoCurrent k (slFinTwoBasis R i) = ![X ((), Sum.inl 0) ⊗ₜ 1,
      -((X ((), Sum.inr 0) ^ 2 * X ((), Sum.inl 0)) ⊗ₜ 1) + k • (X ((), Sum.inr 1) ⊗ₜ 1) +
        X ((), Sum.inr 0) ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1),
      (-2 : R) • ((X ((), Sum.inr 0) * X ((), Sum.inl 0)) ⊗ₜ 1) +
        1 ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1)] i :=
  (slFinTwoBasis R).constr_basis R _ i

variable [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)]

/-- **The Wakimoto free field algebra of `sl₂` at level `k`**: the tensor product of the
beta-gamma system with one pair and the Heisenberg vertex algebra of
`TauCeti.CurrentAlgebra.slTwoWakimotoForm k`. -/
def slTwoWakimotoAlgebra (k : R) :
    FormalVertexAxioms R (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R) :=
  BetaGamma.formalVertexAxioms.tensorProduct
    (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k))

/-! ### Products of the Wakimoto states -/

section Products

variable (k : R)

local notation "bF" => HeisenbergFockSpace.bosonField (slTwoWakimotoForm k) (1 : R)

private theorem vacuum_slTwoWakimotoAlgebra : (slTwoWakimotoAlgebra k).vacuum = 1 ⊗ₜ 1 := by
  simp [slTwoWakimotoAlgebra, FormalVertexAxioms.tensorProduct_vacuum]

private theorem field_tmul_one (p : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R) :
    (slTwoWakimotoAlgebra k).field (p ⊗ₜ 1) =
      ((BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field p).rTensor _ := by
  simpa [slTwoWakimotoAlgebra] using
    FormalVertexAxioms.tensorProduct_field_left (BetaGamma.formalVertexAxioms (R := R) (ι := Unit))
    (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k)) p

private theorem field_one_tmul_bos :
    (slTwoWakimotoAlgebra k).field (1 ⊗ₜ bos) = (bF).lTensor _ := by
  simpa [slTwoWakimotoAlgebra] using
    FormalVertexAxioms.tensorProduct_field_right (BetaGamma.formalVertexAxioms (R := R) (ι := Unit))
    (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k))
    bos

private theorem field_γ_tmul_bos :
    (slTwoWakimotoAlgebra k).field (xγ 0 ⊗ₜ bos) =
      normalOrder ((gammaField (R := R) ()).rTensor _) ((bF).lTensor _) := by
  simpa [slTwoWakimotoAlgebra] using
    FormalVertexAxioms.tensorProduct_field_tmul (BetaGamma.formalVertexAxioms (R := R) (ι := Unit))
    (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k))
    (xγ 0) bos

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_bF_natCast_apply_one (n : ℕ) :
    (bF[[(n : ℤ)]]) (1 : HeisenbergFockSpace R R) = 0 := by
  simp

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_bF_sub_one_apply_one (n : ℕ) :
    (bF[[(n : ℤ) - 1]]) (1 : HeisenbergFockSpace R R) = if n = 0 then bos else 0 := by
  rcases n with _ | n
  · simpa using HeisenbergFockSpace.ncoeff_neg_one_bosonField_one (slTwoWakimotoForm k) (1 : R)
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ncoeff_bF_natCast_apply_one]
    simp

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_bF_natCast_apply_bos (n : ℕ) :
    (bF[[(n : ℤ)]]) bos = if n = 1 then (2 * (k + 2)) • (1 : HeisenbergFockSpace R R) else 0 := by
  rw [HeisenbergFockSpace.ncoeff_natCast_bosonField_ι_single_zero]
  simp [Algebra.algebraMap_eq_smul_one]

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_rTensor_apply_tmul {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (F : VertexOperator R V) (n : ℤ) (v : V) (w : W) :
    ((F.rTensor W)[[n]]) (v ⊗ₜ w) = (F[[n]]) v ⊗ₜ w := by
  rw [ncoeff_rTensor, LinearMap.rTensor_tmul]

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_lTensor_apply_tmul {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (G : VertexOperator R W) (n : ℤ) (v : V) (w : W) :
    ((G.lTensor V)[[n]]) (v ⊗ₜ w) = v ⊗ₜ (G[[n]]) w := by
  rw [ncoeff_lTensor, LinearMap.lTensor_tmul]

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
/-- The modes of the field `γ(z) b(z)` of `γ₀b₋₁|0⟩`. -/
private theorem ncoeff_N_apply (n : ℕ) (q : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)
    (r : HeisenbergFockSpace R R) {P Q : ℕ} (hP : ∀ i : ℕ, P ≤ i → (bF[[(n : ℤ) + i]]) r = 0)
    (hQ : ∀ i : ℕ, Q ≤ i → pderiv ((), Sum.inl i) q = 0) :
    ((normalOrder ((gammaField (R := R) ()).rTensor _) ((bF).lTensor _))[[(n : ℤ)]]) (q ⊗ₜ r) =
      ∑ i ∈ range P, (xγ i * q) ⊗ₜ (bF[[(n : ℤ) + i]]) r -
        ∑ i ∈ range Q, pderiv ((), Sum.inl i) q ⊗ₜ (bF[[(n : ℤ) - i - 1]]) r := by
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum _ _ _ _ (P := P) (Q := Q)
    (fun i hi ↦ by rw [ncoeff_lTensor_apply_tmul, hP i hi, TensorProduct.tmul_zero])
    (fun i hi ↦ by rw [ncoeff_rTensor_apply_tmul, ncoeff_gammaField_natCast_apply, hQ i hi,
      neg_zero, TensorProduct.zero_tmul])]
  simp only [ncoeff_rTensor_apply_tmul, ncoeff_lTensor_apply_tmul]
  simp only [ncoeff_gammaField_neg_apply]
  simp only [ncoeff_gammaField_natCast_apply, TensorProduct.neg_tmul, sum_neg_distrib,
    sub_eq_add_neg]

private theorem ncoeff_E_E (n : ℕ) :
    (((slTwoWakimotoAlgebra k).field stE)[[(n : ℤ)]]) stE = 0 := by
  simp only [field_tmul_one, ncoeff_rTensor_apply_tmul, formalVertexAxioms_field_X_inl_zero,
    ncoeff_betaField_natCast_apply]
  simp [pderiv_X]

private theorem ncoeff_E_H (n : ℕ) :
    (((slTwoWakimotoAlgebra k).field stE)[[(n : ℤ)]]) stH =
      if n = 0 then -((2 : R) • stE) else 0 := by
  simp only [field_tmul_one, map_add, map_smul, ncoeff_rTensor_apply_tmul,
    formalVertexAxioms_field_X_inl_zero, ncoeff_betaField_natCast_apply]
  rcases n with _ | n
  · simp
    module
  · simp [pderiv_X]

private theorem ncoeff_E_F (n : ℕ) :
    (((slTwoWakimotoAlgebra k).field stE)[[(n : ℤ)]]) (stF k) =
      if n = 0 then stH else if n = 1 then k • (slTwoWakimotoAlgebra k).vacuum else 0 := by
  simp only [field_tmul_one, map_add, map_neg, map_smul, ncoeff_rTensor_apply_tmul,
    formalVertexAxioms_field_X_inl_zero, ncoeff_betaField_natCast_apply,
    vacuum_slTwoWakimotoAlgebra]
  rcases n with _ | _ | n <;> simp [pderiv_X]
  simp only [TensorProduct.smul_tmul']
  simp only [← Algebra.TensorProduct.includeLeft_apply (S := R), Algebra.smul_def,
    map_mul, map_neg, map_ofNat]
  ring

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_N_apply_γγβ (n : ℕ) :
    ((normalOrder ((gammaField (R := R) ()).rTensor _) ((bF).lTensor _))[[(n : ℤ)]])
      ((xγ 0 ^ 2 * xβ 0 : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R) ⊗ₜ (1 : HeisenbergFockSpace R R)) =
        -((xγ 0 ^ 2) ⊗ₜ (if n = 0 then bos else 0)) := by
  rw [ncoeff_N_apply k n _ _ (P := 0) (Q := 1)
    (fun i _ ↦ by rw [← Nat.cast_add, ncoeff_bF_natCast_apply_one])
    (fun i hi ↦ by simp [pderiv_X, Pi.single_apply]; omega)]
  simp only [sum_range_zero, sum_range_one, zero_sub, Nat.cast_zero, sub_zero,
    ncoeff_bF_sub_one_apply_one]
  simp [pderiv_X]

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_N_apply_γ₁ (n : ℕ) :
    ((normalOrder ((gammaField (R := R) ()).rTensor _) ((bF).lTensor _))[[(n : ℤ)]])
      (xγ 1 ⊗ₜ (1 : HeisenbergFockSpace R R)) = 0 := by
  rw [ncoeff_N_apply k n _ _ (P := 0) (Q := 0)
    (fun i _ ↦ by rw [← Nat.cast_add, ncoeff_bF_natCast_apply_one])
    (fun i _ ↦ by simp [pderiv_X])]
  simp

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem ncoeff_N_apply_γ_bos (n : ℕ) :
    ((normalOrder ((gammaField (R := R) ()).rTensor _) ((bF).lTensor _))[[(n : ℤ)]])
      (xγ 0 ⊗ₜ bos) = if n = 0 then (2 * (k + 2)) • ((xγ 1 * xγ 0) ⊗ₜ 1)
        else if n = 1 then (2 * (k + 2)) • ((xγ 0 * xγ 0) ⊗ₜ 1) else 0 := by
  rw [ncoeff_N_apply k n _ _ (P := 2) (Q := 0)
    (fun i hi ↦ by rw [← Nat.cast_add, ncoeff_bF_natCast_apply_bos, ite_eq_right (by omega)])
    (fun i _ ↦ by simp [pderiv_X])]
  simp only [sum_range_succ, sum_range_zero, zero_add, sub_zero, ← Nat.cast_add,
    ncoeff_bF_natCast_apply_bos]
  rcases n with _ | _ | n <;> simp [TensorProduct.tmul_smul]

private theorem ncoeff_H_H (n : ℕ) :
    (((slTwoWakimotoAlgebra k).field stH)[[(n : ℤ)]]) stH =
      if n = 1 then (2 * k) • (slTwoWakimotoAlgebra k).vacuum else 0 := by
  simp only [field_tmul_one, field_one_tmul_bos, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, ncoeff_rTensor_apply_tmul, ncoeff_lTensor_apply_tmul,
    field_γβ, ncoeff_J_apply_γβ, ncoeff_J_apply_one, ncoeff_bF_natCast_apply_one,
    ncoeff_bF_natCast_apply_bos, vacuum_slTwoWakimotoAlgebra]
  rcases n with _ | _ | n <;> simp
  simp only [TensorProduct.smul_tmul']
  simp only [← Algebra.TensorProduct.includeLeft_apply (S := R), Algebra.smul_def,
    map_mul, map_add, map_neg, map_ofNat, map_one, AlgHom.commutes]
  ring

private theorem ncoeff_H_F (n : ℕ) :
    (((slTwoWakimotoAlgebra k).field stH)[[(n : ℤ)]]) (stF k) =
      if n = 0 then -((2 : R) • stF k) else 0 := by
  simp only [field_tmul_one, field_one_tmul_bos, map_add, map_neg, map_smul, Pi.add_apply,
    Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, ncoeff_rTensor_apply_tmul,
    ncoeff_lTensor_apply_tmul, field_γβ, ncoeff_J_apply_γγβ, ncoeff_J_apply_γ₁, ncoeff_J_apply_γ,
    ncoeff_bF_natCast_apply_one, ncoeff_bF_natCast_apply_bos]
  rcases n with _ | _ | n <;> simp
  all_goals
    simp only [TensorProduct.smul_tmul']
    simp only [tmul_bos, ← Algebra.TensorProduct.includeLeft_apply (S := R), Algebra.smul_def,
      map_mul, map_add, map_neg, map_pow, map_ofNat, AlgHom.commutes]
    ring

private theorem ncoeff_F_F (n : ℕ) :
    (((slTwoWakimotoAlgebra k).field (stF k))[[(n : ℤ)]]) (stF k) = 0 := by
  simp only [field_tmul_one, field_γ_tmul_bos, map_add, map_neg, map_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, ncoeff_rTensor_apply_tmul, field_γγβ, field_γ₁, ncoeff_J2_apply_γγβ,
    ncoeff_J2_apply_γ₁, ncoeff_J2_apply_γ, ncoeff_derivative_gammaField_natCast_apply,
    ncoeff_N_apply_γγβ, ncoeff_N_apply_γ₁,
    ncoeff_N_apply_γ_bos]
  rcases n with _ | _ | n <;> simp
  all_goals
    simp only [TensorProduct.smul_tmul']
    simp only [tmul_bos, ← Algebra.TensorProduct.includeLeft_apply (S := R), Algebra.smul_def,
      map_mul, map_add, map_neg, map_pow, map_ofNat, AlgHom.commutes]
    ring

end Products

/-! ### The Wakimoto homomorphism -/

omit [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)] [HasUniqueDiv (HeisenbergFockSpace R R)]
  [HasUniqueDiv (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R)] in
private theorem traceForm_slFinTwoBasis (i j : Fin 3) :
    LieAlgebra.SpecialLinear.traceForm R (Fin 2) (slFinTwoBasis R i) (slFinTwoBasis R j) =
      ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2] ] i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The products of the Wakimoto states of the basis `e, h, f` of `sl₂`, in this order. -/
private theorem ncoeff_slTwoWakimotoCurrent {Φ : LinearMap.BilinForm R
      (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {a k : R}
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) {i j : Fin 3} (hij : i ≤ j)
    (n : ℕ) :
    let b := (slFinTwoBasis R).reindex (Equiv.swap 1 2)
    (((slTwoWakimotoAlgebra k).field (slTwoWakimotoCurrent k (b i)))[[(n : ℤ)]])
        (slTwoWakimotoCurrent k (b j)) =
      if n = 0 then slTwoWakimotoCurrent k ⁅b i, b j⁆
      else if n = 1 then -(a * Φ (b i) (b j)) • (slTwoWakimotoAlgebra k).vacuum else 0 := by
  have hΦ (i j : Fin 3) : a * Φ (slFinTwoBasis R i) (slFinTwoBasis R j) =
      -(k * ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2] ] i j) := by
    have h := LinearMap.congr_fun₂ hk (slFinTwoBasis R i) (slFinTwoBasis R j)
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
      traceForm_slFinTwoBasis] at h
    exact h
  have hφ (i : Fin 3) : slTwoWakimotoCurrent k (slFinTwoBasis R i) = ![stE, stF k, stH] i :=
    slTwoWakimotoCurrent_slFinTwoBasis k i
  have heh : ⁅slFinTwoBasis R 0, slFinTwoBasis R 2⁆ = -((2 : R) • slFinTwoBasis R 0) := by
    rw [← lie_skew, lie_slFinTwoBasis_two_zero]
  intro b
  have hb0 : b 0 = slFinTwoBasis R 0 := by
    rw [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by decide)
      (by decide)]
  have hb1 : b 1 = slFinTwoBasis R 2 := by
    rw [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have hb2 : b 2 = slFinTwoBasis R 1 := by
    rw [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
    simp only [Fin.reduceLE, Fin.isValue] at hij <;>
    simp only [hb0, hb1, hb2, lie_self, heh, lie_slFinTwoBasis_zero_one,
      lie_slFinTwoBasis_two_one, hΦ, map_neg, map_smul, map_zero, hφ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ncoeff_E_E, ncoeff_E_H, ncoeff_E_F, ncoeff_H_H, ncoeff_H_F, ncoeff_F_F]
  all_goals rcases n with _ | _ | n <;> simp [mul_comm k]

/-- **The Wakimoto currents of `sl₂` satisfy the affine operator product expansion** at level `k`,
for any form `Φ` and central value `a` with `a • Φ = -k tr`: with `κ(x, y) = k tr(x y)`,
`J^x(z) J^y(w) ∼ κ(x, y) / (z - w)² + J^{[x, y]}(w) / (z - w)`. -/
theorem isAffineCurrentMap_slTwoWakimotoCurrent
    {Φ : LinearMap.BilinForm R (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {a k : R}
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) :
    IsAffineCurrentMap Φ a (slTwoWakimotoAlgebra k) (slTwoWakimotoCurrent k) := by
  have hs : (a • Φ).IsSymm := by
    rw [hk]
    exact ⟨fun x y ↦ by simp [LieAlgebra.SpecialLinear.traceForm_comm R (Fin 2) x y]⟩
  refine IsAffineCurrentMap.of_basis ((slFinTwoBasis R).reindex (Equiv.swap 1 2)) hs
    (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun i j hij n hn ↦ ?_)
  · simpa only [Nat.cast_zero, ↓reduceIte] using ncoeff_slTwoWakimotoCurrent hk hij 0
  · simpa only [Nat.cast_one, one_ne_zero, ↓reduceIte] using ncoeff_slTwoWakimotoCurrent hk hij 1
  · lift n to ℕ using by omega
    simpa only [show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte] using
      ncoeff_slTwoWakimotoCurrent hk hij n

section Hom

variable [HasUniqueDiv R] {Φ : LinearMap.BilinForm R (LieAlgebra.SpecialLinear.sl (Fin 2) R)}
  {hΦ : Φ.lieInvariant (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {hΦs : Φ.IsSymm} {a : R}
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

variable (hΦ hΦs) in
/-- **The Wakimoto homomorphism of `sl₂`** (Frenkel, Theorem 6.2.1 for `sl₂`): the morphism of
formal vertex algebras from the affine vertex algebra of `sl₂` at level `k`, given by a form `Φ`
and central value `a` with `a • Φ = -k tr`, to the Wakimoto free field algebra, sending each
generating state `x₋₁|0⟩` to its Wakimoto current. -/
def slTwoWakimotoHom (k : R) (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).Hom (slTwoWakimotoAlgebra k) :=
  vacuumVertexLift (isAffineCurrentMap_slTwoWakimotoCurrent hk) hΦ hΦs

/-- The Wakimoto homomorphism sends `x₋₁|0⟩` to the Wakimoto current of `x`. -/
@[simp]
theorem slTwoWakimotoHom_vacuumCurrentState (k : R)
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (x : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    slTwoWakimotoHom hΦ hΦs k hk (vacuumCurrentState Φ hΦ hΦs a x) = slTwoWakimotoCurrent k x :=
  vacuumVertexLift_vacuumCurrentState _ x

end Hom

end TauCeti.CurrentAlgebra
