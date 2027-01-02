/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.AffineGroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight

/-!
# The Hodge–Tate cocharacter of a sum of powers of the cyclotomic character

Let `χ` be the cyclotomic character and let `ρ` be the representation
`ℚ_p(w 0) ⊕ ⋯ ⊕ ℚ_p(w (n - 1))` on `ℚ_pⁿ`, so that `ρ g` is the diagonal matrix with entries
`χ(j g) ^ w i`. Its Hodge–Tate cocharacter in `GLₙ` is `t ↦ diag(t ^ w 0, …, t ^ w (n - 1))`, in the
same ordered basis. For `ℚ_p ⊕ ℚ_p(1)` it is `t ↦ diag(1, t)`. This checks the sign of
`PadicComplex.IsHodgeTateCocharacter` and that it does not only record the multiset of weights.

## Main results

* `TauCeti.isHodgeTateCocharacter_weightCocharacter`: the Hodge–Tate cocharacter of a sum of powers
  of the cyclotomic character.
* `TauCeti.isHodgeTateCocharacter_padic_add_padic_one`: the case of `ℚ_p ⊕ ℚ_p(1)`.
-/

public section

open Filter Topology PadicComplex

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

attribute [local instance] GeneralLinear.standardComodule

/-- The Hodge–Tate cocharacter of `ℚ_p(w 0) ⊕ ⋯ ⊕ ℚ_p(w (n - 1))` is
`t ↦ diag(t ^ w 0, …, t ^ w (n - 1))`. -/
theorem isHodgeTateCocharacter_weightCocharacter (hj : Set.range j ∈ 𝓝 1) {n : ℕ} (w : Fin n → ℤ)
    {ρ : Representation ℚ_[p] Γ (Fin n → ℚ_[p])}
    (hρ : ∀ᶠ g in comap j (𝓝 1), ∀ v i, ρ g v i =
      (((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv ^ w i : ℤ_[p]ˣ) : ℤ_[p]) :
        ℚ_[p]) * v i) :
    IsHodgeTateCocharacter (H := GeneralLinear.coordinateHopfAlgebra ℚ_[p] n) j ρ
      ((GeneralLinear.weightCocharacter w).baseChangeCocharacter ℂ_[p]) := by
  refine isHodgeTateCocharacter_baseChangeCocharacter hj _ fun m v hv ↦ ?_
  filter_upwards [hρ] with g hg
  funext i
  rw [hg, Pi.smul_apply, smul_eq_mul]
  -- The coordinates of a vector of weight `m` vanish outside the `i` with `w i = m`.
  have hvi := congrFun (BialgHom.cocharacterWeightProj_of_mem _ hv) i
  rw [GeneralLinear.cocharacterWeightProj_weightCocharacter_apply] at hvi
  split_ifs at hvi with hi
  · rw [hi]
  · rw [← hvi, mul_zero, mul_zero]

/-- The Hodge–Tate cocharacter of `ℚ_p ⊕ ℚ_p(1)` is `t ↦ diag(1, t)`. -/
theorem isHodgeTateCocharacter_padic_add_padic_one (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation ℚ_[p] Γ (Fin 2 → ℚ_[p])}
    (hρ : ∀ g v, ρ g v = ![v 0,
      (((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        v 1]) :
    IsHodgeTateCocharacter (H := GeneralLinear.coordinateHopfAlgebra ℚ_[p] 2) j ρ
      ((GeneralLinear.weightCocharacter ![0, 1]).baseChangeCocharacter ℂ_[p]) :=
  isHodgeTateCocharacter_weightCocharacter hj _ <| Eventually.of_forall fun g v i ↦ by
    fin_cases i <;> simp [hρ]

end TauCeti
