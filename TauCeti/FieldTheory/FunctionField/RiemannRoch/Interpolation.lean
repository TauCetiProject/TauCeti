/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Residue

/-!
# Interpolation at a place by quotients of functions of a Riemann–Roch space

Let `E` be a divisor of a function field `F / k`, and let `P` be a place with `deg E < deg P`. All
nonzero functions of `L(E)` have the same order at `P`, so their quotients have residues there. If
moreover `deg P < 2 ℓ(E)`, every unit of the residue field of `P` is the residue of such a quotient.

In genus `g` Riemann's inequality `deg E + 1 - g ≤ ℓ(E)`
(`TauCeti.Divisor.degree_add_one_sub_genus_le_dim`) gives the second condition if
`deg P < 2 (deg E + 1 - g)`.

## Main results

* `TauCeti.exists_residueUnit_div_eq_of_degree_lt_two_mul_dim`: a unit of the residue field of `P`
  is the residue of a quotient of two functions of `L(E)`.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Interpolation at a place.** Let `E` be a divisor and `P` a place with
`deg E < deg P < 2 ℓ(E)`. Then every unit of the residue field of `P` is the residue of a quotient
of two functions of `L(E)`. -/
theorem exists_residueUnit_div_eq_of_degree_lt_two_mul_dim (hF : IsFunctionField k F)
    {E : Divisor k F} {P : Place k F} (hP : Divisor.degree E < P.degree)
    (hP' : P.degree < 2 * Divisor.dim E) (u : P.ResidueFieldˣ) :
    ∃ f h : Fˣ, (f : F) ∈ riemannRochSpace E ∧ (h : F) ∈ riemannRochSpace E ∧
      ∃ hfh : P.ord ((f / h : Fˣ) : F) = 0, P.residueUnit (f / h) hfh = u := by
  have := finiteDimensional_riemannRochSpace hF E
  have := P.finiteDimensional_residueField hF
  -- The values at `P` of the functions of `L(E)`, multiplied by a suitable function `t`, form a
  -- subspace of dimension `ℓ(E)` of the residue field, because `L(E - P) = 0`.
  obtain ⟨D, rfl⟩ : ∃ D, E = D + WeilDivisor.ofPoint P := ⟨E - WeilDivisor.ofPoint P, by simp⟩
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq (D.coeff P + 1)
  let φ := residueEval D P ht
  have hD : riemannRochSpace D = ⊥ := riemannRochSpace_eq_bot_of_degree_neg hF (by
    rw [Divisor.degree_add, Divisor.degree_ofPoint] at hP
    omega)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, ker_residueEval ht ht0, hD, Submodule.comap_bot,
      Submodule.ker_subtype]
  -- The residue field has dimension `deg P < 2 ℓ(E)`, so this subspace meets its multiple by `u`.
  let ψ := φ.coprod (-(LinearMap.mulLeft k (u : P.ResidueField)).comp φ)
  have hψ : LinearMap.ker ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, ← Divisor.dim_def, ← P.degree_eq_finrank]
    omega)
  obtain ⟨⟨f, h⟩, hfh, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hψ
  have hfh : φ f = u * φ h := by
    simpa [ψ, ← sub_eq_add_neg, sub_eq_zero] using hfh
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hne (Prod.ext (hφ (by simpa using hfh)) rfl)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hh0 (hφ (by simpa using hfh.symm))
  have hf0' : (f : F) ≠ 0 := by simpa using hf0
  have hh0' : (h : F) ≠ 0 := by simpa using hh0
  have hord : P.ord ((.mk0 f hf0' / .mk0 h hh0' : Fˣ) : F) = 0 := by
    rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, P.ord_div hf0' hh0',
      ord_eq_neg_coeff_of_mem_riemannRochSpace_of_degree_lt hF hf0' f.property hP,
      ord_eq_neg_coeff_of_mem_riemannRochSpace_of_degree_lt hF hh0' h.property hP, sub_self]
  refine ⟨_, _, f.property, h.property, hord, Units.ext ?_⟩
  have hint {x : F} (hx0 : x ≠ 0) (hx : x ∈ riemannRochSpace (D + WeilDivisor.ofPoint P)) :
      t * x ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_mul ht0 hx0, ht,
      ord_eq_neg_coeff_of_mem_riemannRochSpace_of_degree_lt hF hx0 hx hP]
    simp
  refine mul_right_cancel₀ ((map_ne_zero_iff φ hφ).2 hh0) (Eq.trans ?_ hfh)
  rw [residueEval_apply ht f (hint hf0' f.property), residueEval_apply ht h (hint hh0' h.property),
    P.coe_residueUnit, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, Units.val_div_eq_div_val, Units.val_mk0]
  field_simp

end TauCeti
