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

Let `E` be an effective divisor of a function field `F / k`, and let `P` be a place with
`deg E < deg P`. The nonzero functions of `L(E)` have order zero at `P`. If moreover
`deg P < 2 ℓ(E)`, every unit of the residue field of `P` is the value of a quotient of two such
functions.

In genus `g` Riemann's inequality `deg E + 1 - g ≤ ℓ(E)`
(`TauCeti.Divisor.degree_add_one_sub_genus_le_dim`) gives the second condition if
`deg P < 2 (deg E + 1 - g)`.

## Main results

* `TauCeti.exists_residueUnit_eq_mul_of_degree_lt_two_mul_dim`: a unit of the residue field of `P`
  is the value of a quotient of two functions of `L(E)`.
-/

public section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Interpolation at a place.** Let `E` be an effective divisor and `P` a place with
`deg E < deg P < 2 ℓ(E)`. Then every unit of the residue field of `P` is the value of a quotient of
two functions of `L(E)`. -/
theorem exists_residueUnit_eq_mul_of_degree_lt_two_mul_dim (hF : IsFunctionField k F)
    {E : Divisor k F} (hE : 0 ≤ E) {P : Place k F} (hP : Divisor.degree E < P.degree)
    (hP' : P.degree < 2 * Divisor.dim E) (u : P.ResidueFieldˣ) :
    ∃ f h : Fˣ, (f : F) ∈ riemannRochSpace E ∧ (h : F) ∈ riemannRochSpace E ∧
      ∃ (hf : P.ord (f : F) = 0) (hh : P.ord (h : F) = 0),
        P.residueUnit f hf = u * P.residueUnit h hh := by
  have := finiteDimensional_riemannRochSpace hF E
  have := P.finiteDimensional_residueField hF
  have hord {f : F} (hf : f ∈ riemannRochSpace E) : P.ord f = 0 :=
    ord_eq_zero_of_mem_riemannRochSpace_of_degree_lt hF hE hf hP
  let φ : riemannRochSpace E →ₗ[k] P.ResidueField :=
    (Place.filtrationResidue (P := P) (s := 1) (a := 0) (by simp)).comp
      (Submodule.inclusion fun _ hf ↦ P.mem_filtration_zero_iff.2
        (mem_integers_of_mem_riemannRochSpace_of_degree_lt hF hE hf hP))
  have hφ {f : riemannRochSpace E} (hf : φ f = 0) : f = 0 := by
    by_contra hf0
    have := (P.mem_filtration_iff_le_ord (by simpa using hf0)).1
      ((Place.filtrationResidue_eq_zero_iff _ one_ne_zero _).1 hf)
    rw [Submodule.coe_inclusion, hord f.property] at this
    omega
  -- The values of the functions of `L(E)` form a subspace of dimension `ℓ(E)` of the residue field,
  -- which has dimension `deg P < 2 ℓ(E)`. So this subspace meets its multiple by `u`.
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
  refine ⟨.mk0 f (by simpa using hf0), .mk0 h (by simpa using hh0), f.property, h.property,
    hord f.property, hord h.property, Units.ext ?_⟩
  simpa [φ] using hfh

end TauCeti
