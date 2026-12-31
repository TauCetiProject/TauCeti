/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Analysis.AbsoluteValue.Place
import TauCeti.NumberTheory.NumberField.PlacesOver.ValuationSubring

/-!
# Finite places given by `p`-adic embeddings

Let `L` be a field algebraic over `ℚ`, of finite or infinite degree. A finite place `w` of `L` over
a prime number `p` is `x ↦ ‖e x‖` for an embedding `e : L →+* ℚ_pᵃˡᵍ`. This is the `p`-adic
counterpart of the description of the infinite places by complex embeddings
(`AbsoluteValue.Place.exists_forall_apply_eq_norm`). It reduces questions about `w` to questions
about a subfield of `ℚ_pᵃˡᵍ`.

## Main results

* `AbsoluteValue.Place.exists_forall_apply_eq_norm_padicAlgCl`: every finite place of `L` over `p`
  is given by an embedding in `ℚ_pᵃˡᵍ`.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, §8.
-/

public section

namespace AbsoluteValue.Place

variable {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] {p : ℕ} [Fact p.Prime]

/-- **Finite places are given by `p`-adic embeddings.** A place `w` of an algebraic extension `L`
of `ℚ` that restricts to the `p`-adic absolute value on `ℚ` is `x ↦ ‖e x‖` for an embedding
`e : L →+* PadicAlgCl p`. -/
theorem exists_forall_apply_eq_norm_padicAlgCl {w : Place L}
    (hw : w.val.under ℚ = Rat.AbsoluteValue.padic p) :
    ∃ e : L →+* PadicAlgCl p, ∀ x, w x = ‖e x‖ := by
  -- extend `w` to an algebraic closure `M` of `L`, which is Galois over `ℚ`
  let M := AlgebraicClosure L
  have : Algebra.IsAlgebraic ℚ M := .trans ℚ L M
  have : IsAlgClosure ℚ M := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ M := IsAlgClosure.isGalois ℚ M
  obtain ⟨u, rfl⟩ := w.exists_under_eq (L := M)
  -- compare it with the place of `M` given by some embedding in `PadicAlgCl p`
  let φ : M →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  have hφ : ((NormedField.toAbsoluteValue (PadicAlgCl p)).comp φ.toRingHom.injective).under ℚ =
      Rat.AbsoluteValue.padic p :=
    (AbsoluteValue.under_rat_comp _ _).trans (PadicAlgCl.under_rat_toAbsoluteValue p)
  let u₀ : Place M := ⟨(NormedField.toAbsoluteValue (PadicAlgCl p)).comp φ.toRingHom.injective,
    hφ ▸ Rat.AbsoluteValue.IsStandard.padic p⟩
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_under_eq (K := ℚ) (w := u₀) (w' := u) <| by
    rw [val_under, AbsoluteValue.under_under] at hw
    refine val_injective ?_
    rw [val_under, val_under, hw]
    exact hφ
  refine ⟨(φ : M →+* PadicAlgCl p).comp ((σ⁻¹ : M ≃ₐ[ℚ] M) : M →+* M) |>.comp (algebraMap L M),
    fun x ↦ ?_⟩
  rw [under_apply, ← hσ]
  rfl

end AbsoluteValue.Place
