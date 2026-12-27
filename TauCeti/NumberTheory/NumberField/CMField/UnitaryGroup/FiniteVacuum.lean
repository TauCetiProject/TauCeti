/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.LatticeVacuum
public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data

/-!
# The finite Heisenberg datum of Weil data and its lattice vacuum

Let `E` be a CM field with Weil data `(j, α, υ)`, finite adeles `𝔸_f` and integral finite adeles
`Ô`, let `ψ₀(z) = ψ_f(j α (conj α) z)` be the character of `𝔸_f` for which `Ô` is self-dual
(`TauCeti.WeilData.selfDualAddChar`), `c₀ = (1 − j⁻¹)/2` and `semi(z) = ψ₀(½ c₀ z* z)` the
semicharacter on `𝔸_fⁿ` (`TauCeti.WeilData.semichar`). This file defines the Heisenberg datum
and the vacuum of the reproducing model at the finite places:

* the **finite Heisenberg datum** `β_f(x, y) = ψ₀(½ y* x)` on `𝔸_fⁿ`
  (`TauCeti.WeilData.finiteDatum`). It is the finite part `ψ_f(½ j · y* x)` of the adelic
  Heisenberg datum read in the finite coordinates `x = α z`
  (`TauCeti.finiteHeisenbergDatum_smul_smul`);
* the **finite vacuum** `e_f`, equal to `semi(z)` for `z ∈ Ôⁿ` and to `0` otherwise
  (`TauCeti.WeilData.finiteVacuum`).

The main result is that `e_f` is a vacuum for `β_f` and every translation-invariant measure giving
`Ôⁿ` mass one (`TauCeti.WeilData.isVacuum_finiteVacuum`), so that the reproducing model of `β_f`
and `e_f` is defined. It is an instance of the abstract lattice vacuum
`TauCeti.HeisenbergDatum.isVacuum_indicator`, with two arithmetic inputs:

* **self-duality of `Ôⁿ`** for `β_f²` (`TauCeti.WeilData.forall_finiteDatum_sq_eq_one_iff`),
  which reduces to the self-duality of `Ô` for `ψ₀`
  (`TauCeti.WeilData.forall_selfDualAddChar_mul_eq_one_iff`) on the vectors `u eᵢ`, `u ∈ Ô`;
* the **semicharacter law** `semi(a + b) = semi(a) semi(b) β_f(a, b)` on `Ôⁿ`
  (`TauCeti.WeilData.semichar_add_of_forall_mem`), with its form off `Ôⁿ`
  (`TauCeti.WeilData.semichar_mul_semichar_mul_finiteDatum_mul_semichar`).

## Main definitions

* `TauCeti.WeilData.finiteDatum`: the Heisenberg datum `ψ₀(½ y* x)` on `𝔸_fⁿ`.
* `TauCeti.WeilData.finiteVacuum`: the extension by zero of the semicharacter on `Ôⁿ`.

## Main results

* `TauCeti.WeilData.finiteDatum_apply`: `β_f(x, y) = ψ₀(½ y* x)`.
* `TauCeti.WeilData.finiteDatum_smul_smul`: `β_f(b x, b y) = ψ₀(b * star b · ½ y* x)`.
* `TauCeti.WeilData.forall_finiteDatum_sq_eq_one_iff`: self-duality of `Ôⁿ` for `β_f²`.
* `TauCeti.WeilData.isVacuum_finiteVacuum`: `e_f` is a vacuum for `β_f`.
* `TauCeti.WeilData.finiteVacuum_sumElim_comp_symm`: `e_f` splits along a splitting
  `n₁ ⊕ n₂ ≃ n` of the coordinates.

## Attribution

The finite datum, the lattice vacuum and the statement that it is a vacuum follow
`New.stdLattice.finHeisenberg`, `New.stdLattice.finVac` and `New.stdLattice.isVacuum_finVac` in
`src/Lib/Weil/Construction/FiniteMultiplier.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The proof here
is written independently, as an instance of the abstract lattice vacuum.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  (n : Type*) [Fintype n]

/-! ### The finite Heisenberg datum -/

section Datum

variable [DecidableEq n]

/-- The diagonal image of `j / 2` in the finite adeles is purely imaginary. -/
private theorem algebraMap_j_div_two_mem_skewAdjoint :
    algebraMap E 𝔸ᶠ[E] (W.j / 2) ∈ skewAdjoint 𝔸ᶠ[E] := by
  rw [skewAdjoint.mem_iff, ← algebraMap_star_comm, ← map_neg, star_div₀, star_ofNat, W.star_j,
    neg_div]

/-- The **finite Heisenberg datum** `β_f(x, y) = ψ₀(½ y* x)` on `𝔸_fⁿ` of Weil data
(`TauCeti.WeilData.finiteDatum_apply`): the datum `ψ_f(t · y* x)` of `t = α (j / 2) (conj α)`.
It is the finite part `ψ_f(½ j · y* x)` of the adelic Heisenberg datum, read in the finite
coordinates `x = α z` (`TauCeti.finiteHeisenbergDatum_smul_smul`). -/
def finiteDatum : HeisenbergDatum (n → 𝔸ᶠ[E]) :=
  finiteHeisenbergDatum n ((W.α : 𝔸ᶠ[E]) * algebraMap E 𝔸ᶠ[E] (W.j / 2) * star (W.α : 𝔸ᶠ[E]))
    (skewAdjoint.conjugate W.algebraMap_j_div_two_mem_skewAdjoint _)

variable {n} in
/-- **`β_f(x, y) = ψ₀(½ y* x)`**. -/
@[simp]
theorem finiteDatum_apply (x y : n → 𝔸ᶠ[E]) :
    W.finiteDatum n x y = W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star y ⬝ᵥ x)) := by
  rw [finiteDatum, finiteHeisenbergDatum_apply, selfDualAddChar_apply, coe_scaleIdele]
  congr 2
  rw [div_eq_mul_inv, map_mul]
  ring

variable {n} in
/-- Scaling both vectors by `b` scales the argument of `ψ₀` by `b * star b`:
`β_f(b x, b y) = ψ₀(b * star b · ½ y* x)`. -/
theorem finiteDatum_smul_smul (b : 𝔸ᶠ[E]) (x y : n → 𝔸ᶠ[E]) :
    W.finiteDatum n (b • x) (b • y) =
      W.selfDualAddChar (b * star b * (algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star y ⬝ᵥ x))) := by
  rw [finiteDatum_apply, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring_nf

variable {n} in
/-- The finite Heisenberg datum `β_f(x, y) = ψ₀(½ y* x)` is jointly locally constant. -/
theorem isLocallyConstant_finiteDatum :
    IsLocallyConstant fun p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]) ↦ W.finiteDatum n p.1 p.2 :=
  isLocallyConstant_finiteHeisenbergDatum _ _

variable {n} in
/-- The square of `β_f` is `β_f(x, y)² = ψ₀(y* x)`. -/
theorem finiteDatum_sq (x y : n → 𝔸ᶠ[E]) :
    (W.finiteDatum n x y : ℂ) ^ 2 = W.selfDualAddChar (star y ⬝ᵥ x) := by
  rw [finiteDatum_apply, ← Circle.coe_pow, ← one_div, selfDualAddChar_algebraMap_div_two_mul_sq,
    map_one, one_mul]

variable {n} in
/-- **The semicharacter law off the lattice**, for all `x, y ∈ 𝔸_fⁿ`. -/
theorem semichar_mul_semichar_mul_finiteDatum_mul_semichar (x y : n → 𝔸ᶠ[E]) :
    (W.semichar x * W.semichar y : ℂ) * W.finiteDatum n x y * W.semichar (x + y) =
      (W.semichar (x + y) : ℂ) ^ 2 *
        W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star y ⬝ᵥ x)) := by
  set u := star y ⬝ᵥ x
  set c := algebraMap E 𝔸ᶠ[E] (W.traceOne / 2)
  set c' := algebraMap E 𝔸ᶠ[E] (star W.traceOne / 2)
  have hsum : ∑ i, star ((x + y) i) * (x + y) i =
      ∑ i, star (x i) * x i + ∑ i, star (y i) * y i + (u + star u) := by
    simp only [u, dotProduct, star_sum, star_mul, star_star, Pi.star_apply, Pi.add_apply,
      star_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hc : c + c' = algebraMap E 𝔸ᶠ[E] 2⁻¹ := (map_add _ _ _).symm.trans
    (congrArg _ (by linear_combination (2⁻¹ : E) * W.traceOne_add_star))
  have hstar : star (c' * u) = c * star u := by
    rw [star_mul, ← algebraMap_star_comm, star_div₀, star_star, star_ofNat, mul_comm]
  have hhalf : W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * u) =
      W.selfDualAddChar (c' * u - star (c' * u)) := by
    rw [selfDualAddChar_sub_star, selfDualAddChar_algebraMap_div_two_mul_sq]
  rw [hhalf, hstar, finiteDatum_apply, semichar_apply, semichar_apply, semichar_apply, hsum]
  simp only [← Circle.coe_mul, sq, ← AddChar.map_add_eq_mul]
  congr 2
  linear_combination (-u) * hc

/-- **`Ôⁿ` is self-dual for `β_f²`**: a vector `y` lies in `Ôⁿ` exactly when
`β_f(z, y)² = ψ₀(y* z) = 1` for every `z ∈ Ôⁿ`. -/
theorem forall_finiteDatum_sq_eq_one_iff (y : n → 𝔸ᶠ[E]) :
    (∀ z ∈ piIntegralAdeles (𝓞 E) E n, (W.finiteDatum n z y : ℂ) ^ 2 = 1) ↔
      y ∈ piIntegralAdeles (𝓞 E) E n := by
  simp_rw [finiteDatum_sq, Circle.coe_eq_one]
  exact W.forall_selfDualAddChar_star_dotProduct_eq_one_iff y

end Datum

/-! ### The finite vacuum -/

/-- The **finite vacuum** on `𝔸_fⁿ`: the semicharacter `semi(z) = ψ₀(½ c₀ z* z)` on `Ôⁿ`,
extended by zero. -/
def finiteVacuum : (n → 𝔸ᶠ[E]) → ℂ :=
  (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])).indicator fun z ↦ (W.semichar z : ℂ)

/-- The finite vacuum is the extension by zero of the semicharacter on `Ôⁿ`. -/
theorem finiteVacuum_def :
    W.finiteVacuum n =
      (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])).indicator fun z ↦ (W.semichar z : ℂ) :=
  (rfl)

variable {n}

/-- On `Ôⁿ` the finite vacuum is the semicharacter. -/
@[simp]
theorem finiteVacuum_of_mem {z : n → 𝔸ᶠ[E]} (hz : z ∈ piIntegralAdeles (𝓞 E) E n) :
    W.finiteVacuum n z = W.semichar z :=
  Set.indicator_of_mem hz _

/-- Off `Ôⁿ` the finite vacuum vanishes. -/
@[simp]
theorem finiteVacuum_of_notMem {z : n → 𝔸ᶠ[E]} (hz : z ∉ piIntegralAdeles (𝓞 E) E n) :
    W.finiteVacuum n z = 0 :=
  Set.indicator_of_notMem hz _

/-- The finite vacuum vanishes exactly off `Ôⁿ`. -/
@[simp]
theorem finiteVacuum_ne_zero_iff (z : n → 𝔸ᶠ[E]) :
    W.finiteVacuum n z ≠ 0 ↔ z ∈ piIntegralAdeles (𝓞 E) E n := by
  by_cases hz : z ∈ piIntegralAdeles (𝓞 E) E n <;> simp [hz]

/-- The finite vacuum splits along a splitting of the coordinates. -/
theorem finiteVacuum_sumElim_comp_symm {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {e : n₁ ⊕ n₂ ≃ n} (z₁ : n₁ → 𝔸ᶠ[E]) (z₂ : n₂ → 𝔸ᶠ[E]) :
    W.finiteVacuum n (Sum.elim z₁ z₂ ∘ e.symm) = W.finiteVacuum n₁ z₁ * W.finiteVacuum n₂ z₂ := by
  have hiff : Sum.elim z₁ z₂ ∘ e.symm ∈ piIntegralAdeles (𝓞 E) E n ↔
      z₁ ∈ piIntegralAdeles (𝓞 E) E n₁ ∧ z₂ ∈ piIntegralAdeles (𝓞 E) E n₂ := by
    simp only [mem_piIntegralAdeles, ← e.forall_congr_right, Sum.forall, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  by_cases h₁ : z₁ ∈ piIntegralAdeles (𝓞 E) E n₁
  · by_cases h₂ : z₂ ∈ piIntegralAdeles (𝓞 E) E n₂
    · rw [W.finiteVacuum_of_mem (hiff.2 ⟨h₁, h₂⟩), W.finiteVacuum_of_mem h₁,
        W.finiteVacuum_of_mem h₂, semichar_sumElim_comp_symm, Circle.coe_mul]
    · rw [W.finiteVacuum_of_notMem (fun h ↦ h₂ (hiff.1 h).2), W.finiteVacuum_of_notMem h₂,
        mul_zero]
  · rw [W.finiteVacuum_of_notMem (fun h ↦ h₁ (hiff.1 h).1), W.finiteVacuum_of_notMem h₁,
      zero_mul]

variable [DecidableEq n] [MeasurableSpace (n → 𝔸ᶠ[E])] [OpensMeasurableSpace (n → 𝔸ᶠ[E])]
  [MeasurableAdd (n → 𝔸ᶠ[E])] {μ : Measure (n → 𝔸ᶠ[E])} [μ.IsAddLeftInvariant]

/-- **The finite vacuum is a vacuum** for the finite Heisenberg datum `β_f(x, y) = ψ₀(½ y* x)`
and every translation-invariant measure `μ` on `𝔸_fⁿ` giving `Ôⁿ` mass one. -/
theorem isVacuum_finiteVacuum (hμ : μ (piIntegralAdeles (𝓞 E) E n) = 1) :
    (W.finiteDatum n).IsVacuum μ (W.finiteVacuum n) := by
  rw [finiteVacuum_def]
  refine HeisenbergDatum.isVacuum_indicator _ (isOpen_piIntegralAdeles _ _ _) hμ
    (fun y hy ↦ (W.forall_finiteDatum_sq_eq_one_iff n y).1 hy)
    (by fun_prop) (fun a ha b hb ↦ ?_) (fun a ha ↦ ?_)
  · rw [mem_piIntegralAdeles] at ha hb
    rw [W.semichar_add_of_forall_mem ha hb, finiteDatum_apply, Circle.coe_mul, Circle.coe_mul]
  · rw [← Circle.coe_pow, W.semichar_sq_of_forall_mem (mem_piIntegralAdeles.1 ha),
      Circle.coe_one]

end TauCeti.WeilData
