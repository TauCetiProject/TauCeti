/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.CharacterSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.AddChar.Residue
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue

/-!
# The datum named by a point mass modulo an ideal

Let `S` be a set of finite places disjoint from its conjugate, `N` a nonzero ideal of `𝒪_E`, `t` a
finite idele representing `N`, and `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` the primitive character of
`R_N = Ô / N Ô` (`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`). The lift to `𝔸_fⁿ` of
the point mass at `a ∈ R_Nⁿ` names the mean of translates of the vacuum projection

`Σ_b #(R_Nⁿ)⁻¹ · ψ_N(-(a·b)) · ϱ(finVec(ȳ_b)) P^S f`,

where `y_b` is the part above `S` of `t⁻¹ u_b` for an integral lift `u_b` of `b`. This is finite
Fourier inversion on `R_Nⁿ`: the lift of `x ↦ ψ_N(x·b)` is the Schrödinger translate of the box by
`ȳ_b`. The set `S` need not be related to `N`; the main case takes `S` to be the places dividing
`N`.

## Main results

* `TauCeti.WeilData.integralBoxResidueLift_mem_range_schrodingerCombination`: the lift of any
  function of residues modulo `N Ô` names a datum.
* `TauCeti.WeilData.integralBoxResidueLift_completedIdealAddChar_dotProduct`: the lift of the
  character `x ↦ ψ_N(x·b)` is the Schrödinger translate of the box by `ȳ_b`.
* `TauCeti.WeilData.schrodingerOp_integralBoxResidueLift_completedIdealAddChar_dotProduct`: the
  datum named by that character is `ϱ(finVec(ȳ_b)) P^S`.
* `TauCeti.WeilData.schrodingerOp_integralBoxResidueLift_single`: the datum named by the lift of
  the point mass at `a`.

## Attribution

Adapted from `New.Modulus.schrodingerOp_char_eq_translate_projOn` and
`New.Modulus.schrodingerOp_single_eq_mean_translate_projOn` in
`grh/src/Lib/Weil/DualPair/Defs.lean` of
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/
(lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for the
places of a modulus `𝔪` and residues in `𝒪_E / 𝔪`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}

/-- **Finite Fourier inversion.** For a primitive character `ψ` of a finite ring `R`, the point
mass at `a ∈ Rⁿ` is `y ↦ Σ_b #(Rⁿ)⁻¹ ψ(-(a·b)) ψ(y·b)`. -/
private theorem pi_single_eq_sum {R : Type*} [CommRing R] [Fintype R] [DecidableEq (n → R)]
    {ψ : AddChar R Circle} (hψ : ψ.IsPrimitive) (a y : n → R) :
    (Pi.single a (1 : ℂ) : (n → R) → ℂ) y =
      ∑ b : n → R, (Fintype.card (n → R) : ℂ)⁻¹ * ψ (-(a ⬝ᵥ b)) * ψ (y ⬝ᵥ b) := by
  classical
  have h := (Circle.coeHom.compAddChar ψ).sum_apply_dotProduct
    (hψ.compMulHom_of_isPrimitive Circle.coe_injective) (y - a)
  simp_rw [Pi.single_apply, mul_assoc, ← Finset.mul_sum, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, neg_add_eq_sub, ← sub_dotProduct]
  rw [show ∑ b, (ψ ((y - a) ⬝ᵥ b) : ℂ) = _ from h]
  split_ifs <;> simp_all [sub_eq_zero]

local notation "O" => integralAdeles (𝓞 E) E

omit [DecidableEq n] in
/-- The lift of a function `Ψ` of residues modulo `N Ô` always names a datum: it is
Schwartz–Bruhat above `S`. -/
theorem integralBoxResidueLift_mem_range_schrodingerCombination
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (Ψ : (n → O ⧸ completedIdeal E N) → ℂ) :
    integralBoxResidueLift S N Ψ ∈ LinearMap.range (W.schrodingerCombination S) :=
  W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBoxResidueLift S hN Ψ)

omit [DecidableEq n] in
/-- **The lift of a character.** For `u ∈ Ôⁿ`, the lift of `x ↦ ψ_N(x·(u mod N Ô))` is the
Schrödinger translate of the box indicator by `ȳ`, written `e_S^* (t⁻¹ u)^*`, where `y` is the
part above `S` of `t⁻¹ u`. -/
theorem integralBoxResidueLift_completedIdealAddChar_dotProduct
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {t : (𝔸ᶠ[E])ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    (u : n → O) :
    integralBoxResidueLift S N (fun x ↦ (completedIdealAddChar W.selfDualAddChar
      W.forall_selfDualAddChar_mul_eq_one_iff hN ht (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ)) =
      W.schrodingerAct (indicatorOne S)
        (star (indicatorOne (K := E) S) • star fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u i)
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) := by
  have hB (x : n → 𝔸ᶠ[E]) : ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator
      (fun _ ↦ (1 : ℂ))) (projectPlaces S x) =
      (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1) x := by
    by_cases hx : x ∈ integralBox (K := E) (ι := n) S <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  funext x
  simp only [W.schrodingerAct_star_smul hc hB, star_star]
  by_cases hx : x ∈ integralBox (K := E) (ι := n) S
  · have hdot : integralBoxResidue S N ⟨x, hx⟩ ⬝ᵥ (Ideal.Quotient.mk _ ∘ u) = Ideal.Quotient.mk _
        (∑ i, ⟨projectPlaces S x i, (mem_integralBox_iff S x).mp hx i⟩ * u i) := by
      simp [dotProduct]
    rw [integralBoxResidueLift_of_mem S N _ hx, Set.indicator_of_mem (by simpa using hx), mul_one,
      hdot, completedIdealAddChar_mk]
    congr 2
    simp only [dotProduct, projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp [integralBoxResidueLift_of_notMem S N _ hx, Set.indicator_of_notMem (show
      x ∉ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])) from hx)]

/-- **The datum named by a character.** For `u ∈ Ôⁿ`, the lift of `x ↦ ψ_N(x·(u mod N Ô))` names
`ϱ(finVec(ȳ)) P^S`, where `y` is the part above `S` of `t⁻¹ u`. Adapted from
`New.Modulus.schrodingerOp_char_eq_translate_projOn` (see the module docstring). -/
theorem schrodingerOp_integralBoxResidueLift_completedIdealAddChar_dotProduct
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {t : (𝔸ᶠ[E])ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    (u : n → O) (h : integralBoxResidueLift S N (fun x ↦ (completedIdealAddChar W.selfDualAddChar
      W.forall_selfDualAddChar_mul_eq_one_iff hN ht (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ)) ∈
        LinearMap.range (W.schrodingerCombination S)) (f : W.spaceOfData s) :
    W.schrodingerOp s hc ⟨_, h⟩ f = W.dataHeisenbergRep s
      (W.finVec (star (projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u i)))
      (W.projOn s S f) := by
  have e := W.integralBoxResidueLift_completedIdealAddChar_dotProduct hc hN ht u
  have he : star (indicatorOne (K := E) S) * star (indicatorOne S) = star (indicatorOne S) := by
    rw [← star_mul, (isIdempotentElem_indicatorOne S).eq]
  rw [show (⟨_, h⟩ : LinearMap.range (W.schrodingerCombination S)) = ⟨_, e ▸ h⟩ from
      Subtype.ext e, schrodingerOp_schrodingerAct_indicator,
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc, smul_smul, add_mul, hc, he,
    zero_add, projectPlaces_eq_smul, star_smul]

/-- **The datum named by a point mass.** Let `S` be disjoint from its conjugate, `N ≠ 0` an ideal
represented by the finite idele `t`, `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` the primitive character of
`R_N = Ô / N Ô`, and `u_b ∈ Ôⁿ` a lift of each `b ∈ R_Nⁿ`. The lift of the point mass at `a`
names `Σ_b #(R_Nⁿ)⁻¹ ψ_N(-(a·b)) ϱ(finVec(ȳ_b)) P^S`, with `y_b = e_S (t⁻¹ u_b)`. The hypothesis
`h` always holds, by `integralBoxResidueLift_mem_range_schrodingerCombination`. -/
theorem schrodingerOp_integralBoxResidueLift_single
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {t : (𝔸ᶠ[E])ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    [DecidableEq (n → O ⧸ completedIdeal E N)] (a : n → O ⧸ completedIdeal E N)
    (u : (n → O ⧸ completedIdeal E N) → n → O) (hu : ∀ b i, Ideal.Quotient.mk _ (u b i) = b i)
    (h : integralBoxResidueLift S N (Pi.single a 1) ∈
      LinearMap.range (W.schrodingerCombination S)) (f : W.spaceOfData s) :
    W.schrodingerOp s hc ⟨_, h⟩ f = ∑ᶠ b, (Nat.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ •
      (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff hN ht
        (-(a ⬝ᵥ b)) : ℂ) • W.dataHeisenbergRep s
          (W.finVec (star (projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u b i)))
          (W.projOn s S f) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  let := Fintype.ofFinite (O ⧸ completedIdeal E N)
  have hprim := isPrimitive_completedIdealAddChar W.selfDualAddChar
    W.forall_selfDualAddChar_mul_eq_one_iff hN ht
  -- Fourier inversion writes the point mass as a mean of characters `x ↦ ψ_N(x·b)`
  have hsub : (⟨_, h⟩ : LinearMap.range (W.schrodingerCombination S)) = ∑ b,
      ((Fintype.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ * completedIdealAddChar
        W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff hN ht (-(a ⬝ᵥ b))) •
        ⟨_, W.integralBoxResidueLift_mem_range_schrodingerCombination hc hN fun x ↦
          (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff hN ht
            (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u b)) : ℂ)⟩ := by
    have hub (b : n → O ⧸ completedIdeal E N) : Ideal.Quotient.mk _ ∘ u b = b := funext (hu b)
    refine Subtype.ext (funext fun x ↦ ?_)
    by_cases hx : x ∈ integralBox (K := E) (ι := n) S
    · simp [integralBoxResidueLift_of_mem S N _ hx, pi_single_eq_sum hprim, hub, mul_assoc]
    · simp [integralBoxResidueLift_of_notMem S N _ hx]
  rw [finsum_eq_sum_of_fintype, hsub, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, smul_apply, schrodingerOp_integralBoxResidueLift_completedIdealAddChar_dotProduct,
    Nat.card_eq_fintype_card, mul_smul]

end TauCeti.WeilData
