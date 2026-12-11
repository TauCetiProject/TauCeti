/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.AddChar.Residue
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue

/-!
# The datum named by a point mass modulo an ideal

Let `S` be a set of finite places disjoint from its conjugate, `N` a nonzero ideal of `𝒪_E`, `t` a
finite idele representing `N`, and `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` the primitive character of
`R_N = Ô / N Ô` (`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`). The lift to `𝔸_fⁿ` of
the point mass at `a ∈ R_Nⁿ` names the mean of translates of the vacuum projection

`Σ_b #(R_Nⁿ)⁻¹ · ψ_N(-a·b) · ϱ(finVec(ȳ_b)) P^S f`,

where `y_b` is the part above `S` of `t⁻¹ u_b` for an integral lift `u_b` of `b`. This is finite
Fourier inversion on `R_Nⁿ`: the lift of `x ↦ ψ_N(x·b)` is the Schrödinger translate of the box by
`ȳ_b`.

## Main results

* `TauCeti.WeilData.schrodingerOp_integralBoxResidueLift_single`: the datum named by the lift of
  the point mass at `a`.

## References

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
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- **Finite Fourier inversion.** For a primitive character `ψ` of a finite ring `R`, the point
mass at `a ∈ Rⁿ` is `y ↦ Σ_b #(Rⁿ)⁻¹ ψ(-a·b) ψ(y·b)`. -/
private theorem pi_single_eq_sum {R : Type*} [CommRing R] [Fintype R] [DecidableEq (n → R)]
    {ψ : AddChar R Circle} (hψ : ψ.IsPrimitive) (a y : n → R) :
    (Pi.single a (1 : ℂ) : (n → R) → ℂ) y =
      ∑ b : n → R, (Fintype.card (n → R) : ℂ)⁻¹ * ψ (-a ⬝ᵥ b) * ψ (y ⬝ᵥ b) := by
  let χ : AddChar (n → R) ℂ :=
    { toFun b := ψ ((y - a) ⬝ᵥ b)
      map_zero_eq_one' := by simp
      map_add_eq_mul' b c := by simp [dotProduct_add, AddChar.map_add_eq_mul] }
  have hχ : χ = 0 ↔ y = a := by
    refine ⟨fun h ↦ sub_eq_zero.mp (funext fun i ↦ by_contra fun hi ↦ ?_), ?_⟩
    · obtain ⟨r, hr⟩ := AddChar.ne_one_iff.mp (hψ hi)
      refine hr (Circle.coe_injective ?_)
      simpa [χ, dotProduct_single, sub_mul] using DFunLike.congr_fun h (Pi.single i r)
    · rintro rfl
      ext b
      simp [χ]
  classical
  have hsum := χ.sum_eq_ite
  simp only [hχ] at hsum
  have hterm (b : n → R) : (Fintype.card (n → R) : ℂ)⁻¹ * ψ (-a ⬝ᵥ b) * ψ (y ⬝ᵥ b) =
      (Fintype.card (n → R) : ℂ)⁻¹ * χ b := by
    simp only [χ, AddChar.coe_mk, mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      ← add_dotProduct, neg_add_eq_sub]
  simp_rw [hterm, ← Finset.mul_sum, hsum, Pi.single_apply]
  split_ifs <;> simp

local notation "O" => integralAdeles (𝓞 E) E

/-- **The datum named by a point mass.** Let `S` be disjoint from its conjugate, `N ≠ 0` an ideal
represented by the finite idele `t`, `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` the primitive character of
`R_N = Ô / N Ô`, and `u_b ∈ Ôⁿ` a lift of each `b ∈ R_Nⁿ`. The lift of the point mass at `a`
names `Σ_b #(R_Nⁿ)⁻¹ ψ_N(-a·b) ϱ(finVec(ȳ_b)) P^S`, with `y_b = e_S (t⁻¹ u_b)`. -/
theorem schrodingerOp_integralBoxResidueLift_single {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {t : (𝔸ᶠ[E])ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    [DecidableEq (n → O ⧸ completedIdeal E N)] (a : n → O ⧸ completedIdeal E N)
    (u : (n → O ⧸ completedIdeal E N) → n → O) (hu : ∀ b i, Ideal.Quotient.mk _ (u b i) = b i)
    (h : integralBoxResidueLift S N (Pi.single a 1) ∈
      LinearMap.range (W.schrodingerCombination S)) (f : W.spaceOfData s) :
    W.schrodingerOp s hc ⟨_, h⟩ f = ∑ᶠ b, (Nat.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ •
      (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff hN ht
        (-a ⬝ᵥ b) : ℂ) • W.dataHeisenbergRep s
          (W.finVec (star (projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u b i)))
          (W.projOn s S f) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  let := Fintype.ofFinite (O ⧸ completedIdeal E N)
  have hprim := isPrimitive_completedIdealAddChar W.selfDualAddChar
    W.forall_selfDualAddChar_mul_eq_one_iff hN ht
  have hmk := completedIdealAddChar_mk W.selfDualAddChar
    W.forall_selfDualAddChar_mul_eq_one_iff hN ht
  generalize completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff hN ht
    = ψ at hprim hmk ⊢
  have hB (x : n → 𝔸ᶠ[E]) : ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator
      (fun _ ↦ (1 : ℂ))) (projectPlaces S x) =
      (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1) x := by
    unfold Set.indicator
    have h := projectPlaces_mem_integralBox (K := E) S x
    split_ifs with h₁ h₂ h₂ <;>
      first | rfl | exact absurd (h.mp h₁) h₂ | exact absurd (h.mpr h₂) h₁
  -- `ȳ_b`, written as a translate at the conjugate places
  let y (b : n → O ⧸ completedIdeal E N) : n → 𝔸ᶠ[E] := star (indicatorOne (K := E) S) •
    star fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u b i
  have hmem (b) : W.schrodingerAct (indicatorOne S) (y b)
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) ∈
        LinearMap.range (W.schrodingerCombination S) := by
    simpa [schrodingerCombination_single] using
      LinearMap.mem_range_self (W.schrodingerCombination S) (Finsupp.single (y b) 1)
  -- the character `x ↦ ψ_N(x·b)` lifts to the translate of the box by `ȳ_b`
  have hfun : integralBoxResidueLift S N (Pi.single a 1) = ∑ b,
      ((Fintype.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ * ψ (-a ⬝ᵥ b)) •
        W.schrodingerAct (indicatorOne S) (y b)
          ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) := by
    funext x
    simp only [y, W.schrodingerAct_star_smul hc hB, star_star, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hx : x ∈ integralBox (K := E) (ι := n) S
    · rw [integralBoxResidueLift_of_mem S N _ hx, pi_single_eq_sum hprim]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hdot : integralBoxResidue S N ⟨x, hx⟩ ⬝ᵥ b = Ideal.Quotient.mk _
          (∑ i, ⟨projectPlaces S x i, (mem_integralBox_iff S x).mp hx i⟩ * u b i) := by
        simp [dotProduct, ← hu b]
      rw [Set.indicator_of_mem (by simpa using hx), mul_one, hdot, hmk]
      congr 2
      congr 1
      simp only [dotProduct, projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp [integralBoxResidueLift_of_notMem S N _ hx, Set.indicator_of_notMem (show
        x ∉ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])) from hx)]
  have hsub : (⟨_, h⟩ : LinearMap.range (W.schrodingerCombination S)) = ∑ b,
      ((Fintype.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ * ψ (-a ⬝ᵥ b)) • ⟨_, hmem b⟩ :=
    Subtype.ext (by simp [hfun])
  have he : star (indicatorOne (K := E) S) * star (indicatorOne S) = star (indicatorOne S) := by
    rw [← star_mul, (isIdempotentElem_indicatorOne S).eq]
  rw [finsum_eq_sum_of_fintype, hsub, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, smul_apply, schrodingerOp_schrodingerAct_indicator,
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc, smul_smul, add_mul, hc, he,
    zero_add, projectPlaces_eq_smul, star_smul, Nat.card_eq_fintype_card, mul_smul]

end TauCeti.WeilData
