/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ExtremalMonomial
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.GroupTheory.Coxeter.StrongExchange
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Action
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.Vector
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# Extremal vectors of integrable modules

Let `M` be an integrable module over the quantized enveloping algebra of a Cartan datum, where every
`qᵢ = q^dᵢ` is generic. The set of weights of `M` is stable under the Weyl group. Let `λ` be a
dominant weight and `ω = i₁ ⋯ i_r` a reduced word with product `w`. The product of divided powers
`F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)`, with `a_k = ⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩ ≥ 0`, maps `M_λ`
bijectively onto `M_(wλ)`, since this holds for each factor. On `M_λ`, the same product with
`fᵢ = Fᵢ Kᵢ` in place of `Fᵢ` is `q^(∑ₖ d_(i_k) a_k)` times this monomial. The monomial in the
`Fᵢ` lies in the negative half (`extremalMonomial_mem_range_negativeHalf`), the one in the `fᵢ` in
general does not. The results below that do not mention `fᵢ` are for the monomial in the `Fᵢ`.

If `u ∈ M_λ` is a highest-weight vector, that is, if every `Eᵢ` kills `u`, then the value at `u` of
the monomial in the `fᵢ` is Kashiwara's **extremal vector** `u_(wλ)`, with `u_λ = u` and
`u_(sᵢwλ) = fᵢ^(⟨wλ, hᵢ⟩) u_(wλ)` for `sᵢ w > w`. The value of the monomial in the `Fᵢ` is the
extremal vector in Lusztig's normalization. For other `u ∈ M_λ` the values need not be extremal
vectors: in the irreducible module of highest weight `2` over quantum `sl₂`, a nonzero vector of
weight `0` has dominant weight and is its own image, but neither `E` nor `F` kills it. The
statements for all `u ∈ M_λ` are therefore statements about the images under the monomials.

Suppose that all weights of `M` lie in `λ - Q⁺`. Then `Eᵢ` kills `M_(wλ)` if `sᵢ w > w`, and `Fᵢ`
kills it if `sᵢ w < w`: otherwise `λ + w⁻¹ αᵢ` in the first case, or `λ - w⁻¹ αᵢ` in the second,
would be a weight, but it is not in `λ - Q⁺`, by the sign criterion for the Weyl group. In this case
every `u ∈ M_λ` is killed by all `Eᵢ`, so its images under the monomials of reduced words are
extremal vectors.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.extremalMonomial`: the product `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)`,
  the image of `TauCeti.QuantizedEnvelopingAlgebra.halfExtremalMonomial` under `f → U⁻`. It is
  defined for every weight and every word, with negative exponents replaced by zero.
* `TauCeti.QuantizedEnvelopingAlgebra.normalizedExtremalMonomial`: the product
  `f_(i₁)^(a₁) ⋯ f_(i_r)^(a_r)` with `fᵢ = Fᵢ Kᵢ`, the image of the first product under the
  automorphism `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv` with `Fᵢ ↦ fᵢ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_weightAction_ne_bot_iff`: if all `qᵢ`
  are generic, the weights of an integrable module are stable under the Weyl group.
* `TauCeti.QuantizedEnvelopingAlgebra.extremalMonomial_mem_range_negativeHalf`: the product
  `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)` lies in the negative half.
* `TauCeti.QuantizedEnvelopingAlgebra.extremalMonomial_smul_ne_zero`: for `λ` dominant and all `qᵢ`
  generic, the monomial of a reduced word maps a nonzero `u ∈ M_λ` to a nonzero vector, if the `Eᵢ`
  act locally nilpotently on `M`.
* `TauCeti.QuantizedEnvelopingAlgebra.normalizedExtremalMonomial_smul`: the comparison of the two
  monomials on `M_λ`, for `λ` dominant and a reduced word.

In the following results `M` is integrable and all `qᵢ` are generic.

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.bijOn_extremalMonomial_smul`: for `λ` dominant
  and `ω` reduced with product `w`, the product of divided powers maps `M_λ` bijectively onto
  `M_(wλ)`. The same for the product in the `fᵢ` is
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.bijOn_normalizedExtremalMonomial_smul`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_weightAction_eq_span`: for `λ`
  dominant and `ω` reduced with product `w`, if `u` spans `M_λ`, then its image under the
  monomial spans `M_(wλ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isDominant_of_weightSpace_ne_bot`: if `λ` is a
  weight and all weights of `M` lie in `λ - Q⁺`, then `λ` is dominant.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.e_smul_eq_zero_of_not_isLeftDescent`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.f_smul_eq_zero_of_isLeftDescent`: if all weights
  of `M` lie in `λ - Q⁺`, then `M_(wλ)` is killed by `Eᵢ` if `sᵢ w > w`, and by `Fᵢ` if `sᵢ w < w`.
  For the extremal vectors, the images of `u ∈ M_λ` under the monomials of reduced words, see
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.e_smul_extremalMonomial_smul_eq_zero` and
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.f_smul_extremalMonomial_smul_eq_zero`.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke Math.
  J. 71 (1993), 839--858.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]

/-- For a word `ω = i₁ ⋯ i_r` and a weight `λ`, the product `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)` of
divided powers with `a_k = ⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩`, where a negative exponent is
replaced by zero. For `λ` dominant and `ω` reduced with product `w`, its value at a highest-weight
vector of weight `λ` in an integrable module, with all `qᵢ` generic, is the extremal vector of
weight `wλ` in Lusztig's normalization, with the generators `Fᵢ`; see `normalizedExtremalMonomial`
for the one of Kashiwara, with `fᵢ = Fᵢ Kᵢ`. -/
noncomputable def extremalMonomial (D : CartanDatum ι X Y) (q : K) (lam : X) (ω : List ι) :
    QuantizedEnvelopingAlgebra D q :=
  negativeHalf D q (halfExtremalMonomial D q lam ω)

/-- For a word `ω = i₁ ⋯ i_r` and a weight `λ`, the product `f_(i₁)^(a₁) ⋯ f_(i_r)^(a_r)` of
divided powers of `fᵢ = Fᵢ Kᵢ`, with the exponents of `extremalMonomial`. For `λ` dominant and `ω`
reduced with product `w`, its value at a highest-weight vector `u_λ` of weight `λ` in an integrable
module, with all `qᵢ` generic, is Kashiwara's extremal vector `u_(wλ)`. -/
noncomputable def normalizedExtremalMonomial (D : CartanDatum ι X Y) (q : K) (lam : X)
    (ω : List ι) : QuantizedEnvelopingAlgebra D q :=
  kashiwaraEquiv D q (extremalMonomial D q lam ω)

/-- The sum `∑ₖ d_(i_k) a_k` over the exponents `a_k` of `extremalMonomial`, where a negative
exponent is replaced by zero. By `normalizedExtremalMonomial_smul`, for `λ` dominant and `ω` reduced
the monomial in the `fᵢ` acts on `M_λ` as this power of `q` times the monomial in the `Fᵢ`. -/
noncomputable def extremalExponent (D : CartanDatum ι X Y) (lam : X) : List ι → ℕ
  | [] => 0
  | i :: ω => D.symmetrizer i *
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat +
        extremalExponent D lam ω

variable {D : CartanDatum ι X Y} {q : K}

/-- The map `f → U⁻` sends the monomial in the `θᵢ` to the monomial in the `Fᵢ`. -/
@[simp]
theorem negativeHalf_halfExtremalMonomial (lam : X) (ω : List ι) :
    negativeHalf D q (halfExtremalMonomial D q lam ω) = extremalMonomial D q lam ω := by
  rw [extremalMonomial]

/-- The automorphism with `Fᵢ ↦ fᵢ = Fᵢ Kᵢ` sends the monomial in the `Fᵢ` to the monomial in the
`fᵢ`. -/
@[simp]
theorem kashiwaraEquiv_extremalMonomial (lam : X) (ω : List ι) :
    kashiwaraEquiv D q (extremalMonomial D q lam ω) = normalizedExtremalMonomial D q lam ω := by
  rw [normalizedExtremalMonomial]

@[simp]
theorem extremalMonomial_nil (lam : X) : extremalMonomial D q lam [] = 1 := by
  rw [extremalMonomial, halfExtremalMonomial_nil, map_one]

theorem extremalMonomial_cons (lam : X) (i : ι) (ω : List ι) :
    extremalMonomial D q lam (i :: ω) = quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat *
        extremalMonomial D q lam ω := by
  rw [← negativeHalf_halfExtremalMonomial, halfExtremalMonomial_cons, map_mul,
    map_quantumDividedPower, negativeHalf_generator, negativeHalf_halfExtremalMonomial,
    D.weightAction_wordProd, D.coweight_def]

/-- The monomial in the `Fᵢ` lies in the negative half `U⁻`. -/
theorem extremalMonomial_mem_range_negativeHalf (lam : X) (ω : List ι) :
    extremalMonomial D q lam ω ∈ (negativeHalf D q).range := by
  rw [← negativeHalf_halfExtremalMonomial]
  exact (negativeHalf D q).mem_range_self _

@[simp]
theorem normalizedExtremalMonomial_nil (lam : X) : normalizedExtremalMonomial D q lam [] = 1 := by
  rw [← kashiwaraEquiv_extremalMonomial, extremalMonomial_nil, map_one]

/-- The recursion for the monomials in the `fᵢ`, for every weight and every word. For `λ` dominant
and `i ω` reduced, with `w` the product of `ω`, it gives Kashiwara's recursion
`u_(sᵢwλ) = fᵢ^(⟨wλ, hᵢ⟩) u_(wλ)` for the extremal vectors: apply both sides to a highest-weight
vector of weight `λ` in an integrable module, with all `qᵢ` generic. -/
theorem normalizedExtremalMonomial_cons (lam : X) (i : ι) (ω : List ι) :
    normalizedExtremalMonomial D q lam (i :: ω) =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i)
        (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat *
          normalizedExtremalMonomial D q lam ω := by
  rw [← kashiwaraEquiv_extremalMonomial, extremalMonomial_cons, map_mul, map_quantumDividedPower,
    kashiwaraEquiv_f, kashiwaraEquiv_extremalMonomial]

@[simp]
theorem extremalExponent_nil (lam : X) : extremalExponent D lam [] = 0 := by
  rw [extremalExponent]

theorem extremalExponent_cons (lam : X) (i : ι) (ω : List ι) :
    extremalExponent D lam (i :: ω) = D.symmetrizer i *
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat +
        extremalExponent D lam ω := by
  rw [extremalExponent]

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-! ### The weights of an integrable module -/

/-- **The weights of an integrable module are stable under the Weyl group**, if all `qᵢ` are
generic. -/
theorem IsIntegrable.weightSpace_weightAction_ne_bot_iff (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) (w : D.weylGroup) {mu : X} :
    weightSpace D q M (D.weightAction w mu) ≠ ⊥ ↔ weightSpace D q M mu ≠ ⊥ := by
  have key (w : D.weylGroup) {mu : X} (h : weightSpace D q M mu ≠ ⊥) :
      weightSpace D q M (D.weightAction w mu) ≠ ⊥ := by
    induction w using D.weylCoxeterSystem.simple_induction_left with
    | one => simpa using h
    | mul_simple_left w i ih =>
      rw [map_mul, mul_apply_eq_comp, D.weightAction_weylCoxeterSystem_simple]
      exact hM.weightSpace_reflection_ne_bot i (hgen i) ih
  exact ⟨fun h => by simpa [← mul_apply_eq_comp, ← map_mul] using key w⁻¹ h, key w⟩

/-! ### The monomials on a dominant weight space -/

section Dominant

variable {lam : X} (hlam : D.IsDominant lam) {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω)

include hlam hω

/-- For `λ` dominant and a reduced word with product `w`, the monomial `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)`
maps `M_λ` into `M_(wλ)`, for every module `M`. -/
theorem extremalMonomial_smul_mem_weightSpace {u : M} (hu : u ∈ weightSpace D q M lam) :
    extremalMonomial D q lam ω • u ∈
      weightSpace D q M (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) := by
  induction ω with
  | nil => simpa using hu
  | cons i ω ih =>
    have hp := hlam.coweight_weightAction_nonneg hω.not_isLeftDescent_wordProd
    rw [extremalMonomial_cons, mul_smul, CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      D.weightAction_weylCoxeterSystem_simple]
    exact quantumDividedPower_f_smul_mem_weightSpace_reflection i (by rwa [← D.coweight_def])
      (ih (by simpa using hω.drop 1))

/-- **On `M_λ`, the monomial in the `fᵢ` is a power of `q` times the monomial in the `Fᵢ`**: for
`λ` dominant and a reduced word, the factor is `q^(∑ₖ d_(i_k) a_k)`. For a highest-weight vector `u`
of an integrable module, with all `qᵢ` generic, this compares the extremal vectors in the
normalizations of Kashiwara and Lusztig. -/
theorem normalizedExtremalMonomial_smul {u : M} (hu : u ∈ weightSpace D q M lam) :
    normalizedExtremalMonomial D q lam ω • u =
      q ^ extremalExponent D lam ω • extremalMonomial D q lam ω • u := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : D.weylCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
    rw [normalizedExtremalMonomial_cons, mul_smul, ih hω', smul_comm,
      quantumDividedPower_normalizedF_toNat_pairing_smul i
        (extremalMonomial_smul_mem_weightSpace hlam hω' hu),
      extremalExponent_cons, extremalMonomial_cons, mul_smul, smul_smul, ← pow_mul, ← pow_add,
      add_comm]

/-- If `λ` is dominant, all `qᵢ` are generic and the `Eᵢ` act locally nilpotently on `M`, then the
monomial of a reduced word maps a nonzero `u ∈ M_λ` to a nonzero vector. The action of the `Fᵢ` need
not be locally nilpotent, so this applies to Verma modules. -/
theorem extremalMonomial_smul_ne_zero
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hE : ∀ (i : ι) (x : M), ∃ N : ℕ, e D q i ^ N • x = 0) {u : M}
    (hu : u ∈ weightSpace D q M lam) (hu0 : u ≠ 0) : extremalMonomial D q lam ω • u ≠ 0 := by
  induction ω with
  | nil => simpa using hu0
  | cons i ω ih =>
    have hω' : D.weylCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
    have hp := hlam.coweight_weightAction_nonneg hω.not_isLeftDescent_wordProd
    rw [D.coweight_def] at hp
    rw [extremalMonomial_cons, mul_smul]
    exact quantumDividedPower_f_smul_ne_zero i (hgen i)
      (extremalMonomial_smul_mem_weightSpace hlam hω' hu) (ih hω') (hE i _)
      (Int.toNat_of_nonneg hp).le

/-- **The extremal monomial of a reduced word with product `w` maps `M_λ` bijectively onto
`M_(wλ)`**, if `λ` is dominant, `M` is integrable and all `qᵢ` are generic. -/
theorem IsIntegrable.bijOn_extremalMonomial_smul (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) :
    Set.BijOn (extremalMonomial D q lam ω • · : M → M) (weightSpace D q M lam)
      (weightSpace D q M (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam)) := by
  induction ω with
  | nil => simpa [Function.id_def] using Set.bijOn_id _
  | cons i ω ih =>
    have hp := hlam.coweight_weightAction_nonneg hω.not_isLeftDescent_wordProd
    rw [CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      D.weightAction_weylCoxeterSystem_simple]
    refine ((hM.bijOn_quantumDividedPower_f_smul i (hgen i) (by rwa [← D.coweight_def])).comp
      (ih (by simpa using hω.drop 1))).congr fun x _ => ?_
    simp [extremalMonomial_cons, mul_smul]

/-- The monomial in the `fᵢ = Fᵢ Kᵢ` of a reduced word with product `w` maps `M_λ` bijectively onto
`M_(wλ)`, if `λ` is dominant, `M` is integrable and all `qᵢ` are generic. -/
theorem IsIntegrable.bijOn_normalizedExtremalMonomial_smul (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) :
    Set.BijOn (normalizedExtremalMonomial D q lam ω • · : M → M) (weightSpace D q M lam)
      (weightSpace D q M (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam)) := by
  have h := hM.bijOn_extremalMonomial_smul hlam hω hgen
  have hc : q ^ extremalExponent D lam ω ≠ 0 := by
    cases ω with
    | nil => simp
    | cons i ω => exact pow_ne_zero _ (ne_zero_pow (D.symmetrizer_pos i).ne' (hgen i).ne_zero)
  have hsmul (N : Submodule K M) :
      Set.BijOn (q ^ extremalExponent D lam ω • · : M → M) N N :=
    ⟨fun x hx => N.smul_mem _ hx, (smul_right_injective M hc).injOn, fun x hx =>
      ⟨(q ^ extremalExponent D lam ω)⁻¹ • x, N.smul_mem _ hx, smul_inv_smul₀ hc x⟩⟩
  exact ((hsmul _).comp h).congr fun x hx => (normalizedExtremalMonomial_smul hlam hω hx).symm

/-- The monomial of a reduced word maps a nonzero `u ∈ M_λ` to a nonzero vector, if `λ` is dominant,
`M` is integrable and all `qᵢ` are generic. -/
theorem IsIntegrable.extremalMonomial_smul_ne_zero (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M}
    (hu : u ∈ weightSpace D q M lam) (hu0 : u ≠ 0) : extremalMonomial D q lam ω • u ≠ 0 :=
  QuantizedEnvelopingAlgebra.extremalMonomial_smul_ne_zero hlam hω hgen hM.exists_pow_e_smul_eq_zero
    hu hu0

/-- **The weight space of weight `wλ` is spanned by the image of `u` under the monomial** of every
reduced word with product `w`, if `λ` is dominant, `M_λ` is spanned by `u`, `M` is integrable and
all `qᵢ` are generic. In particular the images of `u` for two reduced words of `w` are then
proportional. -/
theorem IsIntegrable.weightSpace_weightAction_eq_span (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M}
    (hspan : weightSpace D q M lam = K ∙ u) :
    weightSpace D q M (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) =
      K ∙ (extremalMonomial D q lam ω • u) := by
  have h := hM.bijOn_extremalMonomial_smul hlam hω hgen
  have hu : u ∈ weightSpace D q M lam := hspan ▸ Submodule.mem_span_singleton_self u
  refine le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 (h.mapsTo hu))
  obtain ⟨x, hx, rfl⟩ := h.surjOn hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hspan ▸ hx)
  exact Submodule.mem_span_singleton.2 ⟨c, (smul_comm _ _ _).symm⟩

end Dominant

/-! ### Modules with weights in `λ - Q⁺`

In this section `M` is integrable and all `qᵢ` are generic. Since `λ + αᵢ` is not a weight, every
`u ∈ M_λ` is killed by all `Eᵢ`. If `M_λ ≠ 0`, then `λ` is dominant, so the images of `u` under the
monomials of reduced words are extremal vectors. -/

section Extremal

variable (hM : IsIntegrable D q M) (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {lam : X} (hwt : ∀ mu, weightSpace D q M mu ≠ ⊥ →
    lam - mu ∈ AddSubmonoid.closure (Set.range D.root)) {u : M} (hu : u ∈ weightSpace D q M lam)

include hM hgen hwt

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. If `wλ + δ` is a
weight, then `-w⁻¹δ ∈ Q⁺`. -/
private theorem IsIntegrable.neg_weightAction_inv_mem_closure {w : D.weylGroup} {δ : X}
    (h : weightSpace D q M (D.weightAction w lam + δ) ≠ ⊥) :
    -D.weightAction w⁻¹ δ ∈ AddSubmonoid.closure (Set.range D.root) := by
  have h1 := hwt _ ((hM.weightSpace_weightAction_ne_bot_iff hgen w⁻¹).mpr h)
  have h2 : D.weightAction w⁻¹ (D.weightAction w lam) = lam := by
    simp [← mul_apply_eq_comp]
  rwa [map_add, h2, sub_add_cancel_left] at h1

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. If `sᵢ w > w`, then
`wλ + αᵢ` is not a weight. -/
theorem IsIntegrable.weightSpace_weightAction_add_root_eq_bot {w : D.weylGroup} {i : ι}
    (h : ¬D.weylCoxeterSystem.IsLeftDescent w i) :
    weightSpace D q M (D.weightAction w lam + D.root i) = ⊥ := by
  by_contra hne
  have h1 := hM.neg_weightAction_inv_mem_closure hgen hwt hne
  rw [D.neg_weightAction_root_mem_closure_iff, D.weylCoxeterSystem.isRightDescent_inv_iff] at h1
  exact h h1

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. If `sᵢ w < w`, then
`wλ - αᵢ` is not a weight. -/
theorem IsIntegrable.weightSpace_weightAction_sub_root_eq_bot {w : D.weylGroup} {i : ι}
    (h : D.weylCoxeterSystem.IsLeftDescent w i) :
    weightSpace D q M (D.weightAction w lam - D.root i) = ⊥ := by
  by_contra hne
  rw [sub_eq_add_neg] at hne
  have h1 := hM.neg_weightAction_inv_mem_closure hgen hwt hne
  rw [map_neg, neg_neg, D.weightAction_root_mem_closure_iff,
    D.weylCoxeterSystem.isRightDescent_inv_iff] at h1
  exact h1 h

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. If `sᵢ w > w`, then
`Eᵢ` kills `M_(wλ)`. -/
theorem IsIntegrable.e_smul_eq_zero_of_not_isLeftDescent {w : D.weylGroup} {i : ι}
    (h : ¬D.weylCoxeterSystem.IsLeftDescent w i) {x : M}
    (hx : x ∈ weightSpace D q M (D.weightAction w lam)) : e D q i • x = 0 := by
  simpa [hM.weightSpace_weightAction_add_root_eq_bot hgen hwt h] using e_smul_mem_weightSpace hx i

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. If `sᵢ w < w`, then
`Fᵢ` kills `M_(wλ)`. -/
theorem IsIntegrable.f_smul_eq_zero_of_isLeftDescent {w : D.weylGroup} {i : ι}
    (h : D.weylCoxeterSystem.IsLeftDescent w i) {x : M}
    (hx : x ∈ weightSpace D q M (D.weightAction w lam)) : f D q i • x = 0 := by
  simpa [hM.weightSpace_weightAction_sub_root_eq_bot hgen hwt h] using f_smul_mem_weightSpace hx i

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. If `λ` is a weight,
then `λ` is dominant. -/
theorem IsIntegrable.isDominant_of_weightSpace_ne_bot (h : weightSpace D q M lam ≠ ⊥) :
    D.IsDominant lam := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact hM.isDominant hgen hx (fun i => hM.e_smul_eq_zero_of_not_isLeftDescent hgen hwt
    (D.weylCoxeterSystem.not_isLeftDescent_one i) (by simpa using hx)) hx0

include hu

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. Then `Eᵢ` kills the
extremal vector, the image of `u ∈ M_λ` under the monomial of a reduced word with product `w`, if
`sᵢ w > w`. -/
theorem IsIntegrable.e_smul_extremalMonomial_smul_eq_zero {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {i : ι}
    (hi : ¬D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    e D q i • extremalMonomial D q lam ω • u = 0 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hlam := hM.isDominant_of_weightSpace_ne_bot hgen hwt
    ((Submodule.ne_bot_iff _).mpr ⟨u, hu, hu0⟩)
  exact hM.e_smul_eq_zero_of_not_isLeftDescent hgen hwt hi
    (extremalMonomial_smul_mem_weightSpace hlam hω hu)

/-- Let `M` be integrable with all weights in `λ - Q⁺`, and all `qᵢ` generic. Then `Fᵢ` kills the
extremal vector, the image of `u ∈ M_λ` under the monomial of a reduced word with product `w`, if
`sᵢ w < w`. -/
theorem IsIntegrable.f_smul_extremalMonomial_smul_eq_zero {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {i : ι}
    (hi : D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    f D q i • extremalMonomial D q lam ω • u = 0 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hlam := hM.isDominant_of_weightSpace_ne_bot hgen hwt
    ((Submodule.ne_bot_iff _).mpr ⟨u, hu, hu0⟩)
  exact hM.f_smul_eq_zero_of_isLeftDescent hgen hwt hi
    (extremalMonomial_smul_mem_weightSpace hlam hω hu)

end Extremal

end TauCeti.QuantizedEnvelopingAlgebra
