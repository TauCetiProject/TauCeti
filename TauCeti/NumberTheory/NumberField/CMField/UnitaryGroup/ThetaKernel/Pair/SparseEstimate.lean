/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.RealCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CharacterSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace

/-!
# Sparse theta sums from the first minimum

Let `E` be a CM field with Weil data `W`, `θ` a theta functional of the rational vectors of
`Hom(S, T)`, `a`, `b` characters of `U(1)` of weights `γ`, `γ′`, `𝔪` a conjugation-free modulus
and `P` a homogeneous polynomial of degree `d` with Fock vector `v`. For a point `p` let `λ` be
the first minimum of `Hom(S, T)` moved by `p`, and let `c ≠ 0` be such that `c α z` is integral
for `z ∈ 𝔪 Ô`. If `m > 0` satisfies `m |c|_w ≤ √(2π |j|_w) λ` at every infinite place `w`, then
every nonzero lattice vector `p⁻¹ q` divisible by `𝔪` has real coordinates of norm at least `m`,
so the estimate for the character sum modulo `𝔪` applies. Normalising the character sum by the
number of characters and choosing the exponents gives a function `Ψ` modulo
`𝔪` with `|θ[Ψ, P](p (x, y)) - ⟨v, Ω(x, y) v⟩| ≤ (100 (d + 2q) / m²)^q (‖x‖ ‖y‖)^{3q} |⟨v, v⟩|`
for all real points `x`, `y`, where `q` exceeds the number `#(Φ × n′ × n)` of complex variables.

## Main results

* `TauCeti.WeilData.norm_modKernel_sum_conj_smul_completedIdealAddChar_sub_le_of_firstMinimum`:
  the estimate for the character sum, with its short-vector hypothesis derived from the first
  minimum by `TauCeti.WeilData.le_norm_realCoord_symm_rationalVectors_of_mem_completedIdeal`.
* `TauCeti.WeilData.exists_norm_modKernel_sub_innerSL_realPairWeil_le`: the estimate with the
  explicit constant `(100 (d + 2q) / m²)^q (‖x‖ ‖y‖)^{3q}`, using `Fock.norm_piPairHom_pow_le` for
  the operator norm of the unitary `σ` of `z ↦ y_w z x_w⁻¹`.

## Attribution

Adapted from `New.Rows.exists_norm_modKernel_sub_fockInner_le` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the
function is a mean over the trace characters of matrices modulo `𝔪`; here it is the normalised
sum over the dot-product characters of `(Ô / 𝔪 Ô)^{n′ × n}`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open ComplexConjugate
open scoped NumberField.AdeleRing Real

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {a b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {γ γ' : InfinitePlace E → ℤ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)}
  [MeasurableAdd (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)] [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
  {t : (𝔸ᶠ[E])ˣ} (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

open scoped Matrix.Norms.L2Operator in
open scoped Classical in
/-- **Sparse theta sums from the first minimum**: the estimate of
`norm_modKernel_sum_conj_smul_completedIdealAddChar_sub_le`, with the short-vector hypothesis
derived from `m |c|_w ≤ √(2π |j|_w) λ` at every infinite place, where `λ` is the first minimum of
`Hom(S, T)` moved by `p` and `c ≠ 0` is such that `c α z` is integral for `z ∈ 𝔪 Ô`. -/
theorem norm_modKernel_sum_conj_smul_completedIdealAddChar_sub_le_of_firstMinimum
    (hθ : ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s') {A N : ℕ}
    (hA : d + Fintype.card (InfinitePlace E × n' × n) ≤ A)
    (hN : Fintype.card (InfinitePlace E × n' × n) < N) {c : E} (hc₀ : c ≠ 0)
    (hc : ∀ z ∈ completedIdeal E 𝔪.finitePart,
      algebraMap E 𝔸ᶠ[E] c * ((W.α : 𝔸ᶠ[E]) * z) ∈ integralAdeles (𝓞 E) E)
    {m : ℝ} (hm : 0 < m) (hmc : ∀ w : InfinitePlace E, m * w c ≤
      √(2 * π * w W.j) * (MulOpposite.op (onHom E s s' p) • S.hom T).firstMinimum) :
    ‖W.modKernel a b h₄ h₇ θ h𝔪 (∑ c, conj (W.modKernel a b h₄ h₇ θ h𝔪
          (fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ)) P p) •
          fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ)) P
        (p * (ofInfinite E s x, ofInfinite E s' y)) -
      (Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ) ^
          Fintype.card (n' × n) *
        ReproducingModel.innerSL (Fock.polyVector _ P)
          (realPairWeil Φ s s' γ γ' (x, y) (Fock.polyVector _ P))‖ ≤
      (Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℝ) ^
          Fintype.card (n' × n) *
        ((4 * (A + N)) ^ N * ‖((Fock.piPairHom s' s (InfinitePlace E)
          (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) :
            GL (InfinitePlace E × n' × n) ℂ) :
              Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
          (Fintype.card (InfinitePlace E × n' × n) + 2 * N) *
        (ReproducingModel.innerSL (Fock.polyVector (Fock.blockSign (InfinitePlace E)
          (pairSigns s' s)) P) (Fock.polyVector _ P)).re) *
        (5 / m) ^ (2 * N) :=
  W.norm_modKernel_sum_conj_smul_completedIdealAddChar_sub_le h𝔪 ht hθ ha hb hP p x y hA hN hm
    fun q hq hz ↦ by
      have h := le_norm_realCoord_symm_rationalVectors_of_mem_completedIdeal
        (V := MulOpposite.op (onHom E s s' p) • S.hom T) hc₀ hc hmc hq
        (by rwa [FramedHermitianSpace.rationalVectors_smul, MulOpposite.unop_op,
          ← map_inv])
      rwa [FramedHermitianSpace.rationalVectors_smul, MulOpposite.unop_op,
          ← map_inv] at h

/-- With `A = d + q` and `N = q`, the constant `(4 (A + N))^N (5 / m)^{2N}` of the character sum
estimate is `(100 (d + 2q) / m²)^q`. -/
private theorem four_mul_pow_mul_five_div_pow_eq (d q : ℕ) (m : ℝ) :
    (4 * (((d + q : ℕ) : ℝ) + q)) ^ q * (5 / m) ^ (2 * q) =
      (100 * (d + 2 * q) / m ^ 2) ^ q := by
  rcases eq_or_ne m 0 with rfl | hm
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · simp [zero_pow (by omega : 2 * q ≠ 0), zero_pow hq.ne']
  rw [pow_mul, ← mul_pow]
  congr 1
  push_cast
  field_simp
  ring

open scoped Matrix.Norms.L2Operator in
/-- For `q ≥ #(Φ × n′ × n)`, the operator norm of the pair element of real points `x`, `y`,
raised to `#(Φ × n′ × n) + 2q`, is at most `(‖x‖ ‖y‖)^{3q}`. Over an empty index type the pair
element is the empty matrix, of norm `0`. -/
private theorem norm_piPairHom_pow_card_add_le (Φ : CMType E)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s') {q : ℕ}
    (hq : Fintype.card (InfinitePlace E × n' × n) ≤ q) :
    ‖((Fock.piPairHom s' s (InfinitePlace E)
      (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) :
        GL (InfinitePlace E × n' × n) ℂ) :
          Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
        (Fintype.card (InfinitePlace E × n' × n) + 2 * q) ≤
      (‖fun w ↦ ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ)‖ *
        ‖fun w ↦ ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ)‖) ^ (3 * q) := by
  rcases isEmpty_or_nonempty (InfinitePlace E × n' × n) with h | h
  · have h0 (M : Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ) : ‖M‖ = 0 := by
      rw [Subsingleton.elim M 0, norm_zero]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [Fintype.card_eq_zero]
    · rw [h0, zero_pow (by omega)]
      positivity
  · exact (Fock.norm_piPairHom_pow_le s' s (InfinitePlace E)
      (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x)
      (k := Fintype.card (InfinitePlace E × n' × n) + 2 * q) (l := 3 * q) (by omega)).trans_eq
      (by dsimp only; rw [mul_comm])

open scoped Matrix.Norms.L2Operator in
/-- **Sparse theta sums from the first minimum, with explicit constant**: let `p = (g, h)`, `λ`
the first minimum of `Hom(S, T)` moved by `p`, `c ≠ 0` such that `c α z` is integral for
`z ∈ 𝔪 Ô`, `m > 0` with `m |c|_w ≤ √(2π |j|_w) λ` at every infinite place, and `q` larger than the
number of complex variables `#(Φ × n′ × n)`. For `P` homogeneous of degree `d` with Fock vector
`v`, there is a function `Ψ` on matrices modulo `𝔪` such that for all real points `x`, `y`,
`|θ[Ψ, P](p (x, y)) - ⟨v, Ω(x, y) v⟩| ≤ (100 (d + 2q) / m²)^q (‖x‖ ‖y‖)^{3q} |⟨v, v⟩|`, where
`‖x‖` is the largest operator norm of `x` at an infinite place. -/
theorem exists_norm_modKernel_sub_innerSL_realPairWeil_le
    (hθ : ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') {q : ℕ}
    (hq : Fintype.card (InfinitePlace E × n' × n) < q) {c : E} (hc₀ : c ≠ 0)
    (hc : ∀ z ∈ completedIdeal E 𝔪.finitePart,
      algebraMap E 𝔸ᶠ[E] c * ((W.α : 𝔸ᶠ[E]) * z) ∈ integralAdeles (𝓞 E) E)
    {m : ℝ} (hm : 0 < m) (hmc : ∀ w : InfinitePlace E, m * w c ≤
      √(2 * π * w W.j) * (MulOpposite.op (onHom E s s' p) • S.hom T).firstMinimum) :
    ∃ Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ,
      ∀ (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s'),
        ‖W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * (ofInfinite E s x, ofInfinite E s' y)) -
          ReproducingModel.innerSL (Fock.polyVector _ P)
            (realPairWeil Φ s s' γ γ' (x, y) (Fock.polyVector _ P))‖ ≤
        (100 * (d + 2 * q) / m ^ 2) ^ q *
          (‖fun w ↦ ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ)‖ *
            ‖fun w ↦ ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ)‖) ^ (3 * q) *
          ‖ReproducingModel.innerSL (Fock.polyVector (Fock.blockSign (InfinitePlace E)
            (pairSigns s' s)) P) (Fock.polyVector _ P)‖ := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (K := E)
    (FractionalIdeal.mk0 E ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)
  have : Finite (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) :=
    finite_quotient_completedIdeal E 𝔪.finitePart_ne_bot
  let _ : Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) := Fintype.ofFinite _
  have hk : ((Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ) ^
      Fintype.card (n' × n)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine ⟨((Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ) ^
      Fintype.card (n' × n))⁻¹ • ∑ c, conj (W.modKernel a b h₄ h₇ θ h𝔪
      (fun x ↦ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ)) P p) •
      fun x ↦ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ),
    fun x y ↦ ?_⟩
  have key := W.norm_modKernel_sum_conj_smul_completedIdealAddChar_sub_le_of_firstMinimum
    (h₄ := h₄) (h₇ := h₇) h𝔪 ht
    hθ ha hb hP p x y (A := d + q) (by have := hq.le; omega) hq hc₀ hc hm hmc
  have hpow := norm_piPairHom_pow_card_add_le Φ x y hq.le
  have hsplit (u K V : ℂ) (hu : u ≠ 0) : u⁻¹ * K - V = u⁻¹ * (K - u * V) := by
    field_simp
  rw [modKernel_smul_left, hsplit _ _ _ hk, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans ?_
  rw [mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  set σ := ‖((Fock.piPairHom s' s (InfinitePlace E)
    (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) :
      GL (InfinitePlace E × n' × n) ℂ) :
        Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖
  set v := ReproducingModel.innerSL (Fock.polyVector (Fock.blockSign (InfinitePlace E)
    (pairSigns s' s)) P) (Fock.polyVector _ P)
  calc _ = (100 * (d + 2 * q) / m ^ 2) ^ q *
        σ ^ (Fintype.card (InfinitePlace E × n' × n) + 2 * q) * v.re := by
        rw [← four_mul_pow_mul_five_div_pow_eq d q m]
        ring
    _ ≤ (100 * (d + 2 * q) / m ^ 2) ^ q *
        σ ^ (Fintype.card (InfinitePlace E × n' × n) + 2 * q) * ‖v‖ := by
        gcongr
        exact Complex.re_le_norm v
    _ ≤ _ := by gcongr

end TauCeti.WeilData
