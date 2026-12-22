/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Coefficient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Equivariance
public import TauCeti.Analysis.Normed.Module.SeparatedSum
public import TauCeti.Analysis.HeisenbergModel.Fock.Decay

/-!
# Kernels of conjugate-weighted sums over the characters modulo an ideal

Let `E` be a CM field with Weil data `W`, `θ` a bounded form on the space of data of `Hom(S, T)`,
`a`, `b` characters of `U(1)` of weights `γ`, `γ′`, and `𝔪` a conjugation-free modulus. For a
finite family `Ψ_t` of functions of residues modulo `𝔪 Ô`, a polynomial `P` with Fock vector
`v_P` and a point `p`, weight each `Ψ_t` by the conjugate of its kernel at `p`:
`Ψ = Σ_t conj θ^{a,b}[Ψ_t, P](p) · Ψ_t`. Then for real points `x`, `y`
`θ^{a,b}[Ψ, P](p (x, y)) = Σ_t θ_{a,b}(Ω(x, y) v_P ⊗ (lift Ψ_t · vac); p) · c_t`, where
`c_t = conj θ^{a,b}[Ψ_t, P](p)` and `Ω` is the real Weil action of the pair with weights `γ`,
`γ′`. At `x = y = 1` this is the sum of the squared moduli `|θ^{a,b}[Ψ_t, P](p)|²`.

If `θ` is a theta functional of the rational vectors `Λ` of `Hom(S, T)`, the summation formula
writes each product `θ_{a,b}(f; p) · conj θ_{a,b}(f′; p)` as the sum over `q ∈ Λ` of
`⟨f′, ϱ(p⁻¹ q) f⟩`. For the family of the characters `x ↦ ψ_𝔪(x·c)` modulo `𝔪`, the sum over the
characters of these coefficients keeps only the `q` with `(p⁻¹ q)_f` divisible by `𝔪`
(`TauCeti.WeilData.sum_innerSL_modDatum_completedIdealAddChar_dataHeisenbergRep`), so the kernel
of `Ψ` at `p (x, y)` is a sum over those `q` of Fock coefficients `⟨v_P, ϱ(κ⁻¹ z_∞) Ω(x, y) v_P⟩`,
`z = p⁻¹ q`. The term of `q = 0` is a multiple of `⟨v_P, Ω(x, y) v_P⟩`; when `Λ` moved by `p` has
no short vectors, the decay of Fock coefficients and a packing bound bound the other terms.

## Main results

* `TauCeti.WeilData.modKernel_sum_smul_left`: the kernel modulo `𝔪` is linear in the function of
  residues, for finite sums.
* `TauCeti.WeilData.modKernel_sum_conj_smul_mul_ofInfinite`: the kernel of a conjugate-weighted
  sum at `p (x, y)`, and `TauCeti.WeilData.modKernel_sum_conj_smul`: its value at `p`.
* `TauCeti.WeilData.hasSum_innerSL_dataHeisenbergRep_onHom_inv`: the summation formula for theta
  kernels.
* `TauCeti.WeilData.hasSum_sum_pairTheta_modDatum_completedIdealAddChar`,
  `TauCeti.WeilData.hasSum_modKernel_sum_conj_smul_completedIdealAddChar`: the sums over the
  characters modulo `𝔪`, as sums over the lattice.
* `TauCeti.WeilData.norm_sub_apply_zero_le_of_hasSum`: a sum over a separated family is close to
  its term at `0`, by the packing bound `TauCeti.summable_and_tsum_inv_dist_pow_le_of_separated`.
* `TauCeti.WeilData.norm_toLp_pow_mul_norm_innerSL_heisenbergRep_realPairWeil_le`: decay of the
  Fock coefficients of the real Weil action of a pair.
* `TauCeti.WeilData.norm_modKernel_sum_conj_smul_completedIdealAddChar_sub_le`: if the lattice
  vectors `p⁻¹ q` divisible by `𝔪` have real coordinates of norm at least `m`, the kernel of the
  character sum is within `c · (4(A + N))^N ‖σ‖^{#ι + 2N} ⟨v_P, v_P⟩ (5 / m)^{2N}` of
  `c · ⟨v_P, Ω(x, y) v_P⟩`.

## Attribution

Adapted from `New.Rows.modKernel_expect_traceChar` and from the first steps of the proof of
`New.Rows.norm_mean_theta_sub_fockInner_le` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the family
is that of the trace characters of matrices modulo `𝔪` and the sum is a mean; here the first
results are stated for any finite family, and the characters are the dot-product characters of
`(Ô / 𝔪 Ô)^{n′ × n}`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open ComplexConjugate
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {a b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {ι : Type*}

/-- The kernel modulo `𝔪` is linear in the function of residues, for finite sums:
`θ^{a,b}[Σ_t c_t Ψ_t, P] = Σ_t c_t θ^{a,b}[Ψ_t, P]`. -/
theorem modKernel_sum_smul_left (A : Finset ι) (c : ι → ℂ)
    (Ψ : ι → (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (∑ t ∈ A, c t • Ψ t) P p =
      ∑ t ∈ A, c t * W.modKernel a b h₄ h₇ θ h𝔪 (Ψ t) P p := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert t A ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht, modKernel_add_left, modKernel_smul_left, ih]

variable {γ γ' : InfinitePlace E → ℤ}

/-- **Kernels of conjugate-weighted sums**: if `a`, `b` have weights `γ`, `γ′` and
`Ψ = Σ_t conj θ^{a,b}[Ψ_t, P](p) · Ψ_t`, then for real points `x`, `y`
`θ^{a,b}[Ψ, P](p (x, y)) = Σ_t θ_{a,b}(Ω(x, y) v_P ⊗ (lift Ψ_t · vac); p) · c_t`, where
`c_t = conj θ^{a,b}[Ψ_t, P](p)` and `Ω` is the real Weil action of the pair with weights `γ`,
`γ′`. -/
theorem modKernel_sum_conj_smul_mul_ofInfinite [Fintype ι]
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (Ψ : ι → (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (∑ t, conj (W.modKernel a b h₄ h₇ θ h𝔪 (Ψ t) P p) • Ψ t) P
        (p * (ofInfinite E s x, ofInfinite E s' y)) =
      ∑ t, W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪 (Ψ t)
          (realPairWeil Φ s s' γ γ' (x, y) (Fock.polyVector _ P))) p *
        conj (W.modKernel a b h₄ h₇ θ h𝔪 (Ψ t) P p) := by
  rw [modKernel_sum_smul_left]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [modKernel_mul, W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb, mul_comm]

/-- At the point itself, the kernel of the conjugate-weighted sum is the sum of the squared moduli:
`θ^{a,b}[Σ_t conj θ^{a,b}[Ψ_t, P](p) · Ψ_t, P](p) = Σ_t |θ^{a,b}[Ψ_t, P](p)|²`. -/
theorem modKernel_sum_conj_smul [Fintype ι]
    (Ψ : ι → (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (∑ t, conj (W.modKernel a b h₄ h₇ θ h𝔪 (Ψ t) P p) • Ψ t) P p =
      ∑ t, (‖W.modKernel a b h₄ h₇ θ h𝔪 (Ψ t) P p‖ ^ 2 : ℝ) := by
  rw [modKernel_sum_smul_left]
  push_cast
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_comm, Complex.mul_conj']

section Bound

open scoped Matrix.Norms.L2Operator

local notation "ε" => Fock.blockSign (InfinitePlace E) (pairSigns s' s)

/-- **A sum dominated by its term at `0`**: let `f` have sum `K`, vanish off a set `S`, and let
`Y` send `S` to an `m`-separated family of a real space of dimension below `N`, at norm at least
`m` off `0`. If `‖Y q‖ ^ N · ‖f q‖ ≤ C` on `S` away from `0`, then `‖K - f 0‖ ≤ C · (5 / m) ^ N`. -/
theorem norm_sub_apply_zero_le_of_hasSum {Q V : Type*} [Zero Q] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : Q → ℂ} {K : ℂ} (hf : HasSum f K) {S : Set Q}
    (hS : ∀ q ∉ S, f q = 0) (Y : Q → V) {m : ℝ} (hm : 0 < m)
    (hsep : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → m ≤ dist (Y q) (Y q'))
    (hfar : ∀ q ∈ S, q ≠ 0 → m ≤ ‖Y q‖) {N : ℕ} (hN : Module.finrank ℝ V < N) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ q ∈ S, q ≠ 0 → ‖Y q‖ ^ N * ‖f q‖ ≤ C) :
    ‖K - f 0‖ ≤ C * (5 / m) ^ N := by
  classical
  -- Remove the term at `0` and restrict to `S \ {0}`.
  set s : Set Q := {q | q ∈ S ∧ q ≠ 0}
  have h1 : HasSum (Function.update f 0 0) (K - f 0) := by
    simpa [neg_add_eq_sub] using hf.update 0 0
  have hsupp : Function.support (Function.update f 0 0) ⊆ s := fun q hq ↦ by
    by_cases h0 : q = 0
    · subst h0
      simp at hq
    · rw [Function.mem_support, Function.update_of_ne h0] at hq
      exact ⟨by_contra fun h ↦ hq (hS q h), h0⟩
  have h2 : HasSum (fun q : s ↦ f q) (K - f 0) := by
    rw [← hasSum_subtype_iff_of_support_subset hsupp] at h1
    convert h1 using 2 with q
    exact (Function.update_of_ne q.prop.2 _ _).symm
  -- Bound the terms by the packing bound for the separated points `Y q`.
  obtain ⟨hsum, hle⟩ := summable_and_tsum_inv_dist_pow_le_of_separated (v := fun q : s ↦ Y q)
    (x := 0) hm (fun q q' hqq' ↦ hsep q q.prop.1 q' q'.prop.1 fun h ↦ hqq' (Subtype.ext h))
    (fun q ↦ by rw [dist_zero_right]; exact hfar q q.prop.1 q.prop.2) hN
  refine (h2.norm_le_of_bounded (hsum.mul_left C).hasSum fun q ↦ ?_).trans ?_
  · have hpos : 0 < ‖Y q‖ := hm.trans_le (hfar q q.prop.1 q.prop.2)
    rw [dist_zero_right, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos N), mul_comm]
    exact hC q q.prop.1 q.prop.2
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hle hC0

/-- The Fock coefficients of the real Weil action of a pair decay: for `P` homogeneous of degree
`d`, `A ≥ d + #ι` and any `N`, `‖y‖^{2N} |⟨v_P, ϱ(y) Ω(x, y′) v_P⟩|` is at most
`(4(A + N))^N ‖σ‖^{#ι + 2N} ⟨v_P, v_P⟩`, where `σ` is the unitary of `z ↦ y′_w z x_w⁻¹`. -/
theorem norm_toLp_pow_mul_norm_innerSL_heisenbergRep_realPairWeil_le
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s')
    (Y : InfinitePlace E × n' × n → ℂ) {A : ℕ}
    (hA : d + Fintype.card (InfinitePlace E × n' × n) ≤ A) (N : ℕ) :
    ‖WithLp.toLp 2 Y‖ ^ (2 * N) * ‖ReproducingModel.innerSL (Fock.polyVector ε P)
        (ReproducingModel.heisenbergRep Y (realPairWeil Φ s s' γ γ' (x, y)
          (Fock.polyVector ε P)))‖ ≤
      (4 * (A + N)) ^ N * ‖((Fock.piPairHom s' s (InfinitePlace E)
          (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) :
            GL (InfinitePlace E × n' × n) ℂ) :
              Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
          (Fintype.card (InfinitePlace E × n' × n) + 2 * N) *
        (ReproducingModel.innerSL (Fock.polyVector ε P) (Fock.polyVector ε P)).re := by
  have hc : ‖(Fock.piPairCharacter s' s (InfinitePlace E) γ (-γ')
      (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) : ℂ)‖ = 1 := by
    simp [Fock.piPairCharacter_apply]
  rw [realPairWeil_apply, Fock.piPairWeil_def, _root_.smul_apply, map_smul,
    map_smul, norm_smul, hc, one_mul]
  exact Fock.norm_toLp_pow_mul_norm_innerSL_heisenbergRep_weilRep_le hP _ Y hA N

end Bound

omit [DecidableEq (InfinitePlace E)] in
/-- Divisibility by `𝔪` of `α⁻¹ u_f` is stable under differences. -/
private theorem exists_coe_eq_smul_snd_sub
    {κ : Type*} {u u' : (κ → InfiniteAdeleRing E) × (κ → 𝔸ᶠ[E])}
    (h : ∃ z : κ → integralAdeles (𝓞 E) E,
      (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧ (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • u.2)
    (h' : ∃ z : κ → integralAdeles (𝓞 E) E,
      (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧ (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • u'.2) :
    ∃ z : κ → integralAdeles (𝓞 E) E,
      (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧
        (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • (u - u').2 := by
  obtain ⟨z, hz, hzu⟩ := h
  obtain ⟨z', hz', hzu'⟩ := h'
  refine ⟨z - z', fun i ↦ sub_mem (hz i) (hz' i), ?_⟩
  rw [Prod.snd_sub, smul_sub, ← hzu, ← hzu']
  rfl

/-- The real dimension of `ℂ^κ` with the `L²` norm is `2 #κ`. -/
private theorem finrank_real_withLp_two (κ : Type*) [Fintype κ] :
    Module.finrank ℝ (WithLp 2 (κ → ℂ)) = 2 * Fintype.card κ := by
  rw [(WithLp.linearEquiv 2 ℝ (κ → ℂ)).finrank_eq, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

section Theta

open MeasureTheory

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)}
  [MeasurableAdd (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)] [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]

omit [DecidableEq (InfinitePlace E)] in
/-- **The summation formula for theta kernels**: for a theta functional `θ` of the rational vectors
`Λ` of `Hom(S, T)`, `θ_{a,b}(f; p) · conj θ_{a,b}(f′; p) = Σ_{q ∈ Λ} ⟨f′, ϱ(p⁻¹ q) f⟩`, the
series converging absolutely. -/
theorem hasSum_innerSL_dataHeisenbergRep_onHom_inv
    (hθ : ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (f f' : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    HasSum (fun q ↦ ReproducingModel.innerSL f' (W.dataHeisenbergRep (pairSigns s' s)
        (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q) f))
      (W.pairTheta a b h₄ h₇ θ f p * conj (W.pairTheta a b h₄ h₇ θ f' p)) := by
  have h := hθ.hasSum_innerSL (W.isSelfDualLattice_rationalVectors (S.hom T))
    (W.pairWeilRep s s' a b h₄ h₇ p f) (W.pairWeilRep s s' a b h₄ h₇ p f')
  rw [pairTheta_apply, pairTheta_apply]
  convert h using 1
  funext q
  -- Apply the unitary `ω_{a,b}(p)`, which moves `ϱ(p⁻¹ q)` to `ϱ(q)`.
  rw [← W.innerSL_pairWeilRep a b h₄ h₇ p, W.pairWeilRep_dataHeisenbergRep, smul_smul, ← map_mul,
    mul_inv_cancel, map_one, one_smul, dataHeisenbergRep_eq]

variable {t : (𝔸ᶠ[E])ˣ} (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
  ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

open scoped Classical in
/-- **Sums over the characters modulo `𝔪` of products of theta kernels**: for a theta functional
`θ` of the rational vectors `Λ` of `Hom(S, T)`, the sum over the characters `x ↦ ψ_𝔪(x·b)` of
`θ_{a,b}(w ⊗ F_b; p) · conj θ_{a,b}(v ⊗ F_b; p)` is the sum over `q ∈ Λ` of the Fock coefficients
`⟨v, ϱ(κ⁻¹ z_∞) w⟩`, `z = p⁻¹ q`, times `#(Ô / 𝔪 Ô)^{n′ × n} · semi(α⁻¹ z_f)⁻¹` if
`α⁻¹ z_f ∈ (𝔪 Ô)^{n′ × n}` and `0` otherwise. -/
theorem hasSum_sum_pairTheta_modDatum_completedIdealAddChar
    (hθ : ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ)
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (v w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    HasSum (fun q ↦
        ReproducingModel.innerSL v (ReproducingModel.heisenbergRep
          (W.realCoord.symm (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).1) w) *
        if ∃ y : n' × n → integralAdeles (𝓞 E) E, (∀ i, y i ∈ completedIdeal E 𝔪.finitePart) ∧
            (fun i ↦ (y i : 𝔸ᶠ[E])) = W.α⁻¹ • (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).2
        then (((W.semichar
            (W.α⁻¹ • (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).2))⁻¹ : Circle) : ℂ) *
          (Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ) ^
            Fintype.card (n' × n)
        else 0)
      (∑ c : n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart,
        W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪
            (fun x ↦ (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ)) w) p *
          conj (W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪
            (fun x ↦ (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ)) v)
            p)) := by
  -- Sum the summation formulas of the characters, and sum over the characters term by term.
  set χ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) →
      (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ :=
    fun c x ↦ (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
      𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ) with hχ
  have h := hasSum_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) ↦
    W.hasSum_innerSL_dataHeisenbergRep_onHom_inv (a := a) (b := b) (h₄ := h₄) (h₇ := h₇) hθ
      (W.modDatum (ε := pairSigns s' s) h𝔪 (χ c) w) (W.modDatum (ε := pairSigns s' s) h𝔪 (χ c) v) p
  convert h using 1
  funext q
  simp only [hχ]
  rw [W.sum_innerSL_modDatum_completedIdealAddChar_dataHeisenbergRep h𝔪 ht]

open scoped Classical in
/-- **The kernel of the character sum as a lattice sum**: let `θ` be a theta functional of the
rational vectors `Λ` of `Hom(S, T)`, `a`, `b` of weights `γ`, `γ′`, and weight each character
`χ_c(x) = ψ_𝔪(x·c)` modulo `𝔪` by the conjugate of its kernel at `p`:
`Ψ = Σ_c conj θ^{a,b}[χ_c, P](p) · χ_c`. Then for real points `x`, `y`, `θ^{a,b}[Ψ, P](p (x, y))` is
the sum over `q ∈ Λ` of the Fock coefficients `⟨v_P, ϱ(κ⁻¹ z_∞) Ω(x, y) v_P⟩`, `z = p⁻¹ q`, times
`#(Ô / 𝔪 Ô)^{n′ × n} · semi(α⁻¹ z_f)⁻¹` if `α⁻¹ z_f ∈ (𝔪 Ô)^{n′ × n}` and `0` otherwise. -/
theorem hasSum_modKernel_sum_conj_smul_completedIdealAddChar
    (hθ : ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s') :
    HasSum (fun q ↦
        ReproducingModel.innerSL (Fock.polyVector _ P) (ReproducingModel.heisenbergRep
          (W.realCoord.symm (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).1)
          (realPairWeil Φ s s' γ γ' (x, y) (Fock.polyVector _ P))) *
        if ∃ z : n' × n → integralAdeles (𝓞 E) E, (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧
            (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).2
        then (((W.semichar
            (W.α⁻¹ • (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).2))⁻¹ : Circle) : ℂ) *
          (Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ) ^
            Fintype.card (n' × n)
        else 0)
      (W.modKernel a b h₄ h₇ θ h𝔪 (∑ c, conj (W.modKernel a b h₄ h₇ θ h𝔪
          (fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ)) P p) •
          fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ c) : ℂ)) P
        (p * (ofInfinite E s x, ofInfinite E s' y))) := by
  rw [W.modKernel_sum_conj_smul_mul_ofInfinite h𝔪 ha hb]
  simp only [modKernel_apply]
  exact W.hasSum_sum_pairTheta_modDatum_completedIdealAddChar h𝔪 ht hθ _ _ p

open scoped Matrix.Norms.L2Operator in
open scoped Classical in
/-- **The kernel of the character sum is close to a Fock coefficient**: in the setting of
`hasSum_modKernel_sum_conj_smul_completedIdealAddChar`, let `P` be homogeneous of degree `d`,
`A ≥ d + #ι` and `N > #ι` with `ι = Φ × n′ × n`, and suppose that for every nonzero `q ∈ Λ` with
`α⁻¹ z_f ∈ (𝔪 Ô)^{n′ × n}`, `z = p⁻¹ q`, the real coordinates `κ⁻¹ z_∞` have norm at least
`m > 0`. Then `θ^{a,b}[Ψ, P](p (x, y))` differs from `c · ⟨v_P, Ω(x, y) v_P⟩`,
`c = #(Ô / 𝔪 Ô)^{n′ × n}`, by at most
`c · (4(A + N))^N ‖σ‖^{#ι + 2N} ⟨v_P, v_P⟩ · (5 / m)^{2N}`, with `σ` the unitary of
`z ↦ y_w z x_w⁻¹`. -/
theorem norm_modKernel_sum_conj_smul_completedIdealAddChar_sub_le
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
    (hN : Fintype.card (InfinitePlace E × n' × n) < N) {m : ℝ} (hm : 0 < m)
    (hfar : ∀ q : n' × n → E, q ≠ 0 →
      (∃ z : n' × n → integralAdeles (𝓞 E) E, (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧
        (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).2) →
      m ≤ ‖WithLp.toLp 2 (W.realCoord.symm (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q).1)‖) :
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
        (5 / m) ^ (2 * N) := by
  have h := W.hasSum_modKernel_sum_conj_smul_completedIdealAddChar (h₄ := h₄) (h₇ := h₇) h𝔪 ht
    hθ ha hb P p x y
  set c := Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)
  set Z : (n' × n → E) → (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E]) :=
    fun q ↦ onHom E s s' p⁻¹ • (S.hom T).rationalVectors q with hZ
  have hZsub (q q' : n' × n → E) : Z (q - q') = Z q - Z q' := by
    simp only [hZ, map_sub, smul_sub]
  set C : ℝ := (4 * (A + N)) ^ N * ‖((Fock.piPairHom s' s (InfinitePlace E)
    (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) :
      GL (InfinitePlace E × n' × n) ℂ) :
        Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
    (Fintype.card (InfinitePlace E × n' × n) + 2 * N) *
    (ReproducingModel.innerSL (Fock.polyVector (Fock.blockSign (InfinitePlace E)
      (pairSigns s' s)) P) (Fock.polyVector _ P)).re
  have hC0 : 0 ≤ C := le_trans (by positivity)
    (norm_toLp_pow_mul_norm_innerSL_heisenbergRep_realPairWeil_le (Φ := Φ) (γ := γ) (γ' := γ')
      hP x y 0 hA N)
  -- The divisibility condition holds at `0`.
  have h0 : ∃ z : n' × n → integralAdeles (𝓞 E) E,
      (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧ (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • (Z 0).2 :=
    ⟨0, fun _ ↦ zero_mem _, by funext i; simp [hZ]⟩
  have key := norm_sub_apply_zero_le_of_hasSum h (S := {q | ∃ z : n' × n → integralAdeles (𝓞 E) E,
      (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧ (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • (Z q).2})
    (fun q hq ↦ mul_eq_zero_of_right _ (ite_eq_right_of_eq_false _ _ (eq_false hq)))
    (fun q ↦ WithLp.toLp 2 (W.realCoord.symm (Z q).1)) hm
    (fun q hq q' hq' hne ↦ by
      rw [dist_eq_norm, ← WithLp.toLp_sub, ← map_sub, ← Prod.fst_sub, ← hZsub]
      exact hfar _ (sub_ne_zero.2 hne) (by
        have := W.exists_coe_eq_smul_snd_sub hq hq'
        rwa [← hZsub] at this))
    (fun q hq hne ↦ hfar q hne hq) (N := 2 * N) (by rw [finrank_real_withLp_two]; omega)
    (C := c ^ Fintype.card (n' × n) * C) (by positivity) (fun q hq _ ↦ by
      have hd := norm_toLp_pow_mul_norm_innerSL_heisenbergRep_realPairWeil_le (Φ := Φ) (γ := γ)
        (γ' := γ') hP x y (W.realCoord.symm (Z q).1) hA N
      split_ifs with hq'
      · calc _ = (c : ℝ) ^ Fintype.card (n' × n) * (‖WithLp.toLp 2 (W.realCoord.symm (Z q).1)‖ ^
              (2 * N) * ‖ReproducingModel.innerSL (Fock.polyVector _ P)
                (ReproducingModel.heisenbergRep (W.realCoord.symm (Z q).1)
                  (realPairWeil Φ s s' γ γ' (x, y) (Fock.polyVector _ P)))‖) := by
              simp only [norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_natCast]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
      · exact absurd hq hq')
  refine le_of_eq_of_le ?_ key
  -- The term of `q = 0` is `c · ⟨v_P, Ω(x, y) v_P⟩`.
  congr 2
  split_ifs with h0'
  · simp only [map_zero, smul_zero, Prod.fst_zero, Prod.snd_zero, semichar_zero, inv_one,
      HeisenbergDatum.Representation.zero_apply, Circle.coe_one, one_mul]
    ring
  · exact absurd h0 h0'

end Theta

end TauCeti.WeilData
