/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.Algebra.Module.ZMod.PrimePowerSurjective
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Maps of Kummer type on a Galois group

Let `Ω/E` be a field extension, `ℓ` a prime, `cyc` the `ℓ`-adic cyclotomic character of
`Gal(Ω/E)` and `χ = cyc mod ℓ ^ ν` (`TauCeti.cyclotomicCharacterModPow`), with kernel `G_ν`. If
`Ω` contains all roots of unity of `ℓ`-power order, `G_ν` fixes exactly the `ℓ ^ ν`-th ones
(`TauCeti.cyclotomicCharacterModPow_eq_one_iff`); otherwise `cyc` is trivial by convention and `G_ν`
is the whole group. Let `c` be a ring automorphism of `Ω` restricting to an automorphism `τ` of `E`,
and `σ = (g ↦ c g c⁻¹)` the induced automorphism of `Gal(Ω/E)` (`RingEquiv.algAutCongr`); for a CM
field `E` and `τ` its complex conjugation, `c` is a complex conjugation of `Ω`.

A map `ψ : Gal(Ω/E) → ℤ/ℓ^ν` has **Kummer type** of exponent `e`
(`TauCeti.GaloisRep.HasKummerType`) if it is locally constant and, on `G_ν`, it is a homomorphism
with `ψ ∘ σ = -ψ` and `ψ(g a g⁻¹) = χ(g) ^ (e + 1) ψ(a)`. The motivating examples come from dual
Selmer classes over a CM field: restrict the class to `G_ν` and extend by `0` to `Gal(Ω/E)`. That
these have Kummer type is not proved here. The results below are the steps of the choice of
Taylor–Wiles places in a triangle that use only this type:

* `TauCeti.GaloisRep.exists_apply_eq_prod_mul`: conjugation separates the exponents; for `g ∈ G_ν`,
  `γ` and a finite set `s` there is `g' ∈ G_ν` with `ψ g' = ∏_{a ∈ s} (χ(γ) ^ d - χ(γ) ^ a) ψ g` for
  every `ψ` of Kummer type of any exponent `d`.
* `TauCeti.GaloisRep.exists_forall_apply_eq_zero_and_apply_eq_prod`, the separating element: let
  `ψ i` be a finite family of maps of exponents below `t` and `ψ₀` a map of exponent `e`. If the
  reductions modulo `ℓ` on `G_ν` of the `ψ i` of exponent `e` are linearly independent and that of
  `ψ₀` is not in their span, some `u ∈ G_ν` kills every `ψ i` and has
  `ψ₀ u = ∏_{k < t, k ≠ e} (χ(γ) ^ e - χ(γ) ^ k)`.
* `TauCeti.GaloisRep.HasKummerType.eventually_eq_two_mul`: for `δ, g, u ∈ G_ν`, near
  `δ ^ ℓ ^ ν · g σ(g) · u σ(u)⁻¹` a map of Kummer type takes the value `2 ψ(u)`, by
  `TauCeti.GaloisRep.apply_pow_mul_algAutCongr`.

## Provenance

Adapted from `New.Selmer.HasKummerType`, `New.Selmer.HasKummerType.map_one`, `map_inv`, `map_pow`
(`src/New/Congruences/FirstOrder/KummerMaps.lean`) and `New.Selmer.exists_apply_eq_prod_mul`,
`New.Selmer.exists_separating_element`, `New.Selmer.additive_apply_pow_mul_conj` and
`New.Selmer.HasKummerType.eventually_eq_two_mul`
(`src/New/Congruences/FirstOrder/TrianglePrimes.lean`) of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean. There `Ω` is the algebraic closure of `ℚ`,
`E` a CM field with a primitive `5040`-th root of unity and `σ` the conjugation by complex
conjugation; here `Ω/E` and `c` are arbitrary, `δ` and `g` lie in a subgroup of `G_ν` instead of the
kernel of `cyc`, and the surjectivity modulo `ℓ ^ ν` is `LinearIndependent.surjective_pi_of_cast`.
-/

public section

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]

variable [TopologicalSpace (Ω ≃ₐ[E] Ω)] {c : Ω ≃+* Ω} {τ : E ≃+* E}

variable (ℓ) in
/-- A map `ψ : Gal(Ω/E) → ℤ/ℓ^ν` has **Kummer type** of exponent `e` for the conjugation
`g ↦ c g c⁻¹` (`c` restricting to `τ` on `E`) if it is locally constant and, on the kernel `G_ν` of
the cyclotomic character `cyc` modulo `ℓ ^ ν`, it is a homomorphism that the conjugation by `c`
negates and that conjugation by any `g` multiplies by `cyc(g) ^ (e + 1)`. -/
structure HasKummerType (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) (ν e : ℕ)
    (ψ : (Ω ≃ₐ[E] Ω) → ZMod (ℓ ^ ν)) : Prop where
  /-- `ψ` is locally constant. -/
  isLocallyConstant : IsLocallyConstant ψ
  /-- `ψ` is a homomorphism on `G_ν`. -/
  map_mul {a b : Ω ≃ₐ[E] Ω} : cyclotomicCharacterModPow ℓ E Ω ν a = 1 →
    cyclotomicCharacterModPow ℓ E Ω ν b = 1 → ψ (a * b) = ψ a + ψ b
  /-- Conjugation by `c` negates `ψ` on `G_ν`. -/
  map_algAutCongr {a : Ω ≃ₐ[E] Ω} : cyclotomicCharacterModPow ℓ E Ω ν a = 1 →
    ψ (τ.algAutCongr c hc a) = -ψ a
  /-- Conjugation by `g` multiplies `ψ` by `cyc(g) ^ (e + 1)` on `G_ν`. -/
  map_conj (g : Ω ≃ₐ[E] Ω) {a : Ω ≃ₐ[E] Ω} : cyclotomicCharacterModPow ℓ E Ω ν a = 1 →
    ψ (g * a * g⁻¹) = (cyclotomicCharacterModPow ℓ E Ω ν g : ZMod (ℓ ^ ν)) ^ (e + 1) * ψ a

namespace HasKummerType

variable {hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)} {ν e : ℕ}
  {ψ : (Ω ≃ₐ[E] Ω) → ZMod (ℓ ^ ν)}

/-- A map of Kummer type vanishes at `1`. -/
theorem map_one (hψ : HasKummerType ℓ hc ν e ψ) : ψ 1 = 0 := by
  simpa using hψ.map_mul (a := 1) (b := 1) (_root_.map_one _) (_root_.map_one _)

/-- A map of Kummer type takes inverses in `G_ν` to negatives. -/
theorem map_inv (hψ : HasKummerType ℓ hc ν e ψ) {a : Ω ≃ₐ[E] Ω}
    (ha : cyclotomicCharacterModPow ℓ E Ω ν a = 1) : ψ a⁻¹ = -ψ a := by
  rw [eq_neg_iff_add_eq_zero, ← hψ.map_mul (by simp [ha]) ha, inv_mul_cancel, hψ.map_one]

/-- A map of Kummer type takes powers in `G_ν` to multiples. -/
theorem map_pow (hψ : HasKummerType ℓ hc ν e ψ) {a : Ω ≃ₐ[E] Ω}
    (ha : cyclotomicCharacterModPow ℓ E Ω ν a = 1) (n : ℕ) : ψ (a ^ n) = n * ψ a := by
  induction n with
  | zero => simp [hψ.map_one]
  | succ n ih => rw [pow_succ, hψ.map_mul (by simp [ha]) ha, ih, Nat.cast_succ, add_one_mul]

end HasKummerType

/-- **Conjugation separates the exponents.** Let `χ` be the cyclotomic character modulo `ℓ ^ ν`, and
`γ` any element. For `g` in the kernel `G_ν` of `χ` and a finite set `s` of exponents there is `g'`
in `G_ν` at which every map `ψ` of Kummer type of any exponent `d` takes the value
`∏_{a ∈ s} (χ(γ) ^ d - χ(γ) ^ a) · ψ(g)`. -/
theorem exists_apply_eq_prod_mul (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x))
    {ν : ℕ} (γ : Ω ≃ₐ[E] Ω) {g : Ω ≃ₐ[E] Ω} (hg : cyclotomicCharacterModPow ℓ E Ω ν g = 1)
    (s : Finset ℕ) :
    ∃ g' : Ω ≃ₐ[E] Ω, cyclotomicCharacterModPow ℓ E Ω ν g' = 1 ∧
      ∀ {d : ℕ} {ψ : (Ω ≃ₐ[E] Ω) → ZMod (ℓ ^ ν)}, HasKummerType ℓ hc ν d ψ →
        ψ g' = (∏ a ∈ s, ((cyclotomicCharacterModPow ℓ E Ω ν γ : ZMod (ℓ ^ ν)) ^ d -
          (cyclotomicCharacterModPow ℓ E Ω ν γ : ZMod (ℓ ^ ν)) ^ a)) * ψ g := by
  have : NeZero (ℓ ^ ν) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  set u := cyclotomicCharacterModPow ℓ E Ω ν γ with hu
  induction s using Finset.induction with
  | empty => exact ⟨g, hg, by simp⟩
  | insert a s ha ih =>
    -- Conjugating by `γ` and raising to the power `u⁻¹` multiplies a map of exponent `d` by
    -- `u ^ d`; dividing by the power `u ^ a` of the old element leaves `u ^ d - u ^ a`.
    obtain ⟨b, hb, hbψ⟩ := ih
    refine ⟨(γ * b * γ⁻¹) ^ (u⁻¹ : (ZMod (ℓ ^ ν))ˣ).val.val *
      b ^ (-(u : ZMod (ℓ ^ ν)) ^ a).val, by simp [hb], fun {d ψ} hψ ↦ ?_⟩
    have hconj : cyclotomicCharacterModPow ℓ E Ω ν (γ * b * γ⁻¹) = 1 := by simp [hb]
    calc ψ ((γ * b * γ⁻¹) ^ (u⁻¹ : (ZMod (ℓ ^ ν))ˣ).val.val * b ^ (-(u : ZMod (ℓ ^ ν)) ^ a).val)
        = (u⁻¹ : (ZMod (ℓ ^ ν))ˣ) * ((u : ZMod (ℓ ^ ν)) ^ (d + 1) * ψ b) +
            -(u : ZMod (ℓ ^ ν)) ^ a * ψ b := by
          rw [hψ.map_mul (by simp [hb]) (by simp [hb]), hψ.map_pow hconj, hψ.map_pow hb,
            hψ.map_conj γ hb, ← hu, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = ((u : ZMod (ℓ ^ ν)) ^ d - (u : ZMod (ℓ ^ ν)) ^ a) * ψ b := by
          linear_combination ((u : ZMod (ℓ ^ ν)) ^ d * ψ b) * u.inv_mul
      _ = (∏ a' ∈ insert a s, ((u : ZMod (ℓ ^ ν)) ^ d - (u : ZMod (ℓ ^ ν)) ^ a')) * ψ g := by
          rw [hbψ hψ, Finset.prod_insert ha, mul_assoc]

omit [TopologicalSpace (Ω ≃ₐ[E] Ω)] in
/-- Let `σ` be the conjugation by `c`, let `G_ν` be the kernel of the cyclotomic character modulo
`ℓ ^ ν` and `N ≤ G_ν` a subgroup, and let `f` with values in `ℤ/ℓ^ν` satisfy
`f (a * b) = f a + f b` for `a ∈ N` and `b ∈ G_ν`. If `N` contains `δ`, `g`, `σ g` and `u / σ u` and
`u` lies in `G_ν`, then
`f (δ ^ ℓ ^ ν * (g * σ g * (u / σ u))) = f g + f (σ g) + (f u - f (σ u))`; in particular the value
does not depend on `δ`. A map of Kummer type satisfies this for `N = G_ν`. -/
theorem apply_pow_mul_algAutCongr (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x))
    {ν : ℕ} {N : Subgroup (Ω ≃ₐ[E] Ω)} (hN : N ≤ (cyclotomicCharacterModPow ℓ E Ω ν).ker)
    {δ g u : Ω ≃ₐ[E] Ω} (hδ : δ ∈ N) (hg : g ∈ N) (hσg : τ.algAutCongr c hc g ∈ N)
    (hu : cyclotomicCharacterModPow ℓ E Ω ν u = 1) (hσu : u / τ.algAutCongr c hc u ∈ N)
    {f : (Ω ≃ₐ[E] Ω) → ZMod (ℓ ^ ν)}
    (hf : ∀ a ∈ N, ∀ b, cyclotomicCharacterModPow ℓ E Ω ν b = 1 → f (a * b) = f a + f b) :
    f (δ ^ ℓ ^ ν * (g * τ.algAutCongr c hc g * (u / τ.algAutCongr c hc u))) =
      f g + f (τ.algAutCongr c hc g) + (f u - f (τ.algAutCongr c hc u)) := by
  set σ := τ.algAutCongr c hc
  have h_rest : f (g * σ g * (u / σ u)) = f g + f (σ g) + f (u / σ u) := by
    rw [hf _ (N.mul_mem hg hσg) _ (hN hσu), hf g hg _ (hN hσg)]
  have h_div : f u = f (u / σ u) + f (σ u) := by
    simpa using hf (u / σ u) hσu (σ u) (by rw [cyclotomicCharacterModPow_algAutCongr, hu])
  have h_pow (n : ℕ) :
      f (δ ^ n * (g * σ g * (u / σ u))) = n • f δ + f (g * σ g * (u / σ u)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, hf δ hδ _ (hN (N.mul_mem (N.pow_mem hδ n)
        (N.mul_mem (N.mul_mem hg hσg) hσu))), ih, succ_nsmul]
      abel
  rw [h_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add, h_rest, h_div]
  abel

/-- Let `σ` be the conjugation by `c`, and let `δ`, `g` and `u` lie in the kernel `G_ν` of the
cyclotomic character modulo `ℓ ^ ν`. Near `δ ^ ℓ ^ ν * (g * σ g * (u / σ u))`, a map `ψ` of Kummer
type takes the value `2 * ψ u`. -/
theorem HasKummerType.eventually_eq_two_mul
    {hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)} {ν e : ℕ}
    {ψ : (Ω ≃ₐ[E] Ω) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ℓ hc ν e ψ) {δ g u : Ω ≃ₐ[E] Ω}
    (hδ : cyclotomicCharacterModPow ℓ E Ω ν δ = 1) (hg : cyclotomicCharacterModPow ℓ E Ω ν g = 1)
    (hu : cyclotomicCharacterModPow ℓ E Ω ν u = 1) :
    ∀ᶠ s in nhds (δ ^ ℓ ^ ν * (g * τ.algAutCongr c hc g * (u / τ.algAutCongr c hc u))),
      ψ s = 2 * ψ u := by
  have h_val : ψ (δ ^ ℓ ^ ν * (g * τ.algAutCongr c hc g * (u / τ.algAutCongr c hc u))) =
      2 * ψ u := by
    rw [apply_pow_mul_algAutCongr hc le_rfl (MonoidHom.mem_ker.2 hδ) (MonoidHom.mem_ker.2 hg)
        (by simp [MonoidHom.mem_ker, hg]) hu (by simp [MonoidHom.mem_ker, hu])
        fun a ha b hb ↦ hψ.map_mul (MonoidHom.mem_ker.1 ha) hb,
      hψ.map_algAutCongr hu, hψ.map_algAutCongr hg]
    ring
  exact h_val ▸ hψ.isLocallyConstant.eventually_eq _

/-- **The separating element.** Let `G_ν` be the kernel of the cyclotomic character `χ` modulo
`ℓ ^ ν`, let `ψ i` be a finite family of maps of Kummer type of exponents `ty i < t` and `ψ₀` one of
exponent `e`.
Suppose the reductions modulo `ℓ` on `G_ν` of the `ψ i` with `ty i = e` are linearly independent
and that of `ψ₀` is not in their span. Then some `u ∈ G_ν` has `ψ i u = 0` for all `i` and
`ψ₀ u = ∏_{k < t, k ≠ e} (χ(γ) ^ e - χ(γ) ^ k)`. -/
theorem exists_forall_apply_eq_zero_and_apply_eq_prod
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x))
    {ν t : ℕ} (γ : Ω ≃ₐ[E] Ω) (e : ℕ) {I : Type*} [Finite I] {ty : I → ℕ}
    (hty : ∀ i, ty i < t) {ψ : I → (Ω ≃ₐ[E] Ω) → ZMod (ℓ ^ ν)}
    (hψ : ∀ i, HasKummerType ℓ hc ν (ty i) (ψ i))
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I // ty i = e} ↦
      fun g : (cyclotomicCharacterModPow ℓ E Ω ν).ker ↦ ((ψ i g).cast : ZMod ℓ))
    {ψ₀ : (Ω ≃ₐ[E] Ω) → ZMod (ℓ ^ ν)} (hψ₀ : HasKummerType ℓ hc ν e ψ₀)
    (h_notMem : (fun g : (cyclotomicCharacterModPow ℓ E Ω ν).ker ↦ ((ψ₀ g).cast : ZMod ℓ)) ∉
      Submodule.span (ZMod ℓ) (Set.range fun i : {i : I // ty i = e} ↦
        fun g : (cyclotomicCharacterModPow ℓ E Ω ν).ker ↦ ((ψ i g).cast : ZMod ℓ))) :
    ∃ u : Ω ≃ₐ[E] Ω, cyclotomicCharacterModPow ℓ E Ω ν u = 1 ∧ (∀ i, ψ i u = 0) ∧
      ψ₀ u = ∏ k ∈ (Finset.range t).erase e,
        ((cyclotomicCharacterModPow ℓ E Ω ν γ : ZMod (ℓ ^ ν)) ^ e -
          (cyclotomicCharacterModPow ℓ E Ω ν γ : ZMod (ℓ ^ ν)) ^ k) := by
  -- `ψ₀` and the maps of exponent `e` are additive on `G_ν`, and together onto `ℤ/ℓ^ν`.
  let Φ (o : Option {i : I // ty i = e}) :
      Additive (cyclotomicCharacterModPow ℓ E Ω ν).ker →+ ZMod (ℓ ^ ν) :=
    AddMonoidHom.mk' (fun a ↦ o.elim (ψ₀ a.toMul) fun i ↦ ψ i a.toMul) fun a b ↦ by
      cases o with
      | none => exact hψ₀.map_mul a.toMul.property b.toMul.property
      | some i => exact (hψ i).map_mul a.toMul.property b.toMul.property
  have h_onto : Function.Surjective fun a o ↦ Φ o a := by
    refine LinearIndependent.surjective_pi_of_cast (ψ := Φ) (?_ : LinearIndependent (ZMod ℓ)
      fun o (a : (cyclotomicCharacterModPow ℓ E Ω ν).ker) ↦ ((Φ o (.ofMul a)).cast : ZMod ℓ))
    convert h_indep.option h_notMem using 1
    -- both families are, at each index, the same reduction of the same map
    funext o
    cases o <;> rfl
  obtain ⟨g, hg⟩ := h_onto fun o ↦ o.elim 1 fun _ ↦ 0
  have hg₀ : ψ₀ g.toMul = 1 := congrFun hg none
  have hg_zero (i : I) (hi : ty i = e) : ψ i g.toMul = 0 := congrFun hg (some ⟨i, hi⟩)
  -- Conjugation removes the other exponents.
  obtain ⟨u, hu, huψ⟩ := exists_apply_eq_prod_mul hc γ g.toMul.property ((Finset.range t).erase e)
  refine ⟨u, hu, fun i ↦ ?_, by rw [huψ hψ₀, hg₀, mul_one]⟩
  rw [huψ (hψ i)]
  by_cases hi : ty i = e
  · exact mul_eq_zero_of_right _ (hg_zero i hi)
  · exact mul_eq_zero_of_left (Finset.prod_eq_zero (i := ty i)
      (Finset.mem_erase.2 ⟨hi, Finset.mem_range.2 (hty i)⟩) (sub_self _)) _

end TauCeti.GaloisRep
