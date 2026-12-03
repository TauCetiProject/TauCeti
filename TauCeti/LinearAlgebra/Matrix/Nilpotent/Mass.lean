/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Polynomial.Module.AEval
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.GroupTheory.DoubleCoset.Mass
public import TauCeti.RingTheory.Nilpotent.SubMulAction
import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.Nilpotent.Card

/-!
# The mass of nilpotent endomorphisms under conjugation

Let `κ` be a field with `q` elements and `V` a `κ`-vector space of dimension `n`. A nilpotent
endomorphism `f` of `V` makes `V` a module `Module.AEval' f` over `κ[X]` on which `X` acts
nilpotently, that is a module of length `n` over the power series ring `κ⟦t⟧`; conversely a
`κ⟦t⟧`-module of length `n` is an `n`-dimensional `κ`-space on which `t` acts nilpotently. Two
nilpotent endomorphisms give isomorphic modules exactly when they are conjugate, and the
automorphisms of `Module.AEval' f` are the invertible endomorphisms commuting with `f`
(`Module.AEval'.orbitRel_iff_nonempty_linearEquiv`, `Module.AEval'.stabilizerMulEquiv`). So the
groupoid of `κ⟦t⟧`-modules of length `n` is the action groupoid of `GL(V)` acting by conjugation on
the nilpotent endomorphisms of `V`, and its mass `∑_{[M]} 1 / |Aut M|` is the orbit mass of that
action (`TauCeti.nilpotentMass`, `TauCeti.nilpotentMass_eq_finsum_inv_natCard_linearEquiv`).

By the class formula the mass is `|Nil(V)| / |GL(V)|`, and the Fine–Herstein count
`|Nil(V)| = q ^ (n (n - 1))` (`TauCeti.natCard_isNilpotent_end`) evaluates it as

`mₙ = ∑_{[M]} 1 / |Aut M| = q ^ (n (n - 1)) / |GLₙ(κ)| = q⁻ⁿ / (q⁻¹; q⁻¹)ₙ`,

using `|GLₙ(κ)| = q ^ (n²) (q⁻¹; q⁻¹)ₙ`. Euler's expansion of the reciprocal of an infinite
q-Pochhammer product (`TauCeti.hasSum_inv_tprod_one_sub_mul_pow`) then sums the masses of all
lengths:

`∑_{n ≥ 0} mₙ sⁿ = ∏_{i ≥ 1} (1 - q⁻ⁱ s)⁻¹` for `|s| < q`.

For a smooth curve `X` over `𝔽_q` and a closed point `x` of degree `d`, the completed local ring is
`κ(x)⟦t⟧` with `|κ(x)| = q ^ d`, and a torsion sheaf of length `n` supported at `x` has degree
`d n`. The torsion sheaves supported at `x` therefore have the mass series
`∑_{n ≥ 0} mₙ(κ(x)) s^{d n} = ∏_{i ≥ 1} (1 - (q⁻ⁱ s)^d)⁻¹`
(`TauCeti.hasSum_nilpotentMass_mul_pow_mul`), whose `i`-th factor is the Euler factor at `x` of
the zeta function `Z_X` evaluated at `q⁻ⁱ s`. The product of these series over the closed points of
`X` is the mass series `∑_l vol(Coh_{0,l}) s^l = ∏_{i ≥ 1} Z_X(q⁻ⁱ s)` of the torsion sheaves on `X`
(Schiffmann, Theorem 4.1).

## Main definitions

* `TauCeti.nilpotentMass K V`: the mass `∑ 1 / |C(f)|` of the conjugacy classes of nilpotent
  endomorphisms `f` of `V`, where `C(f)` is the centralizer of `f` in `GL(V)`.

## Main results

* `TauCeti.nilpotentMass_eq_finsum_inv_natCard_linearEquiv`: the mass is
  `∑ 1 / |Aut_{K[X]} (AEval' f)|` over the isomorphism classes of the modules `AEval' f`.
* `TauCeti.orbitRel_nilpotentSubMulAction_iff`: two nilpotent endomorphisms are conjugate exactly
  when their `K[X]`-modules are isomorphic.
* `TauCeti.nilpotentMass_eq`: `mₙ = q ^ (n (n - 1)) / |GLₙ(K)|`.
* `TauCeti.nilpotentMass_eq_qPochhammer`: `mₙ = q⁻ⁿ / (q⁻¹; q⁻¹)ₙ`.
* `TauCeti.hasSum_nilpotentMass_mul_pow`: `∑_{n ≥ 0} mₙ sⁿ = ∏_{i ≥ 1} (1 - q⁻ⁱ s)⁻¹`.
* `TauCeti.hasSum_nilpotentMass_mul_pow_mul`: the mass series of torsion sheaves supported at a
  point of degree `d`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §4.2, Theorem 4.1, and Appendix A.
* N. J. Fine and I. N. Herstein, *The probability that a matrix be nilpotent*, Illinois J. Math.
  **2** (1958), 499–504.
-/

public section

open MulAction Module Polynomial

namespace TauCeti

section Mass

variable (K V : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- **The mass of nilpotent endomorphisms**: the orbit mass `∑ 1 / |C(f)|` of the conjugation
action of `GL(V)` on the nilpotent endomorphisms of `V`, the sum running over the conjugacy
classes and `C(f)` being the centralizer of `f` in `GL(V)`. It is the mass of the groupoid of the
`K[X]`-modules `AEval' f` with `f` nilpotent
(`TauCeti.nilpotentMass_eq_finsum_inv_natCard_linearEquiv`); for a field `K` and a
finite-dimensional `V` these are the torsion modules over `K⟦t⟧` with underlying space `V`. -/
noncomputable def nilpotentMass : ℚ :=
  orbitMass (ConjAct (Module.End K V)ˣ) (nilpotentSubMulAction (Module.End K V))

theorem nilpotentMass_def :
    nilpotentMass K V =
      orbitMass (ConjAct (Module.End K V)ˣ) (nilpotentSubMulAction (Module.End K V)) :=
  (rfl)

/-- **The nilpotent mass as a mass of torsion modules.** The mass of the nilpotent endomorphisms
of `V` is `∑ 1 / |Aut_{K[X]} (AEval' f)|`, the sum running over the conjugacy classes of nilpotent
endomorphisms `f`, that is over the isomorphism classes of the `K[X]`-modules `AEval' f`
(`Module.AEval'.orbitRel_iff_nonempty_linearEquiv`). -/
theorem nilpotentMass_eq_finsum_inv_natCard_linearEquiv :
    nilpotentMass K V =
      ∑ᶠ ω : orbitRel.Quotient (ConjAct (Module.End K V)ˣ)
          (nilpotentSubMulAction (Module.End K V)),
        (Nat.card (AEval' (ω.out : Module.End K V) ≃ₗ[K[X]]
          AEval' (ω.out : Module.End K V)) : ℚ)⁻¹ := by
  rw [nilpotentMass_def, orbitMass_def]
  refine finsum_congr fun ω ↦ ?_
  conv_lhs => rw [← Quotient.out_eq' ω, cardStabilizerOnOrbit_mk,
    SubMulAction.stabilizer_of_subMul]
  rw [Nat.card_congr (AEval'.stabilizerMulEquiv _).toEquiv]

variable {K V} in
/-- **Conjugate nilpotent endomorphisms are isomorphic torsion modules.** Two nilpotent
endomorphisms lie in the same orbit of `GL(V)` exactly when their `K[X]`-modules are
isomorphic. -/
theorem orbitRel_nilpotentSubMulAction_iff {f g : nilpotentSubMulAction (Module.End K V)} :
    orbitRel (ConjAct (Module.End K V)ˣ) (nilpotentSubMulAction (Module.End K V)) f g ↔
      Nonempty (AEval' (f : Module.End K V) ≃ₗ[K[X]] AEval' (g : Module.End K V)) := by
  rw [SubMulAction.orbitRel_of_subMul, Setoid.comap_rel,
    AEval'.orbitRel_iff_nonempty_linearEquiv]

end Mass

section FiniteField

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Finite K] [FiniteDimensional K V]

/-- **The nilpotent mass.** Over a field with `q` elements, the mass of the nilpotent
endomorphisms of an `n`-dimensional space is `q ^ (n (n - 1)) / |GLₙ(K)|`. -/
theorem nilpotentMass_eq :
    nilpotentMass K V =
      (Nat.card K : ℚ) ^ (finrank K V * (finrank K V - 1)) /
        Nat.card (GL (Fin (finrank K V)) K) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (Module.End K V) := FunLike.finite _
  have : Finite (ConjAct (Module.End K V)ˣ) :=
    .of_injective (fun u ↦ ((ConjAct.ofConjAct u : (Module.End K V)ˣ) : Module.End K V))
      (Units.val_injective.comp ConjAct.ofConjAct.injective)
  have hcard := natCard_mul_orbitMass (G := ConjAct (Module.End K V)ˣ)
    (α := nilpotentSubMulAction (Module.End K V))
  have hnil : Nat.card (nilpotentSubMulAction (Module.End K V)) =
      Nat.card {f : Module.End K V // IsNilpotent f} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_nilpotentSubMulAction)
  -- The group `GL(V)` acting by conjugation has `|GLₙ(K)|` elements.
  have hGL : Nat.card (ConjAct (Module.End K V)ˣ) = Nat.card (GL (Fin (finrank K V)) K) := by
    rw [Nat.card_congr ConjAct.ofConjAct.toEquiv,
      Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).toEquiv]
    exact natCard_linearEquiv_eq_natCard_GL K rfl rfl
  rw [hGL, hnil, natCard_isNilpotent_end] at hcard
  rw [nilpotentMass_def, eq_div_iff (Nat.cast_ne_zero.2 Nat.card_pos.ne'), mul_comm]
  exact_mod_cast hcard

/-- **The nilpotent mass as a q-Pochhammer quotient.** Over a field with `q` elements, the mass
of the nilpotent endomorphisms of an `n`-dimensional space is `q⁻ⁿ / (q⁻¹; q⁻¹)ₙ`. -/
theorem nilpotentMass_eq_qPochhammer :
    nilpotentMass K V =
      (Nat.card K : ℚ)⁻¹ ^ finrank K V /
        qPochhammer (Nat.card K : ℚ)⁻¹ (Nat.card K : ℚ)⁻¹ (finrank K V) := by
  rw [nilpotentMass_eq]
  set n := finrank K V
  set q := Nat.card K
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  -- `|GLₙ(K)| = q ^ (n²) (q⁻¹; q⁻¹)ₙ`.
  have hGL : (Nat.card (GL (Fin n) K) : ℚ) =
      (q : ℚ) ^ (n * n) * qPochhammer (q : ℚ)⁻¹ (q : ℚ)⁻¹ n := by
    have := Fintype.ofFinite K
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card,
      Nat.cast_prod_pow_sub_pow Nat.card_pos n n,
      Fin.prod_univ_eq_prod_range (fun i ↦ (q : ℚ) ^ n - (q : ℚ) ^ i),
      ← prod_range_pow_sub_pow_div_pow hq, mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  have hP : qPochhammer (q : ℚ)⁻¹ (q : ℚ)⁻¹ n ≠ 0 := by
    have : (Nat.card (GL (Fin n) K) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [hGL] at this
    exact right_ne_zero_of_mul this
  have hn : n * (n - 1) + n = n * n := by
    cases n <;> simp [Nat.mul_succ]
  rw [hGL, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hq) hP) hP, inv_pow,
    ← hn, pow_add]
  field_simp

end FiniteField

section Series

variable (K : Type*) [Field K] [Finite K] {𝕜 : Type*} [RCLike 𝕜]

/-- **The generating series of nilpotent masses.** Over a field with `q` elements, for `|s| < q`,
the masses `mₙ` of the nilpotent endomorphisms of `Kⁿ` satisfy
`∑_{n ≥ 0} mₙ sⁿ = ∏_{i ≥ 1} (1 - q⁻ⁱ s)⁻¹`. This is Euler's expansion of the reciprocal of the
infinite q-Pochhammer product `(q⁻¹ s; q⁻¹)_∞`. -/
theorem hasSum_nilpotentMass_mul_pow {s : 𝕜} (hs : ‖s‖ < Nat.card K) :
    HasSum (fun n : ℕ ↦ (nilpotentMass K (Fin n → K) : 𝕜) * s ^ n)
      (∏' i : ℕ, (1 - (Nat.card K : 𝕜)⁻¹ ^ (i + 1) * s))⁻¹ := by
  set q := Nat.card K
  have hq1 : 1 < q := Finite.one_lt_card
  have hq : ‖(q : 𝕜)⁻¹‖ < 1 := by
    rw [norm_inv, RCLike.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq1)
  have hz : ‖(q : 𝕜)⁻¹ * s‖ < 1 := by
    rw [norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_lt_one₀ (by positivity)]
    exact hs
  convert hasSum_inv_tprod_one_sub_mul_pow hq hz using 1
  · ext n
    have hP : ((qPochhammer (q : ℚ)⁻¹ (q : ℚ)⁻¹ n : ℚ) : 𝕜) =
        qPochhammer (q : 𝕜)⁻¹ (q : 𝕜)⁻¹ n := by
      have h := map_qPochhammer (Rat.castHom 𝕜) (q : ℚ)⁻¹ (q : ℚ)⁻¹ n
      rwa [Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast] at h
    rw [nilpotentMass_eq_qPochhammer, Module.finrank_fin_fun, Rat.cast_div, Rat.cast_pow,
      Rat.cast_inv, Rat.cast_natCast, hP]
    ring
  · congr 1
    exact tprod_congr fun i ↦ by ring

/-- **The local factor of torsion masses at a point of degree `d`.** If `K` has `q ^ d`
elements, then for `|s| < q`,
`∑_{n ≥ 0} mₙ s^{d n} = ∏_{i ≥ 1} (1 - (q⁻ⁱ s)^d)⁻¹`. For a closed point `x` of degree `d` of a
curve over `𝔽_q` with residue field `K`, a torsion sheaf of length `n` at `x` has degree `d n`,
and each factor `(1 - (q⁻ⁱ s)^d)⁻¹` is the Euler factor at `x` of the zeta function of the curve
evaluated at `q⁻ⁱ s`. -/
theorem hasSum_nilpotentMass_mul_pow_mul {q d : ℕ} (hK : Nat.card K = q ^ d) {s : 𝕜}
    (hs : ‖s‖ < q) :
    HasSum (fun n : ℕ ↦ (nilpotentMass K (Fin n → K) : 𝕜) * s ^ (d * n))
      (∏' i : ℕ, (1 - ((q : 𝕜)⁻¹ ^ (i + 1) * s) ^ d))⁻¹ := by
  -- A field has at least two elements, so `d ≠ 0`.
  have hd : d ≠ 0 := by
    rintro rfl
    exact (Finite.one_lt_card (α := K)).ne' (hK.trans (pow_zero q))
  have hs' : ‖s ^ d‖ < Nat.card K := by
    rw [norm_pow, hK, Nat.cast_pow]
    exact pow_lt_pow_left₀ hs (norm_nonneg s) hd
  convert hasSum_nilpotentMass_mul_pow K hs' using 1
  · ext n
    rw [pow_mul]
  · congr 1
    refine tprod_congr fun i ↦ ?_
    rw [hK, Nat.cast_pow, mul_pow, ← pow_mul, inv_pow, inv_pow, ← pow_mul, mul_comm (i + 1) d]

end Series

end TauCeti
