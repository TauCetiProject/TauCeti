/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CharacterSubgroupConductor
public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Compositum

/-!
# Root discriminant bound inside a cyclotomic-times-auxiliary compositum

Let `F`, `Q`, `D` be intermediate fields of a number field `L / ℚ`, where `F` is the cyclotomic
field of even level `N`, `Q` is Galois over `ℚ`, `|disc Q| = q`, `|disc D| = d`, `q` is coprime
to `d` and `N` is coprime to `q * d`. Then every intermediate field `E ≤ F ⊔ (Q ⊔ D)` has root
discriminant at most `(N / 2) * √(q * d)`.

The proof bounds `rd_E` by the root discriminant of `F ⊔ (Q ⊔ D)`, which is multiplicative over
the two coprime pieces. The cyclotomic factor is at most `N / 2` because `N` is even, and the
root discriminants of `Q` and `D` are at most `√q` and `√d`.

The motivating use is the root discriminant condition in Levent Alpöge's `SizeQD` for the cyclic
hosts of his formal proof of the Riemann hypothesis for Dirichlet L-functions, where `Q` and `D`
are the two auxiliary quadratic fields of discriminants `-q` and `-d`. For the two-prime dyadic
host over a base field of finite conductor `f`, if `q`, `d`, and `lcm(2^(n+2), f)` are pairwise
coprime, this gives `rd_E ≤ lcm(2^(n+2), f) / 2 * √(q * d)` (`rootDiscr_dyadicHost_le`): the
auxiliary primes enter only at their square roots, rather than with their full product as in an
estimate using the ambient cyclotomic field.
-/

public section

open NumberField TauCeti.ClassFieldTheory

namespace TauCeti.FrobeniusRiesz

/-- Let `F` be the cyclotomic field of even level `N` and `Q`, `D` intermediate fields of `L / ℚ`
with `Q` Galois, `|disc Q| = q`, `|disc D| = d`, `q` coprime to `d` and `N` coprime to `q * d`.
Then every `E ≤ F ⊔ (Q ⊔ D)` has root discriminant at most `(N / 2) * √(q * d)`. -/
theorem rootDiscr_le_half_mul_sqrt_of_le_sup {L : Type*} [Field L] [NumberField L]
    {E F Q D : IntermediateField ℚ L} {N q d : ℕ} [NeZero N]
    [IsCyclotomicExtension {N} ℚ F] [IsGalois ℚ Q] (hN : Even N)
    (hQ : (discr Q).natAbs = q) (hD : (discr D).natAbs = d)
    (hqd : q.Coprime d) (hcop : N.Coprime (q * d)) (hE : E ≤ F ⊔ (Q ⊔ D)) :
    rootDiscr E ≤ (N : ℝ) / 2 * √((q : ℝ) * d) := by
  have hQD : IsCoprime (discr Q) (discr D) := by
    rwa [Int.isCoprime_iff_nat_coprime, hQ, hD]
  have hNQD : IsCoprime (discr F) (discr (Q ⊔ D : IntermediateField ℚ L)) := by
    rw [Int.isCoprime_iff_nat_coprime, NumberField.natAbs_discr_sup_of_isCoprime_discr hQD, hQ, hD]
    rw [IsCyclotomicExtension.Rat.natAbs_discr (n := N) (K := ↥F)]
    apply Nat.Coprime.coprime_div_left _ (Nat.prod_primeFactors_pow_totient_ediv_dvd N)
    obtain ⟨hq, hd⟩ := Nat.coprime_mul_iff_right.mp hcop
    exact ((hq.pow_right _).mul_right (hd.pow_right _)).pow_left _
  let : Algebra E (F ⊔ (Q ⊔ D) : IntermediateField ℚ L) :=
    (IntermediateField.inclusion hE).toAlgebra
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {N} ℚ F
  have hupper : rootDiscr (Q ⊔ D : IntermediateField ℚ L) ≤ √((q : ℝ) * d) := by
    rw [NumberField.rootDiscr_sup_eq_mul_of_isCoprime_discr hQD, Real.sqrt_mul (by positivity)]
    exact mul_le_mul (hQ ▸ NumberField.rootDiscr_le_sqrt_natAbs_discr Q)
      (hD ▸ NumberField.rootDiscr_le_sqrt_natAbs_discr D)
      (by positivity [NumberField.one_le_rootDiscr D]) (by positivity)
  calc
    _ ≤ rootDiscr (F ⊔ (Q ⊔ D) : IntermediateField ℚ L) :=
      NumberField.rootDiscr_le_of_extension E _
    _ = rootDiscr F * rootDiscr (Q ⊔ D : IntermediateField ℚ L) :=
      NumberField.rootDiscr_sup_eq_mul_of_isCoprime_discr hNQD
    _ ≤ _ := mul_le_mul (IsCyclotomicExtension.Rat.rootDiscr_le_half_of_even N F hN)
      hupper (by positivity [NumberField.one_le_rootDiscr (↥(Q ⊔ D))]) (by positivity)

/-- Let `f` be the finite conductor of the base field. If `q` and `d` are coprime and
`lcm(2^(n+2), f)` is coprime to `q * d`, the root discriminant of the two-prime dyadic host is at
most `lcm(2^(n+2), f) / 2 * √(q * d)`. -/
theorem rootDiscr_dyadicHost_le {N n q d : ℕ} [NeZero N] {L : Type} [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L)
    (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3) (hqd : q.Coprime d)
    (hcop : ((2 ^ (n + 2)).lcm (Ideal.absNorm (abelianConductor ℚ M).finitePart)).Coprime
      (q * d)) :
    rootDiscr (dyadicHost M {q, d} h₂ hQ) ≤
      ((2 ^ (n + 2)).lcm (Ideal.absNorm (abelianConductor ℚ M).finitePart) : ℝ) / 2 *
        Real.sqrt ((q : ℝ) * d) := by
  let : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  let f := Ideal.absNorm (abelianConductor ℚ M).finitePart
  let S := (2 ^ (n + 2)).lcm f
  have hf : f ∣ N :=
    (nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd M N L).mp ⟨M.val⟩
  have hS : S ∣ N := Nat.lcm_dvd h₂ hf
  have : NeZero S := ⟨(Nat.pos_of_dvd_of_pos hS (NeZero.pos _)).ne'⟩
  let ζ := IsCyclotomicExtension.zeta N ℚ L
  let F := IntermediateField.adjoin ℚ {ζ ^ (N / S)}
  have : IsCyclotomicExtension {S} ℚ F := ((IsCyclotomicExtension.zeta_spec N ℚ L).pow
    (NeZero.pos N) (Nat.div_mul_cancel hS).symm).intermediateField_adjoin_isCyclotomicExtension ℚ
  have hMF : M ≤ F := (le_iff_absNorm_abelianConductor_finitePart_dvd M F S).mpr
    (Nat.dvd_lcm_right _ _)
  let F₂ := IntermediateField.adjoin ℚ {ζ ^ (N / 2 ^ (n + 2))}
  have : IsCyclotomicExtension {2 ^ (n + 2)} ℚ F₂ :=
    ((IsCyclotomicExtension.zeta_spec N ℚ L).pow (NeZero.pos N)
      (Nat.div_mul_cancel h₂).symm).intermediateField_adjoin_isCyclotomicExtension ℚ
  have hRF : TauCeti.IsCyclotomicExtension.Rat.realCyclotomicSubfield (L := L) h₂ ≤ F :=
    (TauCeti.IsCyclotomicExtension.Rat.realCyclotomicSubfield_le h₂ F₂).trans
      (IntermediateField.isCyclotomicExtension_le_of_dvd ℚ L _ S F₂ F (Nat.dvd_lcm_left ..))
  obtain ⟨Q, D, hE, _, _, hQdisc, hDdisc⟩ :=
    exists_dyadicHost_pair_eq_sup_quadratic M h₂ hQ hq hd hq₄ hd₄
  have hSeven : Even S := even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (by omega : n + 2 ≠ 0)).trans (Nat.dvd_lcm_left ..))
  exact rootDiscr_le_half_mul_sqrt_of_le_sup hSeven hQdisc hDdisc hqd hcop
    (hE.le.trans (sup_le_sup_right (sup_le hMF hRF) _))

end TauCeti.FrobeniusRiesz
