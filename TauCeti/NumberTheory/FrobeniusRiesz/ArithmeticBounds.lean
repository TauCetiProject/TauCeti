/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RealCyclotomicConductor
public import TauCeti.NumberTheory.FrobeniusRiesz.Host
public import TauCeti.NumberTheory.FrobeniusRiesz.RootDiscriminant
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CharacterSubgroupConductor
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Quadratic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Arithmetic bounds for two-prime dyadic hosts

The finite conductor of the fixed field is the least common multiple of the base conductor,
the layer level and the two auxiliary primes. For coprime factors the auxiliary primes cost
only their square roots in the root discriminant, rather than their full product as in an
estimate using the ambient cyclotomic field.

The host and the discriminant normalization are those of Levent Alpöge's
`UpperTheory.Top.IsChiField` and `SizeQD` in the [formal proof][source] of Dirichlet GRH.

[source]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open IntermediateField NumberField TauCeti.ClassFieldTheory
open TauCeti.IsCyclotomicExtension.Rat (realCyclotomicSubfield)

namespace TauCeti.FrobeniusRiesz

variable {N n q d : ℕ} [NeZero N] {L : Type} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L]

private theorem exists_sup_quadratic_of_dyadicHost (M : IntermediateField ℚ L)
    (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3) :
    ∃ Q D : IntermediateField ℚ L,
      dyadicHost M {q, d} h₂ hQ = (M ⊔ realCyclotomicSubfield h₂) ⊔ (Q ⊔ D) ∧
      Module.finrank ℚ Q = 2 ∧ Module.finrank ℚ D = 2 ∧
      (discr Q).natAbs = q ∧ (discr D).natAbs = d := by
  have hp (p : ({q, d} : Finset ℕ)) : (p : ℕ) = q ∨ (p : ℕ) = d := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using p.property
  obtain ⟨r, hr, hE⟩ := exists_dyadicHost_eq_sup_iSup_adjoin M {q, d} h₂ hQ
    (fun p ↦ (hp p).elim (fun h ↦ h.symm ▸ hq) (fun h ↦ h.symm ▸ hd))
    (fun p ↦ (hp p).elim (fun h ↦ h.symm ▸ hq₄) (fun h ↦ h.symm ▸ hd₄))
  let i : ({q, d} : Finset ℕ) := ⟨q, by simp⟩
  let j : ({q, d} : Finset ℕ) := ⟨d, by simp⟩
  have hsup : (⨆ p, ℚ⟮r p⟯) = ℚ⟮r i⟯ ⊔ ℚ⟮r j⟯ := by
    apply le_antisymm (iSup_le fun p ↦ ?_) (sup_le (le_iSup _ i) (le_iSup _ j))
    rcases hp p with hi | hj
    · have hpi : p = i := Subtype.ext hi
      exact hpi ▸ le_sup_left
    · have hpj : p = j := Subtype.ext hj
      exact hpj ▸ le_sup_right
  have quadratic (p : ({q, d} : Finset ℕ)) (hprime : (p : ℕ).Prime) (hmod : (p : ℕ) % 4 = 3) :
      Module.finrank ℚ ℚ⟮r p⟯ = 2 ∧ (discr ℚ⟮r p⟯).natAbs = (p : ℕ) := by
    have hneg : -((p : ℕ) : ℚ) < 0 := by exact neg_lt_zero.mpr (Nat.cast_pos.mpr hprime.pos)
    have hnsq : ¬ IsSquare (-((p : ℕ) : ℚ)) := fun h ↦ hneg.not_ge h.nonneg
    have hsf : Squarefree (-((p : ℕ) : ℤ)) := (Int.squarefree_natCast.mpr hprime.squarefree).neg
    have hmod' : (-((p : ℕ) : ℤ)) % 4 = 1 := by omega
    have hdisc : discr ℚ⟮r p⟯ = Multiquadratic.fundamentalDiscriminant (-((p : ℕ) : ℤ)) :=
      Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant hsf
        (by simpa only [map_neg, map_natCast] using hr p) (by simpa using hnsq)
    refine ⟨TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (by simpa only [map_neg, map_natCast] using hr p) hnsq, ?_⟩
    rw [hdisc, Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hmod', Int.natAbs_neg,
      Int.natAbs_natCast]
  obtain ⟨hi, hdisci⟩ := quadratic i hq hq₄
  obtain ⟨hj, hdiscj⟩ := quadratic j hd hd₄
  refine ⟨ℚ⟮r i⟯, ℚ⟮r j⟯, ?_, hi, hj, hdisci, hdiscj⟩
  rw [hE, hsup]

/-- From layer one on, the finite conductor of the two-prime dyadic fixed field is the
least common multiple of the dyadic level, the base conductor and the two primes. -/
theorem absNorm_abelianConductor_finitePart_dyadicHost (M : IntermediateField ℚ L)
    (hn : 1 ≤ n) (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3) :
    Ideal.absNorm (abelianConductor ℚ (dyadicHost M {q, d} h₂ hQ)).finitePart =
      ((2 ^ (n + 2)).lcm (Ideal.absNorm (abelianConductor ℚ M).finitePart)).lcm (q.lcm d) := by
  let : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  obtain ⟨Q, D, hE, hQ₂, hD₂, hQdisc, hDdisc⟩ :=
    exists_sup_quadratic_of_dyadicHost M h₂ hQ hq hd hq₄ hd₄
  have hQf : Ideal.absNorm (abelianConductor ℚ Q).finitePart = q := by
    have h := absNorm_finitePart_abelianConductor_pow Q (hQ₂ ▸ Nat.prime_two)
    simpa [hQ₂, hQdisc] using h
  have hDf : Ideal.absNorm (abelianConductor ℚ D).finitePart = d := by
    have h := absNorm_finitePart_abelianConductor_pow D (hD₂ ▸ Nat.prime_two)
    simpa [hD₂, hDdisc] using h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  rw [hE, absNorm_abelianConductor_finitePart_sup, absNorm_abelianConductor_finitePart_sup,
    absNorm_abelianConductor_finitePart_sup, hQf, hDf,
    absNorm_abelianConductor_finitePart_realCyclotomicSubfield_two_pow (n := k) h₂,
    Nat.lcm_comm (Ideal.absNorm (abelianConductor ℚ M).finitePart)]

/-- The root discriminant of a two-prime dyadic host is at most
`lcm(2^(n+2), f) / 2 * √(q*d)`, where `f` is the finite conductor of the base field.
Only the base-and-layer part is enlarged to a full cyclotomic field. -/
theorem rootDiscr_dyadicHost_le (M : IntermediateField ℚ L)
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
  let F := ℚ⟮ζ ^ (N / S)⟯
  have : IsCyclotomicExtension {S} ℚ F := ((IsCyclotomicExtension.zeta_spec N ℚ L).pow
    (NeZero.pos N) (Nat.div_mul_cancel hS).symm).intermediateField_adjoin_isCyclotomicExtension ℚ
  obtain ⟨g⟩ := (nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd M S F).mpr
    (Nat.dvd_lcm_right _ _)
  have hMF : M ≤ F := by
    rw [← (F.val.comp g).fieldRange_of_normal]
    rintro _ ⟨x, rfl⟩
    exact (g x).property
  let F₂ := ℚ⟮ζ ^ (N / 2 ^ (n + 2))⟯
  have : IsCyclotomicExtension {2 ^ (n + 2)} ℚ F₂ :=
    ((IsCyclotomicExtension.zeta_spec N ℚ L).pow (NeZero.pos N)
      (Nat.div_mul_cancel h₂).symm).intermediateField_adjoin_isCyclotomicExtension ℚ
  have hRF : realCyclotomicSubfield (L := L) h₂ ≤ F := by
    rw [TauCeti.IsCyclotomicExtension.Rat.realCyclotomicSubfield_eq_map_maximalRealSubfield h₂ F₂]
    have hsub : ((maximalRealSubfield F₂).toIntermediateField
        (K := ℚ) fun x ↦ SubfieldClass.ratCast_mem _ x).map
        (IsScalarTower.toAlgHom ℚ F₂ L) ≤ F₂ := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    exact hsub.trans (_root_.IntermediateField.isCyclotomicExtension_le_of_dvd ℚ L _ S F₂ F
      (Nat.dvd_lcm_left ..))
  obtain ⟨Q, D, hE, _, _, hQdisc, hDdisc⟩ :=
    exists_sup_quadratic_of_dyadicHost M h₂ hQ hq hd hq₄ hd₄
  have hSeven : Even S := even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (by omega : n + 2 ≠ 0)).trans (Nat.dvd_lcm_left ..))
  exact rootDiscr_le_half_mul_sqrt_of_le_sup hSeven hQdisc hDdisc hqd hcop
    (hE.le.trans (sup_le_sup_right (sup_le hMF hRF) _))

end TauCeti.FrobeniusRiesz
