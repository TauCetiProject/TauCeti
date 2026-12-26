/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Nebentypus
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.CrossLevel

/-!
# Realization of embeddings of newform coefficient fields

Every embedding of the coefficient field into ℂ determines a unique newform of the same level
and weight. The embedding transports all positive-index Fourier coefficients and every value of
the nebentypus. This follows by extending the embedding to a complex automorphism and applying
uniqueness of the Fourier expansion. The newform realizing an embedding `φ` of the coefficient
field of `f` is the Galois conjugate `f^φ` of `f`.

The conjugate `f^φ` is also the unique newform of level `N` and weight `k` whose Hecke eigenvalues
at the primes `p ∤ N`, outside any finite set, are the images under `φ` of those of `f`: these
eigenvalues are its coefficients at the primes, which determine its nebentypus and then, by strong
multiplicity one, the newform. Conjugation by embeddings composes: `φ` identifies the coefficient
field of `f` with that of `f^φ`, and conjugating `f^φ` by an embedding `ψ` of the latter is
conjugating `f` by `ψ ∘ φ`.

The realization and uniqueness statements also appear in David Kurniadi Angdinata's LeanBridge,
commit `ac7c63720660`, in `Newform/GaloisActionOnNewforms.lean` and `Newform/Embedding.lean`.

## Main definitions

* `HeckeRing.GL2.Newform.galoisConjugate f φ`: the conjugate `f^φ` of a newform `f` by an
  embedding `φ` of its coefficient field into `ℂ`.
* `HeckeRing.GL2.Newform.coefficientFieldEquivGaloisConjugate f φ`: the isomorphism `φ` of the
  coefficient field of `f` onto that of `f^φ`.

## Main results

* `HeckeRing.GL2.Newform.existsUnique_qExpansion_coeff_eq_map`: every embedding of the
  coefficient field is realized by a unique newform of the same level and weight.
* `HeckeRing.GL2.Newform.qExpansion_coeff_galoisConjugate`: `aₙ(f^φ) = φ(aₙ(f))` for `n ≥ 1`.
* `HeckeRing.GL2.Newform.galoisConjugate_eq_iff`: `f^φ` is the only newform with these
  coefficients.
* `HeckeRing.GL2.Newform.galoisConjugate_injective`: distinct embeddings give distinct conjugates.
* `HeckeRing.GL2.Newform.qExpansion_galoisConjugate_of_forall_apply_eq`,
  `HeckeRing.GL2.Newform.χ_galoisConjugate_of_forall_apply_eq`: for every ring endomorphism `σ` of
  `ℂ` extending `φ`, the `q`-expansion of `f^φ` is that of `f` with `σ` applied to every
  coefficient, and its nebentypus is `σ ∘ χ_f`.
* `HeckeRing.GL2.Newform.eigenvalue_galoisConjugate`: `λₙ(f^φ) = φ(λₙ(f))` at every index `n`
  coprime to the level.
* `HeckeRing.GL2.Newform.galoisConjugate_eq_iff_forall_prime_eigenvalue`,
  `HeckeRing.GL2.Newform.galoisConjugate_eq_of_forall_notMem_prime_eigenvalue_eq`: `f^φ` is the
  unique newform with the conjugated eigensystem, the Hecke eigenvalues at the good primes
  transported by `φ`, outside any finite set of primes.
* `HeckeRing.GL2.Newform.CoefficientField_galoisConjugate`: the coefficient field of `f^φ` is
  `φ(K_f)`.
* `HeckeRing.GL2.Newform.galoisConjugate_galoisConjugate`,
  `HeckeRing.GL2.Newform.galoisConjugate_galoisConjugate_symm`: the composition and inverse laws,
  through the isomorphism `HeckeRing.GL2.Newform.coefficientFieldEquivGaloisConjugate` of `K_f`
  onto the coefficient field of `f^φ`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
-/

public section

open UpperHalfPlane TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Every embedding of the coefficient field is realized by a unique newform at the same
level and weight, with the transported nebentypus. -/
theorem existsUnique_qExpansion_coeff_eq_map (f : Newform N k) (φ : CoefficientField f →+* ℂ) :
    ∃! g : Newform N k,
      (∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
        φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩) ∧
      ∀ u : (ZMod N)ˣ, (g.χ u : ℂ) = φ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ := by
  obtain ⟨σ, hσ⟩ :=
    IntermediateField.exists_ringEquiv_apply_eq_of_isAlgebraic (CoefficientField f) φ
  obtain ⟨g, hg⟩ := f.exists_newform_qExpansion_coeff_eq_map σ
  have hc (n : ℕ+) := (hg n).trans (hσ ⟨_, coeff_mem_CoefficientField f n⟩)
  refine ⟨g, ⟨hc, χ_apply_eq_map_of_qExpansion_coeff_eq_map φ (S := ∅) (fun n _ _ ↦ hc n)⟩,
    fun g' hg' ↦ ?_⟩
  exact injective_qExpansion_coeff_pnat (funext fun n ↦ (hg'.1 n).trans (hc n).symm)

/-- The **Galois conjugate** `f^φ` of a newform `f` by an embedding `φ` of its coefficient field
into `ℂ`: the unique newform of the same level and weight whose Fourier coefficients `aₙ`,
`n ≥ 1`, are the images under `φ` of those of `f` (`existsUnique_qExpansion_coeff_eq_map`). -/
noncomputable def galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) :
    Newform N k :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose

/-- The coefficient `aₙ(f^φ)`, `n ≥ 1`, is `φ(aₙ(f))`. -/
@[simp]
theorem qExpansion_coeff_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    (n : ℕ+) : (qExpansion 1 (f.galoisConjugate φ).toCuspForm).coeff n =
      φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩ :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose_spec.1 n

/-- The nebentypus of `f^φ` is that of `f` transported by `φ`. -/
@[simp]
theorem coe_χ_galoisConjugate_apply (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    (u : (ZMod N)ˣ) :
    ((f.galoisConjugate φ).χ u : ℂ) = φ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose_spec.2 u

/-- `f^φ` is the only newform whose coefficients `aₙ`, `n ≥ 1`, are the images under `φ` of those
of `f`. -/
theorem galoisConjugate_eq_iff {f g : Newform N k} {φ : CoefficientField f →ₐ[ℚ] ℂ} :
    f.galoisConjugate φ = g ↔ ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩ := by
  refine ⟨by rintro rfl; exact f.qExpansion_coeff_galoisConjugate φ, fun h ↦ ?_⟩
  exact injective_qExpansion_coeff_pnat
    (funext fun n ↦ (f.qExpansion_coeff_galoisConjugate φ n).trans (h n).symm)

/-- The conjugate of `f` by the inclusion of its coefficient field is `f`. -/
@[simp]
theorem galoisConjugate_val (f : Newform N k) :
    f.galoisConjugate (CoefficientField f).val = f :=
  galoisConjugate_eq_iff.mpr fun _ ↦ rfl

/-- **Distinct embeddings give distinct conjugates**: `φ ↦ f^φ` is injective, since the
coefficients `aₙ(f)`, `n ≥ 1`, generate the coefficient field `K_f`. -/
theorem galoisConjugate_injective (f : Newform N k) : Function.Injective f.galoisConjugate :=
  fun φ ψ h ↦ IntermediateField.algHom_ext_of_eq_adjoin ℚ (CoefficientField_def f) <| by
    rintro _ ⟨n, rfl⟩
    rw [← f.qExpansion_coeff_galoisConjugate φ n, h, f.qExpansion_coeff_galoisConjugate ψ n]

/-- The coefficient field of `f^φ` is the image `φ(K_f)` of that of `f`: it is generated by the
coefficients `φ(aₙ(f))`. -/
theorem CoefficientField_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) :
    CoefficientField (f.galoisConjugate φ) = φ.fieldRange := by
  -- `φ` is the restriction of an automorphism `τ` of `ℂ`, so `φ(K_f) = τ(K_f)`
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic _ φ
  have hφ : φ.fieldRange = (CoefficientField f).map (τ : ℂ →ₐ[ℚ] ℂ) := by
    ext y
    simp only [AlgHom.mem_fieldRange, IntermediateField.mem_map, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, (hτ x).trans hx⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, (hτ ⟨x, hx⟩).symm.trans hxy⟩⟩
  -- `τ(K_f)` is generated by the images `τ(aₙ(f))`
  have hτK : (CoefficientField f).map (τ : ℂ →ₐ[ℚ] ℂ) = IntermediateField.adjoin ℚ
      ((τ : ℂ →ₐ[ℚ] ℂ) '' Set.range fun n : ℕ+ ↦ (qExpansion 1 f.toCuspForm).coeff n) := by
    rw [← IntermediateField.adjoin_map, ← CoefficientField_def]
  rw [CoefficientField_def (f.galoisConjugate φ), hφ, hτK, ← Set.range_comp]
  congr 2
  funext n
  exact (f.qExpansion_coeff_galoisConjugate φ n).trans (hτ ⟨_, coeff_mem_CoefficientField f n⟩).symm

/-! ### Transport by an extension of the embedding -/

/-- **Transport of the `q`-expansion**: for every ring endomorphism `σ` of `ℂ` extending `φ`, the
`q`-expansion of `f^φ` is that of `f` with `σ` applied to every coefficient, the constant
coefficients `a₀` included. -/
theorem qExpansion_galoisConjugate_of_forall_apply_eq (f : Newform N k)
    (φ : CoefficientField f →ₐ[ℚ] ℂ) {σ : ℂ →+* ℂ} (hσ : ∀ x : CoefficientField f, σ x = φ x) :
    qExpansion 1 (f.galoisConjugate φ).toCuspForm =
      PowerSeries.map σ (qExpansion 1 f.toCuspForm) := by
  ext n
  rw [PowerSeries.coeff_map]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(f.galoisConjugate φ).qExpansion_coeff_zero, f.qExpansion_coeff_zero, map_zero]
  · exact (f.qExpansion_coeff_galoisConjugate φ ⟨n, hn⟩).trans (hσ _).symm

/-- **Transport of the nebentypus**: for every ring endomorphism `σ` of `ℂ` extending `φ`, the
nebentypus of `f^φ` is `σ ∘ χ_f`. -/
theorem χ_galoisConjugate_of_forall_apply_eq (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    {σ : ℂ →+* ℂ} (hσ : ∀ x : CoefficientField f, σ x = φ x) :
    (f.galoisConjugate φ).χ = (Units.map (σ : ℂ →* ℂ)).comp f.χ := by
  ext u
  rw [coe_χ_galoisConjugate_apply, ← hσ, MonoidHom.comp_apply, Units.coe_map,
    MonoidHom.coe_ofClass]

/-! ### The conjugated eigensystem -/

/-- The Hecke eigenvalue `λₙ(f^φ)` at an index `n` coprime to the level is `φ(λₙ(f))`. -/
@[simp]
theorem eigenvalue_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) (n : ℕ+)
    (hn : Nat.Coprime (n : ℕ) N) :
    (f.galoisConjugate φ).eigenvalue n hn =
      φ ⟨f.eigenvalue n hn, eigenvalue_mem_CoefficientField f n hn⟩ := by
  rw [← (f.galoisConjugate φ).qExpansion_coeff_eq_eigenvalue n hn,
    qExpansion_coeff_galoisConjugate]
  exact congrArg φ (Subtype.ext (f.qExpansion_coeff_eq_eigenvalue n hn))

/-- **Strong multiplicity one for conjugates.** A newform `g` of level `N` and weight `k` whose
Hecke eigenvalue at every prime `p ∤ N` outside a finite set is the image under `φ` of that of `f`
is the conjugate `f^φ`. Nothing is assumed about the nebentypus of `g`: the coefficients at the
primes determine it (`Newform.χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq`). -/
theorem galoisConjugate_eq_of_forall_notMem_prime_eigenvalue_eq {f g : Newform N k}
    {φ : CoefficientField f →ₐ[ℚ] ℂ} {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N), p ∉ S →
      g.eigenvalue ⟨p, hp.pos⟩ hpN =
        φ ⟨f.eigenvalue ⟨p, hp.pos⟩ hpN, eigenvalue_mem_CoefficientField f ⟨p, hp.pos⟩ hpN⟩) :
    f.galoisConjugate φ = g := by
  have heig (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N) (hpS : p ∉ S) :
      (f.galoisConjugate φ).eigenvalue ⟨p, hp.pos⟩ hpN = g.eigenvalue ⟨p, hp.pos⟩ hpN :=
    (f.eigenvalue_galoisConjugate φ ⟨p, hp.pos⟩ hpN).trans (h p hp hpN hpS).symm
  -- the coefficients at the primes determine the nebentypus
  have hχ := χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq (f.galoisConjugate φ) g
    dvd_rfl dvd_rfl (S := S) fun p hp hpN hpS ↦
      (((f.galoisConjugate φ).qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN).trans
        (heig p hp hpN hpS)).trans (g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN).symm
  rw [ZMod.unitsMap_self, MonoidHom.comp_id, MonoidHom.comp_id] at hχ
  exact eq_of_forall_notMem_prime_eigenvalue_eq hχ heig

/-- **`f^φ` is the newform with the conjugated eigensystem** (Diamond–Shurman, §6.5): a newform
`g` of level `N` and weight `k` is the conjugate `f^φ` exactly when its Hecke eigenvalue at every
prime `p ∤ N` is the image under `φ` of that of `f`. -/
theorem galoisConjugate_eq_iff_forall_prime_eigenvalue {f g : Newform N k}
    {φ : CoefficientField f →ₐ[ℚ] ℂ} :
    f.galoisConjugate φ = g ↔ ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
      g.eigenvalue ⟨p, hp.pos⟩ hpN =
        φ ⟨f.eigenvalue ⟨p, hp.pos⟩ hpN, eigenvalue_mem_CoefficientField f ⟨p, hp.pos⟩ hpN⟩ := by
  refine ⟨?_, fun h ↦
    galoisConjugate_eq_of_forall_notMem_prime_eigenvalue_eq (S := ∅) fun p hp hpN _ ↦ h p hp hpN⟩
  rintro rfl p hp hpN
  exact f.eigenvalue_galoisConjugate φ ⟨p, hp.pos⟩ hpN

/-! ### Composition -/

/-- The isomorphism `φ` of the coefficient field `K_f` of `f` onto the coefficient field `φ(K_f)`
of its conjugate `f^φ` (`CoefficientField_galoisConjugate`). -/
noncomputable def coefficientFieldEquivGaloisConjugate (f : Newform N k)
    (φ : CoefficientField f →ₐ[ℚ] ℂ) :
    CoefficientField f ≃ₐ[ℚ] CoefficientField (f.galoisConjugate φ) :=
  φ.equivFieldRange.trans
    (IntermediateField.equivOfEq (f.CoefficientField_galoisConjugate φ).symm)

/-- The isomorphism `coefficientFieldEquivGaloisConjugate f φ` is `φ`. -/
@[simp]
theorem coe_coefficientFieldEquivGaloisConjugate_apply (f : Newform N k)
    (φ : CoefficientField f →ₐ[ℚ] ℂ) (x : CoefficientField f) :
    (f.coefficientFieldEquivGaloisConjugate φ x : ℂ) = φ x := by
  simp [coefficientFieldEquivGaloisConjugate]

/-- The isomorphism `coefficientFieldEquivGaloisConjugate f φ` sends each coefficient `aₙ(f)`,
`n ≥ 1`, to the coefficient `aₙ(f^φ)`. -/
theorem coefficientFieldEquivGaloisConjugate_coeff (f : Newform N k)
    (φ : CoefficientField f →ₐ[ℚ] ℂ) (n : ℕ+) :
    f.coefficientFieldEquivGaloisConjugate φ ⟨_, coeff_mem_CoefficientField f n⟩ =
      ⟨_, coeff_mem_CoefficientField (f.galoisConjugate φ) n⟩ :=
  Subtype.ext (f.qExpansion_coeff_galoisConjugate φ n).symm

/-- **The composition law**: the conjugate of `f^φ` by an embedding `ψ` of its coefficient field
is the conjugate of `f` by `ψ ∘ φ`, with `φ` read as the isomorphism of `K_f` onto the coefficient
field of `f^φ`. -/
theorem galoisConjugate_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    (ψ : CoefficientField (f.galoisConjugate φ) →ₐ[ℚ] ℂ) :
    (f.galoisConjugate φ).galoisConjugate ψ =
      f.galoisConjugate (ψ.comp (f.coefficientFieldEquivGaloisConjugate φ : _ →ₐ[ℚ] _)) :=
  (galoisConjugate_eq_iff.mpr fun n ↦ by
    rw [qExpansion_coeff_galoisConjugate, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      coefficientFieldEquivGaloisConjugate_coeff]).symm

/-- **The inverse law**: conjugating `f^φ` by the inverse of the isomorphism
`coefficientFieldEquivGaloisConjugate f φ`, followed by the inclusion of `K_f`, gives back `f`. -/
@[simp]
theorem galoisConjugate_galoisConjugate_symm (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) :
    (f.galoisConjugate φ).galoisConjugate ((CoefficientField f).val.comp
      ((f.coefficientFieldEquivGaloisConjugate φ).symm : _ →ₐ[ℚ] _)) = f :=
  galoisConjugate_eq_iff.mpr fun n ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, ← coefficientFieldEquivGaloisConjugate_coeff,
      AlgEquiv.symm_apply_apply, IntermediateField.val_mk]

end HeckeRing.GL2.Newform
