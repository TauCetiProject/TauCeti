/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CharTwist
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.StrongGenericPrimes
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Genericity of duals and of character twists

Let `r : Gal(L/F) → GL_n(k)` be a representation and `χ : Gal(L/F) → kˣ` a character. The
contragredient `r^∨ : σ ↦ (r(σ)⁻¹)ᵀ` has Frobenius eigenvalues `α_i⁻¹`, and the twist `χ ⊗ r` has
Frobenius eigenvalues `χ(σ) α_i`, where `α_i` are those of `r(σ)`. Inverting the eigenvalues
reverses each ordered ratio `α_i / α_j`, and a common scalar leaves the ratios unchanged, so both
operations preserve the conditions `α_i / α_j ≠ q` and `α_i / α_j ∉ {1, q}` for `i ≠ j`. The dual
has the same kernel as `r`, so it is unramified wherever `r` is; the twist is unramified wherever
`r` is as long as `χ` is unramified there too.

Hence genericity (in the sense of Allen–Calegari–Caraiani–Gee–Helm–Le Hung–Newton–Scholze–Taylor–
Thorne) and strong genericity (in the sense of Caraiani–Scholze) are preserved and reflected by
`r ↦ r^∨` and, at a prime where `χ` is unramified, by `r ↦ χ ⊗ r`; together they give the
invariance under `r ↦ r^∨ ⊗ χ`. This is the form in which the invariance is used for residual
representations attached to maximal ideals `𝔪` of Hecke algebras: the representation attached to
the dual ideal `𝔪^∨` is `r_𝔪^∨ ⊗ ε^{1-n}` for the mod `ℓ` cyclotomic character `ε`, which is
unramified away from `ℓ`, so once `χ` is specialised to `ε^{1-n}`, `𝔪` and `𝔪^∨` are strongly
generic at the same primes not dividing `ℓ`.

An arbitrary character `χ` can be ramified at a given decomposed generic prime and destroy the
local condition there, but the global existential conditions do not see this. Every character of
`Gal(L/F)` is unramified above each of the cofinitely many rational primes unramified in `L`, and
in positive coefficient characteristic a representation with one decomposed generic prime has
infinitely many (ACC+ Lemma 4.3.2), hence one at which `χ` is unramified. So `r` is decomposed
generic exactly when `χ ⊗ r` is. In every coefficient characteristic, one completely split
strongly generic prime already gives infinitely many, so `r` has a completely split strongly
generic prime exactly when `χ ⊗ r` has one.

## Main results

* `MonoidHom.isGenericAt_inverseTranspose_iff`,
  `MonoidHom.isStronglyGenericAt_inverseTranspose_iff`: local genericity of the dual.
* `MonoidHom.isGenericAt_charTwist_iff`, `MonoidHom.isStronglyGenericAt_charTwist_iff`: local
  genericity of a twist by a character trivial on inertia.
* `MonoidHom.isStronglyGenericPrime_inverseTranspose_iff`,
  `MonoidHom.isStronglyGenericPrime_charTwist_iff`: strong genericity at a prime of a number
  field, for the dual and for a twist by a character unramified at that prime.
* `MonoidHom.isDecomposedGenericPrime_inverseTranspose_iff`,
  `MonoidHom.isDecomposedGeneric_inverseTranspose_iff`,
  `MonoidHom.isDecomposedGenericPrime_charTwist_iff`: decomposed genericity of the dual and of a
  twist by a character unramified above the prime.
* `MonoidHom.isDecomposedGenericPrime_charTwist_iff_of_notMem_ramifiedPrimes`,
  `MonoidHom.isCompletelySplitStronglyGenericPrime_charTwist_iff_of_notMem_ramifiedPrimes`: at a
  rational prime unramified in `L`, twisting by any character preserves and reflects both
  conditions.
* `MonoidHom.isDecomposedGeneric_charTwist_iff`: in positive coefficient characteristic,
  decomposed genericity is invariant under twisting by an arbitrary character.
* `MonoidHom.exists_isCompletelySplitStronglyGenericPrime_charTwist_iff`: in every coefficient
  characteristic, the existence of a completely split strongly generic prime is invariant under
  twisting by an arbitrary character.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary
  Shimura varieties*, Ann. of Math. 186 (2017), Definitions 1.9 and 6.2.1.
* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Definition 4.3.1, the remarks after it, and Lemma 4.3.2.
-/

public section

open Ideal IsDedekindDomain NumberField

namespace MonoidHom

section Local

variable {G n K : Type*} [Group G] [Fintype n] [DecidableEq n] [Field K]
  {ρ : G →* GL n K} {I : Subgroup G} {frob : G} {q : K}

/-- **The dual of a representation is generic exactly when the representation is.** The matrix of
the dual at `frob` is the transpose of the inverse of `ρ frob`. -/
@[simp]
theorem isGenericAt_inverseTranspose_iff :
    (((Matrix.GeneralLinearGroup.inverseTranspose : GL n K ≃* GL n K) : GL n K →* GL n K).comp
      ρ).IsGenericAt I frob q ↔ ρ.IsGenericAt I frob q := by
  rw [isGenericAt_iff, isGenericAt_iff, ker_comp_of_injective _ _ (MulEquiv.injective _)]
  refine and_congr_right fun _ ↦ ?_
  simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.coe_units_inv,
    Matrix.isGenericAt_inv_iff (ρ frob).isUnit]

/-- **The dual of a representation is strongly generic exactly when the representation is.** -/
@[simp]
theorem isStronglyGenericAt_inverseTranspose_iff :
    (((Matrix.GeneralLinearGroup.inverseTranspose : GL n K ≃* GL n K) : GL n K →* GL n K).comp
      ρ).IsStronglyGenericAt I frob q ↔ ρ.IsStronglyGenericAt I frob q := by
  simp only [isStronglyGenericAt_iff_and, isGenericAt_inverseTranspose_iff]

/-- **Twisting by a character trivial on `I` preserves and reflects genericity.** The twist is
trivial on `I` exactly when `ρ` is, and its matrix at `frob` is a nonzero multiple of `ρ frob`. -/
theorem isGenericAt_charTwist_iff {χ : G →* Kˣ} (hχ : I ≤ χ.ker) :
    (χ.charTwist ρ).IsGenericAt I frob q ↔ ρ.IsGenericAt I frob q := by
  have heq (g : G) (hg : g ∈ I) : χ.charTwist ρ g = ρ g := by
    rw [charTwist_apply, mem_ker.1 (hχ hg), map_one, one_mul]
  rw [isGenericAt_iff, isGenericAt_iff, coe_charTwist_apply,
    Matrix.isGenericAt_smul_iff (χ frob).ne_zero]
  refine and_congr_left' ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [mem_ker, ← heq g hg]
    exact h hg
  · rw [mem_ker, heq g hg]
    exact h hg

/-- **Twisting by a character trivial on `I` preserves and reflects strong genericity.** -/
theorem isStronglyGenericAt_charTwist_iff {χ : G →* Kˣ} (hχ : I ≤ χ.ker) :
    (χ.charTwist ρ).IsStronglyGenericAt I frob q ↔ ρ.IsStronglyGenericAt I frob q := by
  simp only [isStronglyGenericAt_iff_and, isGenericAt_charTwist_iff hχ]

end Local

section NumberField

variable {F L k n : Type*} [Field F] [NumberField F] [Field L] [Algebra F L] [Field k]
  [Fintype n] [DecidableEq n]

section StronglyGenericPrime

variable [NumberField L] [IsGalois F L] {r : Gal(L/F) →* GL n k} {v : HeightOneSpectrum (𝓞 F)}

/-- **The dual of a representation is strongly generic at a prime exactly when the representation
is.** -/
@[simp]
theorem isStronglyGenericPrime_inverseTranspose_iff :
    (((Matrix.GeneralLinearGroup.inverseTranspose : GL n k ≃* GL n k) : GL n k →* GL n k).comp
      r).IsStronglyGenericPrime v ↔ r.IsStronglyGenericPrime v := by
  simp only [isStronglyGenericPrime_iff, isStronglyGenericAt_inverseTranspose_iff]

/-- **Twisting by a character unramified at `v` preserves and reflects strong genericity at `v`.**
It suffices that `χ` kill the inertia group of one prime `Q` of `L` above `v`: the inertia groups
above `v` are conjugate, and the kernel of `χ` is normal. -/
theorem isStronglyGenericPrime_charTwist_iff {χ : Gal(L/F) →* kˣ} (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] (hχ : Q.inertia Gal(L/F) ≤ χ.ker) :
    (χ.charTwist r).IsStronglyGenericPrime v ↔ r.IsStronglyGenericPrime v := by
  have h (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal] : P.inertia Gal(L/F) ≤ χ.ker :=
    Ideal.inertia_le_of_liesOver v.asIdeal Q P Gal(L/F) hχ
  simp +contextual only [isStronglyGenericPrime_iff, isStronglyGenericAt_charTwist_iff, h]

end StronglyGenericPrime

section DecomposedGenericPrime

variable {r : Gal(L/F) →* GL n k} {p : ℕ}

/-- **A rational prime is decomposed generic for the dual of a representation exactly when it is
decomposed generic for the representation.** -/
@[simp]
theorem isDecomposedGenericPrime_inverseTranspose_iff :
    (((Matrix.GeneralLinearGroup.inverseTranspose : GL n k ≃* GL n k) : GL n k →* GL n k).comp
      r).IsDecomposedGenericPrime p ↔ r.IsDecomposedGenericPrime p := by
  simp only [isDecomposedGenericPrime_iff, isGenericAt_inverseTranspose_iff]

/-- **The dual of a representation is decomposed generic exactly when the representation is.** -/
@[simp]
theorem isDecomposedGeneric_inverseTranspose_iff :
    (((Matrix.GeneralLinearGroup.inverseTranspose : GL n k ≃* GL n k) : GL n k →* GL n k).comp
      r).IsDecomposedGeneric ↔ r.IsDecomposedGeneric := by
  simp only [isDecomposedGeneric_iff, isDecomposedGenericPrime_inverseTranspose_iff]

/-- **Twisting by a character unramified above `p` preserves and reflects decomposed genericity
at `p`.** -/
theorem isDecomposedGenericPrime_charTwist_iff {χ : Gal(L/F) →* kˣ}
    (hχ : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
      Q.inertia Gal(L/F) ≤ χ.ker) :
    (χ.charTwist r).IsDecomposedGenericPrime p ↔ r.IsDecomposedGenericPrime p := by
  simp +contextual only [isDecomposedGenericPrime_iff, isGenericAt_charTwist_iff, hχ]

end DecomposedGenericPrime

section Global

variable [NumberField L] {r : Gal(L/F) →* GL n k} {p : ℕ}

omit [NumberField F] in
/-- Every character of `Gal(L/F)` is unramified above a rational prime unramified in `L`. -/
private theorem inertia_le_ker_of_notMem_ramifiedPrimes (χ : Gal(L/F) →* kˣ) (hpp : p.Prime)
    (hp : p ∉ NumberField.ramifiedPrimes L) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] : Q.inertia Gal(L/F) ≤ χ.ker := by
  have hur : Algebra.IsUnramifiedIn (𝓞 L) (span {(p : ℤ)}) := by simpa [hpp] using hp
  exact (inertia_eq_bot_of_isUnramifiedIn hur Q).trans_le bot_le

/-- **Away from the primes ramified in `L`, twisting by any character preserves and reflects
decomposed genericity.** Every character of `Gal(L/F)` is unramified above a rational prime that
is unramified in `L`. -/
theorem isDecomposedGenericPrime_charTwist_iff_of_notMem_ramifiedPrimes
    (χ : Gal(L/F) →* kˣ) (hp : p ∉ NumberField.ramifiedPrimes L) :
    (χ.charTwist r).IsDecomposedGenericPrime p ↔ r.IsDecomposedGenericPrime p := by
  by_cases hpp : p.Prime
  · exact isDecomposedGenericPrime_charTwist_iff fun Q _ _ ↦
      inertia_le_ker_of_notMem_ramifiedPrimes χ hpp hp Q
  · exact iff_of_false (fun h ↦ hpp h.prime) fun h ↦ hpp h.prime

variable [IsGalois F L]

/-- **Decomposed genericity is invariant under twisting by a character.** If the coefficient field
`k` has positive characteristic, a representation `r` is decomposed generic exactly when its twist
`χ ⊗ r` by an arbitrary, possibly ramified, character `χ : Gal(L/F) →* kˣ` is. A decomposed generic
representation has decomposed generic primes outside the finitely many primes ramified in `L`, and
`χ` is unramified above those. -/
theorem isDecomposedGeneric_charTwist_iff (hk : ringChar k ≠ 0) (χ : Gal(L/F) →* kˣ) :
    (χ.charTwist r).IsDecomposedGeneric ↔ r.IsDecomposedGeneric := by
  suffices h : ∀ (χ : Gal(L/F) →* kˣ) (r : Gal(L/F) →* GL n k),
      r.IsDecomposedGeneric → (χ.charTwist r).IsDecomposedGeneric from
    ⟨fun h' ↦ charTwist_inv_charTwist (χ := χ) (ρ := r) ▸ h χ⁻¹ _ h', h χ r⟩
  intro χ r hr
  obtain ⟨p, hpL, hp⟩ :=
    hr.exists_isDecomposedGenericPrime_notMem hk (NumberField.finite_ramifiedPrimes (K := L))
  exact isDecomposedGeneric_iff.mpr
    ⟨p, (isDecomposedGenericPrime_charTwist_iff_of_notMem_ramifiedPrimes χ hpL).mpr hp⟩

/-- **Away from the primes ramified in `L`, twisting by any character preserves and reflects
complete splitting with strong genericity.** -/
theorem isCompletelySplitStronglyGenericPrime_charTwist_iff_of_notMem_ramifiedPrimes
    (χ : Gal(L/F) →* kˣ) (hp : p ∉ NumberField.ramifiedPrimes L) :
    (χ.charTwist r).IsCompletelySplitStronglyGenericPrime p ↔
      r.IsCompletelySplitStronglyGenericPrime p := by
  by_cases hpp : p.Prime
  · have hχ := inertia_le_ker_of_notMem_ramifiedPrimes χ hpp hp
    simp +contextual only [isCompletelySplitStronglyGenericPrime_iff_forall_isStronglyGenericAt,
      isStronglyGenericAt_charTwist_iff, hχ]
  · exact iff_of_false (fun h ↦ hpp h.prime) fun h ↦ hpp h.prime

/-- **The existence of a completely split strongly generic prime is invariant under twisting by
a character.** A representation `r` has a completely split strongly generic prime exactly when
its twist `χ ⊗ r` by an arbitrary, possibly ramified, character `χ : Gal(L/F) →* kˣ` has one. One
such prime gives one outside the finitely many primes ramified in `L`, and `χ` is unramified
above those. -/
theorem exists_isCompletelySplitStronglyGenericPrime_charTwist_iff (χ : Gal(L/F) →* kˣ) :
    (∃ p, (χ.charTwist r).IsCompletelySplitStronglyGenericPrime p) ↔
      ∃ p, r.IsCompletelySplitStronglyGenericPrime p := by
  suffices h : ∀ (χ : Gal(L/F) →* kˣ) (r : Gal(L/F) →* GL n k),
      (∃ p, r.IsCompletelySplitStronglyGenericPrime p) →
        ∃ p, (χ.charTwist r).IsCompletelySplitStronglyGenericPrime p from
    ⟨fun h' ↦ charTwist_inv_charTwist (χ := χ) (ρ := r) ▸ h χ⁻¹ _ h', h χ r⟩
  rintro χ r ⟨p, hp⟩
  obtain ⟨p', hpL, hp'⟩ := hp.exists_isCompletelySplitStronglyGenericPrime_notMem
    (NumberField.finite_ramifiedPrimes (K := L))
  exact ⟨p', (isCompletelySplitStronglyGenericPrime_charTwist_iff_of_notMem_ramifiedPrimes χ
    hpL).mpr hp'⟩

end Global

end NumberField

end MonoidHom

end
