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

/-!
# Genericity of duals and of unramified twists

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

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary
  Shimura varieties*, Ann. of Math. 186 (2017), Definitions 1.9 and 6.2.1.
* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Definition 4.3.1 and the remarks after it.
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
  rw [comp_apply, MonoidHom.coe_ofClass, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    Matrix.isGenericAt_transpose_iff, Matrix.coe_units_inv,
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
  rw [isStronglyGenericPrime_iff, isStronglyGenericPrime_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun P ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun σ ↦ forall_congr' fun _ ↦
      isStronglyGenericAt_charTwist_iff ?_
  obtain ⟨γ, hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q P Gal(L/F)
  rw [← hγ, Ideal.inertia_smul, Subgroup.map_le_iff_le_comap]
  intro g hg
  simp [mem_ker.1 (hχ hg)]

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
  rw [isDecomposedGenericPrime_iff, isDecomposedGenericPrime_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun Q ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun σ ↦
      forall_congr' fun _ ↦ isGenericAt_charTwist_iff (hχ Q)

end DecomposedGenericPrime

end NumberField

end MonoidHom

end
