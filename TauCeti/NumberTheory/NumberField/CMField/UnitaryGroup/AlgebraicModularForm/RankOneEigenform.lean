/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FreeLevel.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Support
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.DeterminantCharacter
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.PrincipalLevel
import TauCeti.NumberTheory.NumberField.FinitePlace.AbsNorm

/-!
# Hecke eigenforms on the definite unitary group of rank one

Let `E` be a CM field, `V` a definite hermitian space of rank one with an adelic frame and `ρ` a
nonzero finite-dimensional representation of the archimedean unitary group (a weight) over an
algebraically closed field `k`.
For every split finite place `w` of `E` there is an algebraic modular form of coefficients `ρ` on
`V` that is a split Hecke eigenform (`Representation.IsSplitHeckeEigenform`) and is spherical at
`w`, with the Hecke polynomial of its system at `w`. It is moreover spherical off a single finite
place (`Representation.IsSphericalOff`).

The proof uses that `U(1)(𝔸_f) ⊆ GL_1(𝔸_f)` is commutative. Choose a finite place
`v ∉ {w, w.conjPlace}` with `N(v) > 2^{[E:ℚ]}`
(`NumberField.HeightOneSpectrum.exists_notMem_lt_absNorm`) and put `K = K(v)`
(`TauCeti.principalUnitaryLevel`). The forms of level `(K, 1)` form a nonzero finite-dimensional
space, since the class set is finite and every class stabiliser is trivial. All of `U(1)(𝔸_f)`
centralises `K`, so acts on this space by commuting operators, and over `k` these have a common
eigenvector `f`, with a character `χ` of `U(1)(𝔸_f)`. At a split place `u` with `u ≠ v` and
`u.conjPlace ≠ v`, the subgroup `K_u` lies in `K`, so `f` is spherical at `u`, and
`ι_u(g) f = χ(ι_u(det g)) f` because `g` is the scalar `det g` in rank one; this gives a Hecke
polynomial at `u` (`Representation.exists_hasSplitHeckePolynomialAt_of_character`). Hence `f` is
spherical off `{v}`, and so a split Hecke eigenform
(`Representation.IsSphericalOff.isSplitHeckeEigenform`).

## Main results

* `TauCeti.FramedHermitianSpace.exists_isSphericalOff_character_rank_one`: for a finite place
  `w`, some algebraic modular form is an eigenvector of all of `U(1)(𝔸_f)`, with a character `χ`,
  and is spherical off a single finite place `v ∉ {w, w.conjPlace}`.
* `TauCeti.FramedHermitianSpace.exists_isSplitHeckeEigenform_rank_one`: for a split place `w`,
  some algebraic modular form is a split Hecke eigenform with system `P`, has Hecke polynomial
  `P w` at `w`, and is spherical off a single finite place with polynomials `P`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/ClassField/Avatar/LocalGlobalCompatibility.lean`, declaration
`New.GaloisRep.exists_eigenform_rank_one`. That proof spans the forms of a principal level by
eigenforms spherical off `v`; here commutativity in rank one gives a common eigenvector directly.
-/

public section

open IsDedekindDomain NumberField Polynomial Filter Module Representation
open TauCeti.finiteAdelicUnitaryGroup
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The finite adelic unitary group of rank one is commutative. -/
private theorem commute_fin_one (g h : finiteAdelicUnitaryGroup E (Fin 1)) : Commute g h :=
  Subtype.ext (Matrix.GeneralLinearGroup.commute_of_subsingleton (g : GL (Fin 1) 𝔸ᶠ[E]) h)

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
  (V : FramedHermitianSpace E (1 : Fin 1 → ℤˣ))
  (ρ : Representation k (infiniteAdelicUnitaryGroup E (1 : Fin 1 → ℤˣ)) W)

/-- At a principal level `K` of large norm the forms of level `(K, 1)` are nonzero and
finite-dimensional, so some nonzero form among them is an eigenvector of `U(1)(𝔸_f)`, which
centralises `K`. -/
private theorem exists_eigenvector_of_level [IsAlgClosed k] [FiniteDimensional k W]
    [Nontrivial W] {I : Ideal (𝓞 E)}
    (hI : (2 * Fintype.card (Fin 1)) ^ finrank ℚ E < Ideal.absNorm I) :
    ∃ (χ : finiteAdelicUnitaryGroup E (Fin 1) →* kˣ) (f : _),
      f ∈ V.algebraicModularFormsOfLevel ρ (principalUnitaryLevel E (Fin 1) I) 1 ∧ f ≠ 0 ∧
        ∀ g, coind V.finiteRationalEmbedding (V.coefficientRep ρ) g f = (χ g : k) • f := by
  set K := principalUnitaryLevel E (Fin 1) I
  have hI0 : I ≠ ⊥ := fun h ↦ by simp [h, Ideal.absNorm_bot] at hI
  have hK := isUnitaryLevel_principalUnitaryLevel (ι := Fin 1) hI0
  have := (hK.hasFiniteType_finiteRationalPoints V).finite_doubleCoset
  -- The class set is finite and nonempty and every class stabiliser is trivial.
  have : Nontrivial (V.algebraicModularFormsOfLevel ρ K 1) := by
    refine Module.nontrivial_of_finrank_pos (R := k) ?_
    rw [V.finrank_algebraicModularFormsOfLevel_eq_natCard_mul ρ hK.isOpen
      fun g ↦ V.mackeySubgroup_eq_bot_of_le_principalUnitaryLevel hI le_rfl g]
    exact Nat.mul_pos Nat.card_pos Module.finrank_pos
  let ι : finiteAdelicUnitaryGroup E (Fin 1) →*
      Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E (Fin 1))) :=
    (MonoidHom.id _).codRestrict _ fun g ↦
      Subgroup.mem_centralizer_iff.2 fun h _ ↦ (commute_fin_one h g).eq
  let σ : finiteAdelicUnitaryGroup E (Fin 1) →*
      Module.End k (V.algebraicModularFormsOfLevel ρ K 1) :=
    (V.algebraicModularFormsOfLevelCentralizerAction ρ (1 : K →* k)).comp ι
  obtain ⟨χ, f, hf, hχ⟩ := exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed
    (K := k) (V := V.algebraicModularFormsOfLevel ρ K 1) σ
    fun g h _ ↦ (commute_fin_one g h).map σ
  refine ⟨χ, f.val, f.property, fun h ↦ hf (Subtype.ext h), fun g ↦ ?_⟩
  refine Subtype.ext (funext fun x ↦ ?_)
  simpa [σ, ι, coe_coind_apply] using congrArg (fun φ : V.algebraicModularFormsOfLevel ρ K 1 ↦
    φ.val.val x) (hχ g)

/-- **Rank-one eigenforms with their character.** On a definite hermitian space `V` of rank one
over a CM field `E`, for every nonzero finite-dimensional representation `ρ` of the archimedean
unitary group over an algebraically closed field `k` and every finite place `w`, there are a
character `χ` of `U(1)(𝔸_f)` and an algebraic modular form `f` of coefficients `ρ` with
`g • f = χ(g) f` for every `g`, spherical off `{v}` with polynomials `P` for a finite place
`v ∉ {w, w.conjPlace}`. -/
theorem exists_isSphericalOff_character_rank_one [IsAlgClosed k] [FiniteDimensional k W]
    [Nontrivial W] (w : HeightOneSpectrum (𝓞 E)) :
    ∃ (χ : finiteAdelicUnitaryGroup E (Fin 1) →* kˣ), ∃ f ∈ V.algebraicModularForms ρ,
      (∀ g, coind V.finiteRationalEmbedding (V.coefficientRep ρ) g f = (χ g : k) • f) ∧
      ∃ (v : HeightOneSpectrum (𝓞 E)) (P : HeightOneSpectrum (𝓞 E) → k[X]), v ≠ w ∧
        v ≠ w.conjPlace ∧
        (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).IsSphericalOff {v} f P := by
  set τ := coind V.finiteRationalEmbedding (V.coefficientRep ρ)
  obtain ⟨v, hvS, hv⟩ := NumberField.HeightOneSpectrum.exists_notMem_lt_absNorm
    (Set.toFinite {w, w.conjPlace}) ((2 * Fintype.card (Fin 1)) ^ finrank ℚ E)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvS
  obtain ⟨hvw, hvw'⟩ := hvS
  obtain ⟨χ, f, hfM, hf, hχ⟩ := V.exists_eigenvector_of_level ρ hv
  have hfK := (Submodule.mem_inf.1 ((V.algebraicModularFormsOfLevel_def ρ).le hfM)).2
  have hfix : ∀ x ∈ principalUnitaryLevel E (Fin 1) v.asIdeal, τ x f = f :=
    mem_weightSpace_comp_subgroup_subtype_one_iff.mp hfK
  -- A finite place `u ≠ v` does not contain `v`.
  have hnle {u : HeightOneSpectrum (𝓞 E)} (h : u ≠ v) : ¬ v.asIdeal ≤ u.asIdeal :=
    not_le_iff_exists_mem_notMem.2 (HeightOneSpectrum.exists_mem_notMem h)
  -- At a split place `u` with `u ≠ v` and `u.conjPlace ≠ v` there is a Hecke polynomial.
  have hex (u : HeightOneSpectrum (𝓞 E)) (hu : u.conjPlace ≠ u) (huv : u ≠ v)
      (huv' : u.conjPlace ≠ v) : ∃ Q : k[X], τ.HasSplitHeckePolynomialAt u hu f Q :=
    exists_hasSplitHeckePolynomialAt_of_character hχ fun x hx ↦ hfix x
      (sphericalSubgroup_le_principalUnitaryLevel hu (hnle huv) (hnle huv') hx)
  choose! P hP using hex
  have hS : τ.IsSphericalOff {v} f P := isSphericalOff_iff.2 ⟨hf, fun g hg ↦ hfix g
    (inf_supportedOn_le_principalUnitaryLevel (fun _ hu ↦ hnle hu) hg), hP⟩
  exact ⟨χ, f, ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 hfM).1, hχ, v, P, hvw, hvw', hS⟩

/-- **Rank-one Hecke eigenforms.** On a definite hermitian space `V` of rank one over a CM field
`E`, for every nonzero finite-dimensional representation `ρ` of the archimedean unitary group over
an algebraically closed field `k` and every split finite place `w`, there is an algebraic modular
form `f` of coefficients `ρ` that is a split Hecke eigenform for a system `P` of polynomials (in
particular `f ≠ 0`), with Hecke polynomial `P w` at `w`. Moreover `f` is spherical off `{v}` with
polynomials `P`, for some finite place `v`. -/
theorem exists_isSplitHeckeEigenform_rank_one [IsAlgClosed k] [FiniteDimensional k W]
    [Nontrivial W] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) :
    ∃ f ∈ V.algebraicModularForms ρ, ∃ P : HeightOneSpectrum (𝓞 E) → k[X],
      (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).IsSplitHeckeEigenform f P ∧
      (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).HasSplitHeckePolynomialAt w hw f
        (P w) ∧
      ∃ v, (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).IsSphericalOff {v} f P := by
  obtain ⟨-, f, hf, -, v, P, hvw, hvw', hS⟩ := V.exists_isSphericalOff_character_rank_one ρ w
  exact ⟨f, hf, P, hS.isSplitHeckeEigenform (Set.finite_singleton v),
    hS.hasSplitHeckePolynomialAt hw (Ne.symm hvw) fun h ↦ hvw' h.symm, v, hS⟩

end TauCeti.FramedHermitianSpace
