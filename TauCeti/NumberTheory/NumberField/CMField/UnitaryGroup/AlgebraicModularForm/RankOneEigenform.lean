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
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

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
`v ∉ {w, w.conjPlace}` with `N(v) > 2^{[E:ℚ]}` and put `K = K(v)` (`TauCeti.principalUnitaryLevel`).
The forms of level `(K, 1)` form a nonzero finite-dimensional space, since the class set is finite
and every class stabiliser is trivial. All of `U(1)(𝔸_f)` centralises `K`, so acts on this space by
commuting operators, and over `k` these have a common eigenvector `f`, with a character `χ` of
`U(1)(𝔸_f)`. At a split place `u` with `u ≠ v` and `u.conjPlace ≠ v`, the subgroup `K_u` lies in
`K`, so `f` is spherical at `u`, and `ι_u(g) f = χ(ι_u(det g)) f` because `g` is the scalar `det g`
in rank one; this gives a Hecke polynomial at `u`
(`Representation.hasSplitHeckePolynomialAt_of_det_character`). Hence `f` is spherical off `{v}`, and
so a split Hecke eigenform (`Representation.IsSphericalOff.isSplitHeckeEigenform`).

## Main results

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
  Subtype.ext (Matrix.GeneralLinearGroup.commute_of_unique (g : GL (Fin 1) 𝔸ᶠ[E]) h)

/-- There is a finite place outside `{w, w.conjPlace}` of absolute norm larger than any given
bound. -/
private theorem exists_auxiliaryPlace (w : HeightOneSpectrum (𝓞 E)) (N : ℕ) :
    ∃ v : HeightOneSpectrum (𝓞 E), v ≠ w ∧ v ≠ w.conjPlace ∧ N < Ideal.absNorm v.asIdeal := by
  obtain ⟨v, hv⟩ := ((Set.toFinite {w, w.conjPlace}).union
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le N)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, not_or, not_le] at hv
  exact ⟨v, hv.1.1, hv.1.2, hv.2⟩

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- A vector on which `U(1)(𝔸_f)` acts by a character `χ` and which is fixed by `K_u` at a split
place `u` has a Hecke polynomial at `u`. -/
private theorem exists_hasSplitHeckePolynomialAt
    {τ : Representation k (finiteAdelicUnitaryGroup E (Fin 1)) W}
    {χ : finiteAdelicUnitaryGroup E (Fin 1) →* kˣ} {f : W} (hf : f ≠ 0)
    (hχ : ∀ g, τ g f = (χ g : k) • f) {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hK : ∀ x ∈ sphericalSubgroup E (Fin 1) u hu, τ x f = f) :
    ∃ P, τ.HasSplitHeckePolynomialAt u hu f P := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (u.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (u.adicCompletion E) ϖ)
    ((IsFractionRing.injective _ _).ne hϖ.ne_zero)
  let ψ : (u.adicCompletion E)ˣ →* k := (Units.coeHom k).comp
    ((χ.comp (ofSplitPlace E (Fin 1) u hu)).comp (Matrix.GeneralLinearGroup.scalar (Fin 1)))
  refine ⟨_, τ.hasSplitHeckePolynomialAt_of_det_character ψ (fun a ↦ ?_) (fun g ↦ ?_) hϖ
    (π := π) rfl⟩
  · have hmem : ofSplitPlace E (Fin 1) u hu (Matrix.GeneralLinearGroup.scalar (Fin 1)
        (Units.map (algebraMap _ (u.adicCompletion E) :
          u.adicCompletionIntegers E →+* u.adicCompletion E).toMonoidHom a)) ∈
        sphericalSubgroup E (Fin 1) u hu := by
      rw [ofSplitPlace_mem_sphericalSubgroup_iff]
      exact ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) a,
        Matrix.GeneralLinearGroup.map_scalar _ a⟩
    have h := hK _ hmem
    rw [hχ] at h
    exact smul_left_injective k hf (h.trans (one_smul k f).symm)
  · rw [hχ]
    simp only [ψ, MonoidHom.comp_apply, Units.coeHom_apply,
      ← Matrix.GeneralLinearGroup.eq_scalar_det]

variable (V : FramedHermitianSpace E (1 : Fin 1 → ℤˣ))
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
  have : Nonempty (DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin 1))) K) := ⟨DoubleCoset.mk _ _ 1⟩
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
  set τ := coind V.finiteRationalEmbedding (V.coefficientRep ρ)
  obtain ⟨v, hvw, hvw', hv⟩ := exists_auxiliaryPlace w ((2 * Fintype.card (Fin 1)) ^ finrank ℚ E)
  obtain ⟨χ, f, hfM, hf, hχ⟩ := V.exists_eigenvector_of_level ρ hv
  have hfK := (Submodule.mem_inf.1 ((V.algebraicModularFormsOfLevel_def ρ).le hfM)).2
  have hfix : ∀ x ∈ principalUnitaryLevel E (Fin 1) v.asIdeal, τ x f = f := fun x hx ↦ by
    simpa using (mem_weightSpace.1 hfK) ⟨x, hx⟩
  -- A finite place `u ≠ v` does not contain `v`.
  have hnle {u : HeightOneSpectrum (𝓞 E)} (h : u ≠ v) : ¬ v.asIdeal ≤ u.asIdeal :=
    not_le_iff_exists_mem_notMem.2 (HeightOneSpectrum.exists_mem_notMem h)
  -- At a split place `u` with `u ≠ v` and `u.conjPlace ≠ v` there is a Hecke polynomial.
  have hex (u : HeightOneSpectrum (𝓞 E)) (hu : u.conjPlace ≠ u) (huv : u ≠ v)
      (huv' : u.conjPlace ≠ v) : ∃ Q : k[X], τ.HasSplitHeckePolynomialAt u hu f Q :=
    exists_hasSplitHeckePolynomialAt hf hχ hu fun x hx ↦ hfix x
      (sphericalSubgroup_le_principalUnitaryLevel hu (hnle huv) (hnle huv') hx)
  choose! P hP using hex
  have hS : τ.IsSphericalOff {v} f P := isSphericalOff_iff.2 ⟨hf, fun g hg ↦ hfix g
    (inf_supportedOn_le_principalUnitaryLevel (fun _ hu ↦ hnle hu) hg), hP⟩
  exact ⟨f, ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 hfM).1, P,
    hS.isSplitHeckeEigenform (Set.finite_singleton v),
    hS.hasSplitHeckePolynomialAt hw hvw.symm fun h ↦ hvw' h.symm, v, hS⟩

end TauCeti.FramedHermitianSpace
