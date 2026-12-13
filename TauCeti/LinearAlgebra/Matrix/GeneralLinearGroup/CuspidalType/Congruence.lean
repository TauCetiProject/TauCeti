/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.LinearAlgebra.Matrix.Charpoly.InvariantSubmodule
import TauCeti.LinearAlgebra.Matrix.Charpoly.ResidueField
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.Idempotent.Integral
import TauCeti.RingTheory.Idempotents.Radical

/-!
# Cuspidal types of principal congruence subgroups

Let `R` be a commutative ring, `I` an ideal and `K(I) = ker(GL n R → GL n (R ⧸ I))` the principal
congruence subgroup of level `I`. For a matrix `b` over `R` and an additive homomorphism
`u : R ⧸ I ^ 2 →+ M`, the character `k ↦ u (tr (b * (k - 1)))` of `K(I)` with values in
`Multiplicative M` is `Matrix.GeneralLinearGroup.congruenceTraceHom I b u`; it is trivial on
`K(I ^ 2)`.

When `R` is a Dedekind domain with fraction field `K` and `𝔭` is a prime ideal, this character is a
cuspidal type relative to `K` (`TauCeti.IsCuspidalType`) as soon as the reduction of `b` modulo
`𝔭` has irreducible characteristic polynomial and `u` does not vanish on the image of `𝔭`. Given
an idempotent `ε ≠ 0, 1` over `K`, take an idempotent `e` over `R` with the same column space
(`IsIdempotentElem.exists_isIdempotentElem_matrix_map`). For `x ∈ 𝔭` the elements
`1 + x * e * Y * (1 - e)` lie in `K(𝔭)` and in the unipotent radical attached to `ε`, and the
character takes the value `u (x * tr ((1 - e) * b * e * Y))` there. If all the traces
`tr ((1 - e) * b * e * Y)` lay in `𝔭`, then `(1 - e) * b * e` would vanish modulo `𝔭`: the
reduction of `b` would preserve the column space of the reduction of `e`, a nonzero proper
subspace, against the irreducibility of its characteristic polynomial.

Over a finite residue field such a `b` exists (`Matrix.exists_irreducible_charpoly_residue`), and
so does a character of the finite group `R ⧸ 𝔭 ^ 2` with values in `ℂˣ` that is nontrivial on the
image of `𝔭`. This gives a cuspidal type of `K(𝔭)` with values in `ℂˣ`, trivial on `K(𝔭 ^ 2)`.
For the ring of integers `𝒪` of a nonarchimedean local field, with uniformizer `ϖ`, it is a
cuspidal type of `1 + ϖ M_n(𝒪)` trivial on `1 + ϖ ^ 2 M_n(𝒪)`.

Over a valuation subring, `ValuationSubring.exists_cuspidal_congruence_hom` shows the same
nontriviality through Smith normal form. A Dedekind domain need not be local, the elements of
`K(𝔭)` must then have their entries in `R` itself, and the integral idempotents take the place of
Smith normal form.

## Main results

* `TauCeti.isCuspidalType_congruenceTraceHom`: over a Dedekind domain, the character
  `congruenceTraceHom 𝔭 b u` is a cuspidal type when `b` has irreducible characteristic polynomial
  modulo the prime `𝔭` and `u` does not vanish on the image of `𝔭`.
* `TauCeti.exists_isCuspidalType`: over a Dedekind domain with a nonzero prime `𝔭` of finite
  residue field, `K(𝔭)` has a cuspidal type with values in `ℂˣ` that is trivial on `K(𝔭 ^ 2)`.

## References

* C. J. Bushnell and P. C. Kutzko, *The admissible dual of `GL(N)` via compact open subgroups*,
  Annals of Mathematics Studies 129 (1993), Chapter 1, for the characters `ψ_b` of congruence
  subgroups attached to strata.
* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  `L`-functions (`Lib/GaloisRep/Main/CuspidalTypes.lean`, `New.Variety.exists_isCuspidalType`),
  <https://github.com/lsernau/grh-lean> (Apache 2.0), for the choice of `b` with irreducible
  characteristic polynomial modulo `𝔭` and of a character nontrivial on `𝔭`.
-/

public section

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

namespace TauCeti

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The trace characters are cuspidal types.** Let `R` be a Dedekind domain with fraction field
`K` and `𝔭` a prime ideal. If the reduction of `b` modulo `𝔭` has irreducible characteristic
polynomial and the additive homomorphism `u` on `R ⧸ 𝔭 ^ 2` does not vanish on the image of `𝔭`,
then the character `k ↦ u (tr (b * (k - 1)))` of the principal congruence subgroup of level `𝔭`
(`Matrix.GeneralLinearGroup.congruenceTraceHom`) is a cuspidal type relative to `K`. -/
theorem isCuspidalType_congruenceTraceHom [IsDedekindDomain R] {M : Type*} [AddCommGroup M]
    {𝔭 : Ideal R} [𝔭.IsPrime] {b : Matrix n n R}
    (hb : Irreducible (b.map (Ideal.Quotient.mk 𝔭)).charpoly) {u : R ⧸ 𝔭 ^ 2 →+ M}
    (hu : ∃ x ∈ 𝔭, u (Ideal.Quotient.mk (𝔭 ^ 2) x) ≠ 0) :
    IsCuspidalType K (GeneralLinearGroup.congruenceTraceHom 𝔭 b u) := by
  obtain ⟨x, hx, hux⟩ := hu
  have h𝔭 : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal fun h ↦ hux (by
    rw [h, Ideal.mem_bot] at hx
    rw [hx, map_zero, map_zero])
  refine isCuspidalType_iff_mul_eq.mpr fun ε hε hε₀ hε₁ ↦ ?_
  -- An integral idempotent `e` with the column space of `ε`, and a trace `c ∉ 𝔭` with `r c ≡ 1`.
  obtain ⟨e, he, hεe, heε⟩ := hε.exists_isIdempotentElem_matrix_map (R := R)
  obtain ⟨Y, hY⟩ := he.exists_trace_mul_notMem_of_irreducible_charpoly hb
    (fun h ↦ hε₀ (by rw [← heε, he.eq_zero_of_matrix_map_eq_zero _ h]; simp))
    (fun h ↦ hε₁ (by
      have h' := he.one_sub.eq_zero_of_matrix_map_eq_zero (Ideal.Quotient.mk 𝔭)
        (by simp [Matrix.map_sub, h])
      rw [sub_eq_zero] at h'
      simpa [← h'] using hεe))
  obtain ⟨r, i, hi, hri⟩ := h𝔭.exists_inv hY
  -- The element `g = 1 + Z` of the unipotent radical attached to `e`, for
  -- `Z = e * ((x * r) • Y) * (1 - e)`: it has `e * Z = Z` and `Z * e = 0`.
  obtain ⟨heZ, hZe⟩ := mem_upperBlocks_iff.mp
    (he.mul_mul_one_sub_mem_upperBlocks (k := R) ((x * r) • Y))
  set Z := e * ((x * r) • Y) * (1 - e) with hZ
  obtain ⟨g, hg⟩ : ∃ g : GL n R, (g : Matrix n n R) = 1 + Z :=
    ⟨he.radicalHom (Multiplicative.ofAdd ((x * r) • Y)), he.coe_radicalHom _⟩
  have hk : g ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk 𝔭)).ker := by
    refine (GeneralLinearGroup.mem_ker_map_quotientMk_iff 𝔭).mpr fun a c ↦ ?_
    rw [hg, ← Matrix.sub_apply, add_sub_cancel_left]
    exact mul_mul_apply_mem (fun _ _ ↦ by simpa [mul_assoc] using 𝔭.mul_mem_right _ hx) _ _ a c
  -- Over `K`, `g - 1` is the image of `Z`, which has values in the column space of `e`, that of
  -- `ε`, and vanishes on it.
  have hgZ : (g : Matrix n n R).map (algebraMap R K) - 1 = Z.map (algebraMap R K) := by
    simp [hg, Matrix.map_add]
  refine ⟨⟨g, hk⟩, ?_, ?_, ?_⟩
  · rw [hgZ, ← heZ, Matrix.map_mul, ← mul_assoc, hεe]
  · rw [hgZ, ← heε, ← mul_assoc, ← Matrix.map_mul, hZe]
    simp
  · have hbZ : b * Z = (x * r) • (b * (e * Y) * (1 - e)) := by
      simp only [hZ, mul_smul_comm, smul_mul_assoc, mul_assoc]
    have htr : (b * Z).trace = x * r * ((1 - e) * b * e * Y).trace := by
      rw [hbZ, trace_smul, trace_mul_comm, smul_eq_mul]
      simp only [mul_assoc]
    have hxr : x * r * ((1 - e) * b * e * Y).trace - x = x * -i := by
      linear_combination x * hri
    -- Modulo `𝔭 ^ 2` the trace is the class of `x`, at which `u` does not vanish.
    have hq : Ideal.Quotient.mk (𝔭 ^ 2) (x * r * ((1 - e) * b * e * Y).trace) =
        Ideal.Quotient.mk (𝔭 ^ 2) x := by
      refine Ideal.Quotient.eq.mpr ?_
      rw [hxr, pow_two]
      exact Ideal.mul_mem_mul hx (neg_mem hi)
    rwa [GeneralLinearGroup.congruenceTraceHom_apply, ne_eq, ofAdd_eq_one, ← ne_eq, hg,
      add_sub_cancel_left, htr, hq]

/-- **Existence of cuspidal types.** Let `R` be a Dedekind domain with fraction field `K` and
`𝔭 ≠ ⊥` a prime ideal with finite residue field. The principal congruence subgroup
`ker(GL n R → GL n (R ⧸ 𝔭))` has a cuspidal type relative to `K` with values in `ℂˣ` that is
trivial on the principal congruence subgroup of level `𝔭 ^ 2`. -/
theorem exists_isCuspidalType [IsDedekindDomain R] {𝔭 : Ideal R} [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    [Finite (R ⧸ 𝔭)] :
    ∃ θ : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk 𝔭)).ker →* ℂˣ,
      IsCuspidalType K θ ∧ ∀ k : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk 𝔭)).ker,
        (k : GL n R) ∈ (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (𝔭 ^ 2))).ker →
          θ k = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, isCuspidalType_iff.mpr fun ε _ h₀ _ ↦ ?_, fun _ _ ↦ rfl⟩
    exact absurd (Matrix.ext fun i ↦ isEmptyElim i) h₀
  have : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal h𝔭
  let := Ideal.Quotient.field 𝔭
  -- A matrix `b` whose reduction modulo `𝔭` has irreducible characteristic polynomial: a lift of
  -- a matrix over the field `R ⧸ 𝔭` whose image in the residue field of `R ⧸ 𝔭` has one.
  have : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  have : Finite (IsLocalRing.ResidueField (R ⧸ 𝔭)) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  obtain ⟨b₀, hb₀⟩ := exists_irreducible_charpoly_residue (R := R ⧸ 𝔭) (Fintype.card n)
  obtain ⟨b, hb⟩ : ∃ b : Matrix n n R, b.map (Ideal.Quotient.mk 𝔭) =
      reindex (Fintype.equivFin n).symm (Fintype.equivFin n).symm b₀ :=
    map_surjective Ideal.Quotient.mk_surjective _
  -- A character `ψ` of the finite group `R ⧸ 𝔭 ^ 2` that is nontrivial at some `x ∈ 𝔭 \ 𝔭 ^ 2`,
  -- read as an additive homomorphism `u` to `Additive ℂˣ`.
  obtain ⟨x, hx, hx₂⟩ := exists_mem_notMem_of_lt (by simpa using Ideal.pow_succ_lt_pow h𝔭 1)
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian 𝔭) 2
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := Ideal.Quotient.mk (𝔭 ^ 2) x)).mpr
    (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  let u : R ⧸ 𝔭 ^ 2 →+ Additive ℂˣ := MonoidHom.toAdditiveRight ψ.toMonoidHom.toHomUnits
  let θ := (MulEquiv.multiplicativeAdditive ℂˣ : Multiplicative (Additive ℂˣ) →* ℂˣ).comp
    (GeneralLinearGroup.congruenceTraceHom 𝔭 b u)
  refine ⟨θ, (isCuspidalType_comp_iff (MulEquiv.injective _)).mpr ?_, fun k hk ↦ ?_⟩
  · refine isCuspidalType_congruenceTraceHom K ?_ ⟨x, hx, ?_⟩
    · rw [hb, charpoly_reindex]
      refine Polynomial.Monic.irreducible_of_irreducible_map (IsLocalRing.residue (R ⧸ 𝔭)) _
        (charpoly_monic b₀) ?_
      rwa [← charpoly_map]
    · rwa [MonoidHom.coe_toAdditiveRight, Function.comp_apply, Function.comp_apply, ne_eq,
        ofMul_eq_zero, ← Units.val_eq_one, MonoidHom.coe_toHomUnits,
        AddChar.toMonoidHom_apply, toAdd_ofAdd]
  · rw [MonoidHom.comp_apply, GeneralLinearGroup.congruenceTraceHom_eq_one_of_mem_ker_sq 𝔭 b u k hk,
      map_one]

end TauCeti
