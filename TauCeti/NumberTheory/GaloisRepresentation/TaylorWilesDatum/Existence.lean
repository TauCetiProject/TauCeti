/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.GaloisRepresentation.TaylorWilesDatum
public import TauCeti.NumberTheory.NumberField.FiniteGaloisIntermediateField
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Evaluation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.Chebotarev.Selection
import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.RepresentationTheory.Homological.ContCohomology.UnipotentDetection
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Existence of Taylor–Wiles data detecting a space of classes

Let `F` be a number field, `ρbar : G_F →* GL₂(k)` a residual representation with open kernel, `M`
a discrete `G_F`-module over `k` on which `ker ρbar` acts trivially, and `V` a finite-dimensional
space of classes in `H¹(G_F, M)`. Suppose every nonzero `x ∈ V` is *detected* by some `σ ∈ G_F`:
the cyclotomic character mod `p ^ N` is trivial at `σ`, `ρbar σ` has two distinct eigenvalues in
`k`, and no cocycle representing `x` takes at `σ` a value in `(σ - 1) M`
(`H1.evalCoinvariants σ x ≠ 0`). Suppose also that some `σ ∈ G_F`, not required to detect any class,
has trivial cyclotomic character mod `p ^ N` and two distinct eigenvalues of `ρbar σ` in `k`; it
supplies the places beyond those needed for detection, and is an extra condition only when `V = 0`.
Then for every finite set `S` of places, every finite set `B` of excluded places and every
`q ≥ dim V` there is a Taylor–Wiles datum of level `N` with exactly `q` places, outside `S` and `B`
and of residue degree one over `ℚ`, such that a class of `V` vanishing on a decomposition group
above each of its places is zero
(`TauCeti.GaloisRep.TaylorWilesDatum.exists_of_evalCoinvariants_ne_zero`).

The places come from Chebotarev's density theorem. A cocycle `z` representing `x` is continuous
into the discrete module `M`, so it vanishes on an open subgroup `U` of `ker ρbar` on which the
cyclotomic character is trivial. The Frobenius lifts at suitable primes above the places of a
Chebotarev set lie in `σ U`; there `x` evaluates as at `σ`, so `x` does not vanish on the
decomposition group. Such a place has norm `≡ 1 (mod p ^ N)`, is unramified in `ρbar`, and the
Frobenius there has the eigenvalues of `ρbar σ`.

When the image of `ρbar` is conjugate to `SL(2, 𝔽_p)` with `p ≥ 5`, `M` is `ad⁰ ρbar`, and the
classes of `V` vanish on a subgroup `I` on which `ρbar` is nontrivial and unipotent, such as the
inertia group at a place where `ρbar` has unipotent ramification, every nonzero class is detected
over every fibre of `ρbar`
(`TauCeti.ContCohomology.H1.exists_evalCoinvariants_ne_zero_of_range_eq_range_mapGL`). Taking
the fibre of an element with eigenvalues `2` and `1 / 2` gives the Taylor–Wiles data
(`TauCeti.GaloisRep.TaylorWilesDatum.exists_of_range_eq_range_mapGL`). Since only the classes
vanishing on `I` need to be detected, the place at which `I` is an inertia group can be kept out
of the Taylor–Wiles data by putting it into `S`.

## Main results

* `TauCeti.GaloisRep.exists_frobeniusPrimeSet_forall_of_le_ker`: for `σ` with trivial cyclotomic
  character mod `p ^ N` and a small enough open subgroup `U`, every place `v ∤ p` of some Chebotarev
  set has norm `≡ 1 (mod p ^ N)`, is unramified in `ρbar`, has the characteristic polynomial of
  `ρbar σ` at its Frobenius lifts, and has a Frobenius lift in `σ U`.
* `TauCeti.GaloisRep.exists_frobeniusPrimeSet_forall_explicitRes1_ne_zero`: for a class detected by
  `σ`, every place `v ∤ p` of some Chebotarev set has the first three of these properties, and the
  class restricts to a nonzero class on every decomposition group above `v`.
* `TauCeti.GaloisRep.TaylorWilesDatum.exists_of_evalCoinvariants_ne_zero`: Taylor–Wiles data
  detecting a space of classes each of which is detected by some element.
* `TauCeti.GaloisRep.TaylorWilesDatum.exists_of_range_eq_range_mapGL`: Taylor–Wiles data
  detecting the classes of `H¹(G_F, ad⁰ ρbar)` that vanish on a unipotent subgroup, for an image
  conjugate to `SL(2, 𝔽_p)` and `p ≥ 5`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*, GitHub
  release v1.0.0 (2026), Lemma 3.4 and its proof.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §5.6.
-/

public section

open IsDedekindDomain Matrix NumberField Polynomial TauCeti.ContCohomology
open scoped MatrixGroups

namespace TauCeti.GaloisRep

section Places

variable {F : Type*} [Field F] [NumberField F] {n R : Type*} [Fintype n] [DecidableEq n]
  [CommRing R] {ρbar : Field.absoluteGaloisGroup F →* GL n R} {p N : ℕ} [NeZero p]

/-- **Frobenius places near `σ`.** Let `ρbar` be a homomorphism from `G_F` to `GL_n(R)`, let `U` be
an open subgroup of `G_F` on which `ρbar` and the cyclotomic character mod `p ^ N` are trivial, and
let `σ ∈ G_F` have trivial cyclotomic character. Then there is a Chebotarev set each place `v ∤ p`
of which has norm `≡ 1 (mod p ^ N)`, is unramified in `ρbar`, has the characteristic polynomial of
`ρbar σ` at all its Frobenius lifts, and has a Frobenius lift in `σ U` at some maximal ideal above
it. -/
theorem exists_frobeniusPrimeSet_forall_of_le_ker {U : Subgroup (Field.absoluteGaloisGroup F)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup F))) (hUρ : U ≤ ρbar.ker)
    (hUχ : U ≤ (localModularCyclotomicCharacter F (p ^ N)).ker)
    {σ : Field.absoluteGaloisGroup F} (hσ : localModularCyclotomicCharacter F (p ^ N) σ = 1) :
    ∃ (L : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (C : ConjClasses (L ≃ₐ[F] L)),
      ∀ v ∈ Chebotarev.frobeniusPrimeSet F L C, (p : 𝓞 F) ∉ v.asIdeal →
        Nat.card (𝓞 F ⧸ v.asIdeal) ≡ 1 [MOD p ^ N] ∧
        (∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
          Q.under (𝓞 F) = v.asIdeal → inertiaGroup F Q ≤ ρbar.ker) ∧
        (∀ τ ∈ frobeniusSet {v},
          (ρbar τ : Matrix n n R).charpoly = (ρbar σ : Matrix n n R).charpoly) ∧
        ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
          Q.under (𝓞 F) = v.asIdeal ∧ ∃ τ, IsArithFrobAtIntegralPrime τ Q ∧ σ⁻¹ * τ ∈ U := by
  obtain ⟨L, C, hLC⟩ :=
    exists_frobeniusPrimeSet_forall_isArithFrobAtIntegralPrime_mem_of_isOpen hU σ
  refine ⟨L, C, fun v hv hp ↦ ?_⟩
  obtain ⟨Q, hQ, hQv, hIU, hfrob⟩ := hLC v hv
  have := hQ.isPrime
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  obtain ⟨τ, hτ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  have hστ := hfrob τ hτ
  have hin (Q' : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (hQ' : Q'.IsMaximal)
      (hQ'v : Q'.under (𝓞 F) = v.asIdeal) : inertiaGroup F Q' ≤ ρbar.ker :=
    have := hQ'.isPrime
    inertiaGroup_le_of_under_eq (hQv.trans hQ'v.symm) (hIU.trans hUρ)
  refine ⟨?_, hin, fun τ' hτ' ↦ ?_, Q, hQ, hQv, τ, hτ, hστ⟩
  · -- The cyclotomic character at the Frobenius lift `τ` is trivial, and it is `Nv` mod `p ^ N`.
    have hχ : localModularCyclotomicCharacter F (p ^ N) τ = 1 := by
      rw [← mul_inv_cancel_left σ τ, map_mul, hσ, one_mul]
      exact hUχ hστ
    have hpQ : ((p ^ N : ℕ) : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q := fun h ↦ hp <| by
      rw [← hQv, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hQ.isPrime.mem_of_pow_mem N (by rwa [Nat.cast_pow] at h)
    have h := localModularCyclotomicCharacter_eq_absNorm (p ^ N) hτ hpQ
    rw [hχ, Units.val_one, hQv, ← Nat.cast_one, Ideal.absNorm_eq_natCard] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h.symm
  · rw [charpoly_apply_eq_of_mem_frobeniusSet hin hτ'
      (mem_frobeniusSet.2 ⟨v, rfl, Q, hQ, hQv, hτ⟩), (ρbar.eq_iff).2 (hUρ hστ)]

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]

/-- **Frobenius places at which a class does not vanish.** Let `M` be a discrete `G_F`-module on
which the open subgroup `ker ρbar` acts trivially, and let `x ∈ H¹(G_F, M)` be detected by `σ`:
the cyclotomic character mod `p ^ N` is trivial at `σ` and `H1.evalCoinvariants σ x ≠ 0`. Then
there is a Chebotarev set each place `v ∤ p` of which has norm `≡ 1 (mod p ^ N)`, is unramified in
`ρbar`, has the characteristic polynomial of `ρbar σ` at all its Frobenius lifts, and is such that
`x` restricts to a nonzero class on every decomposition group above `v`. -/
theorem exists_frobeniusPrimeSet_forall_explicitRes1_ne_zero
    (hρ : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F)))
    (hM : ∀ g ∈ ρbar.ker, ∀ m : M, g • m = m) {x : H1 (Field.absoluteGaloisGroup F) M}
    {σ : Field.absoluteGaloisGroup F} (hσ : localModularCyclotomicCharacter F (p ^ N) σ = 1)
    (hx : H1.evalCoinvariants σ x ≠ 0) :
    ∃ (L : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (C : ConjClasses (L ≃ₐ[F] L)),
      ∀ v ∈ Chebotarev.frobeniusPrimeSet F L C, (p : 𝓞 F) ∉ v.asIdeal →
        Nat.card (𝓞 F ⧸ v.asIdeal) ≡ 1 [MOD p ^ N] ∧
        (∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
          Q.under (𝓞 F) = v.asIdeal → inertiaGroup F Q ≤ ρbar.ker) ∧
        (∀ τ ∈ frobeniusSet {v},
          (ρbar τ : Matrix n n R).charpoly = (ρbar σ : Matrix n n R).charpoly) ∧
        ∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
          Q.under (𝓞 F) = v.asIdeal →
            explicitRes1 (Field.absoluteGaloisGroup F) M (decompositionGroup F Q) x ≠ 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
  -- `z` vanishes on an open subgroup of `ker ρbar ∩ ker χ`, since `M` is discrete.
  have hz := mem_Z1_iff.1 z.property
  have hU : IsOpen ((ρbar.ker ⊓ (localModularCyclotomicCharacter F (p ^ N)).ker ⊓
      groupCohomology.zeroLocus hz.2 : Subgroup (Field.absoluteGaloisGroup F)) :
        Set (Field.absoluteGaloisGroup F)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf, groupCohomology.coe_zeroLocus]
    exact (hρ.inter (isOpen_ker_localModularCyclotomicCharacter F (p ^ N))).inter
      (hz.1.isOpen_preimage {0} (isOpen_discrete _))
  obtain ⟨L, C, h⟩ := exists_frobeniusPrimeSet_forall_of_le_ker hU
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) hσ
  refine ⟨L, C, fun v hv hp ↦ ?_⟩
  obtain ⟨hcard, hin, hchar, Q, hQ, hQv, τ, hτ, hστ⟩ := h v hv hp
  refine ⟨hcard, hin, hchar, fun Q' hQ' hQ'v h0 ↦ hx ?_⟩
  -- Otherwise `x` evaluates to zero at `τ ∈ D_Q`, hence at `σ`, since `z` vanishes at `σ⁻¹ τ`.
  have := hQ.isPrime
  have := hQ'.isPrime
  rw [explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq (hQ'v.trans hQv.symm)] at h0
  have hτ0 := (decompositionGroup F Q).evalCoinvariants_eq_zero_of_explicitRes1_eq_zero
    hτ.mem_stabilizer h0
  rw [← mul_inv_cancel_left σ τ] at hτ0
  exact (H1.evalCoinvariants_mk_mul_eq_zero_iff z σ (hM _ hστ.1.1)
    ((groupCohomology.mem_zeroLocus hz.2).1 hστ.2)).1 hτ0

end Places

section Detection

variable {F : Type*} [Field F] [NumberField F] {k : Type*} [Field k]
  {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {p N : ℕ} [NeZero p] {M : Type*}
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]

/-- **Existence of Taylor–Wiles data detecting a space of classes.** Let `ρbar` have open kernel,
`M` a discrete `G_F`-module over `k` on which `ker ρbar` acts trivially, and `V` a
finite-dimensional space of classes in `H¹(G_F, M)`. Suppose every nonzero `x ∈ V` is detected
by some `σ` with trivial cyclotomic character mod `p ^ N` and two distinct eigenvalues of `ρbar σ`
in `k`, that is `H1.evalCoinvariants σ x ≠ 0`, and some element with these two properties exists.
Then for every finite set `S` of places, every finite set `B` of places and every `q ≥ dim V`,
there is a Taylor–Wiles datum of level `N` with exactly `q` places, none in `B` and all of residue
degree one over `ℚ`, such that a class of `V` vanishing on the decomposition group at some prime
above each of its places is zero. -/
theorem TaylorWilesDatum.exists_of_evalCoinvariants_ne_zero [Module k M]
    [SMulCommClass (Field.absoluteGaloisGroup F) k M] [ContinuousConstSMul k M]
    (hρ : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F)))
    (hM : ∀ g ∈ ρbar.ker, ∀ m : M, g • m = m) (V : Submodule k (H1 (Field.absoluteGaloisGroup F) M))
    [FiniteDimensional k V]
    (hV : ∀ x ∈ V, x ≠ 0 → ∃ σ, localModularCyclotomicCharacter F (p ^ N) σ = 1 ∧
      (∃ α β : k, β ≠ α ∧ (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - C α) * (X - C β)) ∧
      H1.evalCoinvariants σ x ≠ 0)
    (hpad : ∃ σ, localModularCyclotomicCharacter F (p ^ N) σ = 1 ∧
      ∃ α β : k, β ≠ α ∧ (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - C α) * (X - C β))
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) (B : Finset (HeightOneSpectrum (𝓞 F)))
    {q : ℕ} (hq : Module.finrank k V ≤ q) :
    ∃ D : TaylorWilesDatum ρbar S p N, D.places.card = q ∧ Disjoint D.places B ∧
      (∀ v ∈ D.places, v.asIdeal.inertiaDeg ℤ = 1) ∧
      ∀ x ∈ V, (∀ v ∈ D.places, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)),
        Q.IsMaximal ∧ Q.under (𝓞 F) = v.asIdeal ∧
          explicitRes1 (Field.absoluteGaloisGroup F) M (decompositionGroup F Q) x = 0) → x = 0 := by
  classical
  -- Exclude the places in `S` and those above `p`.
  have hP : {v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}.Finite :=
    finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 (NeZero.ne p))
  have hE {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ hS.toFinset ∪ hP.toFinset) :
      v ∉ S ∧ (p : 𝓞 F) ∉ v.asIdeal := by
    simpa [not_or] using hv
  -- Localize at a chosen maximal ideal above each place.
  have hex (v : HeightOneSpectrum (𝓞 F)) : ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)),
      Q.IsMaximal ∧ Q.under (𝓞 F) = v.asIdeal :=
    let ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := integralClosure (𝓞 F) (AlgebraicClosure F)) v.asIdeal
    ⟨Q, hQ, ((Ideal.liesOver_iff _ _).1 hQv).symm⟩
  choose Qv hQv hQvv using hex
  let loc (v : HeightOneSpectrum (𝓞 F)) :=
    ((decompositionGroup F (Qv v)).explicitRes1Linear (k := k) (M := M)).comp V.subtype
  obtain ⟨T, hT, hTB, hTadm, hinj⟩ := Chebotarev.exists_primes_jointly_injective loc
    {v | v ∉ S ∧ Nat.card (𝓞 F ⧸ v.asIdeal) ≡ 1 [MOD p ^ N] ∧
      (∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
        Q.under (𝓞 F) = v.asIdeal → inertiaGroup F Q ≤ ρbar.ker) ∧
      ∃ α β : k, β ≠ α ∧ ∀ τ ∈ frobeniusSet {v},
        (ρbar τ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - C α) * (X - C β)}
    (fun c hc ↦ by
      obtain ⟨σ, hσ, ⟨α, β, hαβ, hσc⟩, hx⟩ := hV c c.property fun h ↦ hc (Subtype.ext h)
      obtain ⟨L, C, h⟩ := exists_frobeniusPrimeSet_forall_explicitRes1_ne_zero hρ hM hσ hx
      refine ⟨L, C, hS.toFinset ∪ hP.toFinset, fun v hv hvE ↦ ?_⟩
      obtain ⟨hcard, hin, hchar, hres⟩ := h v hv (hE hvE).2
      exact ⟨⟨(hE hvE).1, hcard, hin, α, β, hαβ, fun τ hτ ↦ (hchar τ hτ).trans hσc⟩,
        by simpa [loc] using hres (Qv v) (hQv v) (hQvv v)⟩)
    (by
      obtain ⟨σ, hσ, α, β, hαβ, hσc⟩ := hpad
      obtain ⟨L, C, h⟩ := exists_frobeniusPrimeSet_forall_of_le_ker
        (by simpa using hρ.inter (isOpen_ker_localModularCyclotomicCharacter F (p ^ N)))
        inf_le_left inf_le_right hσ
      refine ⟨L, C, hS.toFinset ∪ hP.toFinset, fun v hv hvE ↦ ?_⟩
      obtain ⟨hcard, hin, hchar, -⟩ := h v hv (hE hvE).2
      exact ⟨(hE hvE).1, hcard, hin, α, β, hαβ, fun τ hτ ↦ (hchar τ hτ).trans hσc⟩)
    B q hq
  obtain ⟨D, rfl⟩ := TaylorWilesDatum.exists_places_eq (S := S) (p := p) (N := N) T
    (fun v hv ↦ (hTadm v hv).1.1) (fun v hv ↦ (hTadm v hv).1.2.1) (fun v hv ↦ (hTadm v hv).1.2.2.1)
    (fun v hv ↦ (hTadm v hv).1.2.2.2)
  refine ⟨D, hT, hTB, fun v hv ↦ (hTadm v hv).2, fun x hx hloc ↦ ?_⟩
  -- The class vanishes at every place of the datum, so it is zero by joint injectivity.
  refine congrArg Subtype.val (@hinj ⟨x, hx⟩ 0 (funext fun v ↦ ?_))
  obtain ⟨Q, hQ, hQv', h0⟩ := hloc v v.property
  have := hQ.isPrime
  have := (hQv v).isPrime
  rw [← explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq ((hQvv v).trans hQv'.symm)] at h0
  simpa [loc] using h0

end Detection

section SpecialLinear

universe u v

variable {F : Type u} [Field F] [NumberField F] {k : Type u} [Field k]
  {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type v} [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M] [SMulCommClass (Field.absoluteGaloisGroup F) k M]
  [ContinuousConstSMul k M]

/-- **Taylor–Wiles data for an image conjugate to `SL(2, 𝔽_p)`.** Let `p ≥ 5` and let `ρbar` have
open kernel and image conjugate to `SL(2, 𝔽_p)` after a change of coefficients `f : k →+* K` to a
field `K` of characteristic `p`. Let `M` be a discrete `G_F`-module identified with `ad⁰ ρbar` by
an equivariant `k`-linear isomorphism `ψ`, and `I` a subgroup on which `ρbar` is nontrivial and
unipotent, such as an inertia group at a place where `ρbar` has unipotent ramification. Let `V` be
a finite-dimensional space of classes in `H¹(G_F, M)` vanishing on `I`. Then for every level `N`,
every finite set `S` of places, every finite set `B` of places and every `q ≥ dim V`, there is a
Taylor–Wiles datum of level `N` with exactly `q` places, none in `B` and all of residue degree one
over `ℚ`, such that a class of `V` vanishing on the decomposition group at some prime above each
of its places is zero. -/
theorem TaylorWilesDatum.exists_of_range_eq_range_mapGL {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {K : Type*} [Field K] [Algebra (ZMod p) K] (f : k →+* K) (P : GL (Fin 2) K)
    (hρ : ((MulAut.conj P).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρbar)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    (hρo : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F)))
    (ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M),
      ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
    {I : Subgroup (Field.absoluteGaloisGroup F)} (hI : I.map ρbar ≠ ⊥)
    (hIu : ∀ g ∈ I, IsNilpotent ((ρbar g : Matrix (Fin 2) (Fin 2) k) - 1))
    (V : Submodule k (H1 (Field.absoluteGaloisGroup F) M)) [FiniteDimensional k V]
    (hV : ∀ x ∈ V, explicitRes1 (Field.absoluteGaloisGroup F) M I x = 0)
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) (N : ℕ)
    (B : Finset (HeightOneSpectrum (𝓞 F))) {q : ℕ} (hq : Module.finrank k V ≤ q) :
    ∃ D : TaylorWilesDatum ρbar S p N, D.places.card = q ∧ Disjoint D.places B ∧
      (∀ v ∈ D.places, v.asIdeal.inertiaDeg ℤ = 1) ∧
      ∀ x ∈ V, (∀ v ∈ D.places, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)),
        Q.IsMaximal ∧ Q.under (𝓞 F) = v.asIdeal ∧
          explicitRes1 (Field.absoluteGaloisGroup F) M (decompositionGroup F Q) x = 0) → x = 0 := by
  -- Detect over the fibre of an element `g` with eigenvalues `2` and `1 / 2`.
  obtain ⟨h2, g, hg⟩ := exists_charpoly_apply_eq_of_range_mapGL_le hp f P hρ.ge
  refine TaylorWilesDatum.exists_of_evalCoinvariants_ne_zero hρo
    (fun _ hg ↦ smul_eq_self_of_mem_ker_of_adZeroRepresentation ψ.injective hψ hg) V
    (fun x hx hx0 ↦ ?_) ?_ hS B hq
  · obtain ⟨σ, hσ, hσg, hne⟩ := H1.exists_evalCoinvariants_ne_zero_of_range_eq_range_mapGL hp ρbar
      f P hρ ψ hψ (localModularCyclotomicCharacter F (p ^ N)) hI hIu hx0 (hV x hx) g
    exact ⟨σ, hσ, ⟨2, 2⁻¹, h2, by rw [hσg, hg]⟩, hne⟩
  · have : Group.IsPerfect SL(2, ZMod p) :=
      ⟨SpecialLinearGroup.commutator_eq_top_of_four_le_natCard (by rw [Nat.card_zmod]; omega)⟩
    obtain ⟨σ, hσ, hσg⟩ := exists_mem_ker_apply_eq_of_range_eq_range_mapGL f.injective hρ
      (localModularCyclotomicCharacter F (p ^ N)) g
    exact ⟨σ, hσ, 2, 2⁻¹, h2, by rw [hσg, hg]⟩

end SpecialLinear

end TauCeti.GaloisRep
