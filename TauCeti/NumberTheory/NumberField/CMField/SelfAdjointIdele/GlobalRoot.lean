/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.MatchingPair
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.AdjoinRoot
public import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointIdele.Hasse
public import TauCeti.NumberTheory.NumberField.CMField.Step
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Factors

import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Star.RootQuotient.Gluing
import TauCeti.Algebra.Star.SelfAdjoint.OrbitTransport
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Eigenvalue
import TauCeti.RingTheory.AdjoinRoot.Automorphism

/-!
# Global norm roots over a step

Let `E'/E` be a step of CM fields with character `μ` (`TauCeti.NumberField.IsCMField.IsStep`),
`σ ≠ 1` in `Gal(E'/E)`, `P` the characteristic polynomial of a unitary matrix over `E'` with
`σ(P) = P`, and `z` a norm root for `P` over the finite adeles of `E'`. This file shows that `z`
can be made rational up to a coboundary: there are `w ∈ E'[X]` and an adelic polynomial `c` such
that, with `x = w · z · σ(c)`, at every adelic unitary `γ` killed by the radical of `P`, `x(γ)` is
a unit and every root quotient of `x` at `γ` is a root quotient of `c` at `γ`
(`TauCeti.NumberField.IsCMField.IsStep.exists_isUnit_aeval_and_isRootQuotient_of_isNormRoot`).

The proof works in the CM fields `E'[X]/(q)` for the prime factors `q` of `P`, which `σ` permutes
with period `1` or the prime degree of the step. At a factor fixed by `σ`, `σ` extends to an
automorphism of `E'[X]/(q)` of the same order fixing the root, and the Hasse principle for
self-adjoint ideles
(`TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq`) applies;
on an orbit of length the degree, the twisted norm is already of the form `x · star N`
at the root. The solutions are transported along the orbits
(`TauCeti.exists_isSelfAdjoint_along_periodicOrbits`) and glued by the Chinese remainder theorem
(`TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint_comp`).

## Main results

* `TauCeti.NumberField.IsCMField.IsStep.exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq`:
  the Hasse principle for self-adjoint ideles over a step.
* `TauCeti.NumberField.IsCMField.IsStep.exists_isUnit_aeval_and_isRootQuotient_of_isNormRoot`:
  global norm roots.

## References

Adapted from `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm`,
`New.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow`,
`New.exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod`,
`New.exists_isUnit_aeval_and_isRootQuotient_of_isSelfAdjoint` and `New.exists_global_root` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Polynomial IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing FiniteAdeleExtension

namespace TauCeti.NumberField.IsCMField

section Step

variable {E E' : Type} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {M : Type*} [CommGroup M] {μ : (𝔸ᶠ[E])ˣ →* M}

local notation "ρ" σ => (finiteAdeleEquiv E' E' (AlgEquiv.toRingEquiv σ) : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E'])

local notation "θ" q =>
  aeval (R := 𝔸ᶠ[E']) (algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] (AdjoinRoot.root q))

omit [IsCMField E'] in
/-- **The Hasse principle for self-adjoint ideles over a step.** Let `L = E'(x)` be a CM field,
`g ∈ Gal(L/E)` fixing `x`, and `u` a finite idele of `L` with `μ (N_{L/E} u) = 1` whose twisted
norm `N = ∏_{i < n} g ^ i u`, `n` the order of `g`, satisfies `N = x · star N`. Then
`star c · (z · u) · g c` is self-adjoint for some `z ∈ Lˣ` and some finite idele `c`. -/
theorem IsStep.exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq [IsStep E E' μ] {L : Type}
    [Field L]
    [NumberField L] [IsCMField L] [Algebra E L] [Algebra E' L] [IsScalarTower E E' L]
    {g : L ≃ₐ[E] L} {x : L} (hgx : g x = x) (hx : IntermediateField.adjoin E' {x} = ⊤)
    {u : (𝔸ᶠ[L])ˣ} (hu : μ (Units.map (finiteAdeleNorm E L) u) = 1)
    (hN : ∏ i ∈ Finset.range (orderOf g), finiteAdeleEquiv L L (g.toRingEquiv ^ i) u =
      algebraMap L 𝔸ᶠ[L] x *
        star (∏ i ∈ Finset.range (orderOf g), finiteAdeleEquiv L L (g.toRingEquiv ^ i) u)) :
    ∃ (z : Lˣ) (c : (𝔸ᶠ[L])ˣ), IsSelfAdjoint (star (c : 𝔸ᶠ[L]) *
      (algebraMap L 𝔸ᶠ[L] z * u) * finiteAdeleEquiv L L g.toRingEquiv c) :=
  have : IsCyclic Gal(E'/E) := isCyclic_of_prime_card (p := Module.finrank E E')
    (hp := ⟨IsStep.prime_finrank E' μ⟩) (IsGalois.card_aut_eq_finrank E E')
  have : IsAbelianGalois E E' := .of_isCyclic E E'
  TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq (E' := E')
    (fun a ↦ IsStep.apply_unitEmbedding_eq_one (E' := E') a)
    (fun t ht ↦ (IsStep.apply_mul_star_eq_one_iff t).mp ht) hgx hx hu hN

/-- **The step lemma at a factor fixed by `σ`.** Let `σ ≠ 1` fix the irreducible `q`, let `v`
represent the conjugate of the root of `q`, let `z` be a unit at the adelic root of `q` whose norm
to `E` is killed by `μ`, and let `q` divide a power of `X · N'(v) - N`, with `N` the twisted norm of
`z` along `σ` and `N'` its coefficient conjugate. Then `star c · y · z · σ(c)` is self-adjoint at
the adelic root of `q` for some `y ∈ (E'[X]/(q))ˣ` and some adelic polynomial `c` that is a unit
there. -/
private theorem IsStep.exists_isSelfAdjoint_of_map_eq [IsStep E E' μ] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
    {q v : E'[X]} [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)]
    (hq : q.map (σ : E' →+* E') = q) (hv : AdjoinRoot.mk q v = star (AdjoinRoot.root q))
    {z : 𝔸ᶠ[E'][X]} (hz : IsUnit ((θ q) z))
    (hzμ : μ (Units.map (finiteAdeleNorm E (AdjoinRoot q)) hz.unit) = 1) {m : ℕ}
    (h : q.map (algebraMap E' 𝔸ᶠ[E']) ∣
      (X * ((MonoidHom.twistedNorm (mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X])
        (Module.finrank E E') z).map (starRingEnd 𝔸ᶠ[E'])).comp (v.map (algebraMap E' 𝔸ᶠ[E'])) -
        MonoidHom.twistedNorm (mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X])
          (Module.finrank E E') z) ^ m) :
    ∃ (y : (AdjoinRoot q)ˣ) (c : 𝔸ᶠ[E'][X]), IsUnit ((θ q) c) ∧
      IsSelfAdjoint (star ((θ q) c) * (algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] y *
        (θ q) (z * c.map (ρ σ)))) := by
  have hσp : orderOf σ = Module.finrank E E' := by
    refine orderOf_eq_prime ?_ hσ
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hassoc : Associated (q.map (σ : E' →+* E')) q := .of_eq hq
  let g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q := AdjoinRoot.mapAlgEquiv σ q q hassoc
  have hg_root : g (AdjoinRoot.root q) = AdjoinRoot.root q := by
    rw [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  have hgo : orderOf g = Module.finrank E E' :=
    (AdjoinRoot.orderOf_mapAlgEquiv (AdjoinRoot.of q).injective σ hassoc).trans hσp
  have hT (f : 𝔸ᶠ[E'][X]) : (θ q) (f.map (ρ σ)) =
      finiteAdeleEquiv _ _ g.toRingEquiv ((θ q) f) :=
    AdjoinRoot.aeval_finiteAdele_map_finiteAdeleEquiv hassoc f
  have hN : (θ q) (MonoidHom.twistedNorm (mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X])
      (Module.finrank E E') z) = ∏ i ∈ Finset.range (orderOf g),
        finiteAdeleEquiv _ _ (g.toRingEquiv ^ i) ((θ q) z) := by
    have hT' (f : 𝔸ᶠ[E'][X]) : ((θ q) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[AdjoinRoot q])
        ((mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X]) f) =
          ((finiteAdeleEquiv _ _ g.toRingEquiv : 𝔸ᶠ[AdjoinRoot q] →+* 𝔸ᶠ[AdjoinRoot q]) :
            𝔸ᶠ[AdjoinRoot q] →* 𝔸ᶠ[AdjoinRoot q]) (((θ q) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[AdjoinRoot q]) f) := by
      simp only [MonoidHom.coe_ofClass, coe_mapRingHom]
      exact hT f
    refine (MonoidHom.map_twistedNorm _ hT' _ z).trans ?_
    rw [MonoidHom.twistedNorm_ringHom_eq_prod_pow, hgo]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← finiteAdeleEquiv_pow, RingHom.coe_pow, RingAut.coe_pow]
    -- The two sides differ only in coercions to monoid and ring homomorphisms.
    simp only [MonoidHom.coe_ofClass, RingHom.coe_coe]
  have hroot := root_mul_star_aeval_eq_of_dvd_pow hv h
  rw [hN] at hroot
  obtain ⟨y, c, hc⟩ := IsStep.exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq hg_root
    (IntermediateField.adjoin_root_eq_top q) hzμ (by rw [IsUnit.unit_spec]; exact hroot.symm)
  obtain ⟨c', hc'⟩ := AdjoinRoot.aeval_finiteAdele_surjective (c : 𝔸ᶠ[AdjoinRoot q])
  refine ⟨y, c', hc' ▸ c.isUnit, ?_⟩
  rw [map_mul, hT, hc', ← mul_assoc]
  simpa only [IsUnit.unit_spec, mul_assoc] using hc

omit [IsCMField E] in
/-- Let `P` over `E'` be the characteristic polynomial of some unitary matrix over the finite
adeles of `E'`, and `z` a norm root for `P`. At the adelic root of a monic irreducible factor `q`
of `P`, the value of `z` is a unit, and `μ` kills the norm of that value to `E`. -/
theorem exists_isUnit_aeval_finiteAdele {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Gal(E'/E)} {P : E'[X]} {z : 𝔸ᶠ[E'][X]}
    (hz : Matrix.IsNormRoot n (ρ σ) (Module.finrank E E') 1 (kerCompNorm E E' μ)
      (P.map (algebraMap E' 𝔸ᶠ[E'])) z)
    {γ : unitary (Matrix n n 𝔸ᶠ[E'])}
    (hγ : (γ : Matrix n n 𝔸ᶠ[E']).charpoly = P.map (algebraMap E' 𝔸ᶠ[E']))
    {q : E'[X]} [Fact (Irreducible q)] (hqm : q.Monic) (hqP : q ∣ P) :
    ∃ hu : IsUnit ((θ q) z), μ (Units.map (finiteAdeleNorm E (AdjoinRoot q)) hu.unit) = 1 := by
  have hmon : (q.map (algebraMap E' 𝔸ᶠ[E'])).Monic := hqm.map _
  have := hmon.free_adjoinRoot
  have := hmon.finite_adjoinRoot
  have ha : aeval (AdjoinRoot.root (q.map (algebraMap E' 𝔸ᶠ[E'])))
      (P.map (algebraMap E' 𝔸ᶠ[E'])) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact Polynomial.map_dvd _ hqP
  obtain ⟨d, hd, hdn⟩ := hz.exists_mem_eq_norm_aeval hγ ha
  have hu : IsUnit ((θ q) z) := hz.isUnit_aeval hγ
    ((AdjoinRoot.aeval_finiteAdele_eq_zero_iff _).2 (Polynomial.map_dvd _ hqP))
  refine ⟨hu, ?_⟩
  have hN : Units.map (finiteAdeleNorm E (AdjoinRoot q)) hu.unit =
      Units.map (finiteAdeleNorm E E') d := by
    ext
    rw [Units.coe_map, Units.coe_map, IsUnit.unit_spec, ← finiteAdeleNorm_comp E E' (AdjoinRoot q),
      MonoidHom.comp_apply, hdn, AdjoinRoot.aeval_eq, AdjoinRoot.finiteAdeleNorm_aeval_finiteAdele]
  rw [hN]
  exact mem_kerCompNorm.mp hd

/-- **The step lemma at one prime factor.** Let `v` represent the conjugate of the root of the
irreducible `q`, let `z` be a unit at the adelic root of `q` whose norm to `E` is killed by `μ`,
and let `q` divide a power of `X · N'(v) - N`, with `N` the twisted norm of `z` along `σ` and `N'`
its coefficient conjugate. Let `l` be the degree of the step, or `1` if `σ` fixes `q`. Then
`star b · y · T^l b` is self-adjoint at the adelic root of `q` for some principal idele `y` and
some `b` that is a unit there, where `T c = z · σ(c)`. -/
private theorem IsStep.exists_isSelfAdjoint_iterate [IsStep E E' μ] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
    {q v : E'[X]} [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)]
    (hv : AdjoinRoot.mk q v = star (AdjoinRoot.root q))
    {z : 𝔸ᶠ[E'][X]} (hz : IsUnit ((θ q) z))
    (hzμ : μ (Units.map (finiteAdeleNorm E (AdjoinRoot q)) hz.unit) = 1) {m : ℕ}
    (h : q.map (algebraMap E' 𝔸ᶠ[E']) ∣
      (X * ((MonoidHom.twistedNorm (mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X])
        (Module.finrank E E') z).map (starRingEnd 𝔸ᶠ[E'])).comp (v.map (algebraMap E' 𝔸ᶠ[E'])) -
        MonoidHom.twistedNorm (mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X])
          (Module.finrank E E') z) ^ m)
    {l : ℕ} (hl : q.map (σ : E' →+* E') = q ∧ l = 1 ∨ l = Module.finrank E E') :
    ∃ (y : (AdjoinRoot q)ˣ) (b : 𝔸ᶠ[E'][X]), IsUnit ((θ q) b) ∧
      IsSelfAdjoint (star ((θ q) b) *
        (((FiniteAdeleRing.unitEmbedding (𝓞 (AdjoinRoot q)) (AdjoinRoot q) y :
          (𝔸ᶠ[AdjoinRoot q])ˣ) : 𝔸ᶠ[AdjoinRoot q]) *
        (θ q) ((fun c : 𝔸ᶠ[E'][X] ↦ z * c.map (ρ σ))^[l] b))) := by
  rcases hl with ⟨hq, rfl⟩ | rfl
  · obtain ⟨y, c, hc, hadj⟩ := IsStep.exists_isSelfAdjoint_of_map_eq hσ hq hv hz hzμ h
    exact ⟨y, c, hc, by simpa using hadj⟩
  · have hroot := root_mul_star_aeval_eq_of_dvd_pow hv h
    obtain ⟨y, hy⟩ := exists_isSelfAdjoint_unitEmbedding_mul hroot.symm
    refine ⟨y, 1, by simp, ?_⟩
    have hit : (fun c : 𝔸ᶠ[E'][X] ↦ z * c.map (ρ σ))^[Module.finrank E E'] 1 =
        MonoidHom.twistedNorm (mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X])
          (Module.finrank E E') z := by
      refine (MonoidHom.iterate_mul_map_eq_twistedNorm_mul
        (mapRingHom (ρ σ) : 𝔸ᶠ[E'][X] →* 𝔸ᶠ[E'][X]) z _ 1).trans ?_
      rw [Function.iterate_fixed (map_one _), mul_one]
    rw [hit, map_one, star_one, one_mul]
    exact hy

omit [IsCMField E] in
/-- `X` is invertible modulo the characteristic polynomial `P` of a unitary matrix `γ'` over `E'`:
some `v ∈ E'[X]` represents the conjugate of the root at every irreducible factor of `P`, and
`v(M) · M = 1` for every matrix `M` over the finite adeles of `E'` with `P(M) = 0`. -/
private theorem exists_mk_eq_star_root_and_aeval_mul_eq_one {n : Type*} [Fintype n]
    [DecidableEq n] (γ' : unitary (Matrix n n E')) :
    ∃ v : E'[X], (∀ (q : E'[X]) [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)],
        q ∣ (γ' : Matrix n n E').charpoly → AdjoinRoot.mk q v = star (AdjoinRoot.root q)) ∧
      ∀ M : Matrix n n 𝔸ᶠ[E'],
        aeval M ((γ' : Matrix n n E').charpoly.map (algebraMap E' 𝔸ᶠ[E'])) = 0 →
        aeval M (v.map (algebraMap E' 𝔸ᶠ[E'])) * M = 1 := by
  have hγ' : (γ' : Matrix n n E').conjTranspose * γ' = 1 := Unitary.star_mul_self_of_mem γ'.prop
  obtain ⟨v', v, hv⟩ : IsCoprime (γ' : Matrix n n E').charpoly X := by
    rw [← Matrix.isUnit_aeval_iff_isCoprime_charpoly, aeval_X]
    exact Unitary.isUnit_coe
  refine ⟨v, fun q _ _ hq ↦ adjoinRoot_mk_eq_star_root_of_dvd_charpoly hγ' hq
    (hq.trans (Dvd.intro (-v') (by linear_combination -hv))), fun M hM ↦ ?_⟩
  have := congrArg (fun f ↦ aeval M (f.map (algebraMap E' 𝔸ᶠ[E']))) hv
  simpa [Polynomial.map_add, Polynomial.map_mul, hM] using this

omit [NumberField E'] [IsCMField E'] in
/-- **The Chinese remainder theorem over `E'`.** Values in the fields `E'[X]/(q)` at the prime
factors `q` of `P` are the residues of one polynomial over `E'`. -/
private theorem exists_forall_mk_eq [DecidableEq E'] {P : E'[X]}
    (y : ∀ q : UniqueFactorizationMonoid.primeFactors P, AdjoinRoot q.val) :
    ∃ w : E'[X], ∀ q : UniqueFactorizationMonoid.primeFactors P, AdjoinRoot.mk q.val w = y q := by
  choose w₀ hw₀ using fun q : UniqueFactorizationMonoid.primeFactors P ↦
    AdjoinRoot.mk_surjective (g := q.val) (y q)
  obtain ⟨w, hw⟩ := exists_forall_map_dvd_sub_primeFactors (RingHom.id E') P w₀
  refine ⟨w, fun q ↦ ?_⟩
  rw [← hw₀, AdjoinRoot.mk_eq_mk]
  simpa only [Polynomial.map_id] using hw q

open UniqueFactorizationMonoid in
/-- **Global norm roots.** Let `E'/E` be a step with character `μ`, `σ ≠ 1` in its Galois group,
`P` the characteristic polynomial of a unitary matrix over `E'` with `σ(P) = P`, and `z` a norm
root for `P`. Then there are `w ∈ E'[X]` and `c` over the finite adeles of `E'` such that, with
`x = w · z · σ(c)`, at every adelic unitary `γ` killed by the radical of `P`, `x(γ)` is a unit and
every root quotient of `x` at `γ` is a root quotient of `c` at `γ`. -/
theorem IsStep.exists_isUnit_aeval_and_isRootQuotient_of_isNormRoot [IsStep E E' μ]
    [DecidableEq E'] {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) (γ' : unitary (Matrix n n E'))
    (hP : (γ' : Matrix n n E').charpoly.map (σ : E' →+* E') = (γ' : Matrix n n E').charpoly)
    {z : 𝔸ᶠ[E'][X]}
    (hz : Matrix.IsNormRoot n (ρ σ) (Module.finrank E E') 1 (kerCompNorm E E' μ)
      ((γ' : Matrix n n E').charpoly.map (algebraMap E' 𝔸ᶠ[E'])) z) :
    ∃ (w : E'[X]) (c : 𝔸ᶠ[E'][X]), ∀ γ : unitary (Matrix n n 𝔸ᶠ[E']),
      aeval (γ : Matrix n n 𝔸ᶠ[E'])
          ((radical (γ' : Matrix n n E').charpoly).map (algebraMap E' 𝔸ᶠ[E'])) = 0 →
      IsUnit (aeval (γ : Matrix n n 𝔸ᶠ[E'])
          (w.map (algebraMap E' 𝔸ᶠ[E']) * (z * c.map (ρ σ)))) ∧
        ∀ a, IsRootQuotient (w.map (algebraMap E' 𝔸ᶠ[E']) * (z * c.map (ρ σ)))
          (γ : Matrix n n 𝔸ᶠ[E']) a → IsRootQuotient c (γ : Matrix n n 𝔸ᶠ[E']) a := by
  set P := (γ' : Matrix n n E').charpoly
  set k := algebraMap E' 𝔸ᶠ[E']
  set T : 𝔸ᶠ[E'][X] → 𝔸ᶠ[E'][X] := fun c ↦ z * c.map (ρ σ) with hT
  have hγ' : (γ' : Matrix n n E').conjTranspose * γ' = 1 := Unitary.star_mul_self_of_mem γ'.prop
  have P_ne : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have fac (q : primeFactors P) : Irreducible q.val ∧ q.val.Monic ∧ q.val ∣ P :=
    (Polynomial.mem_normalizedFactors_iff P_ne).mp (mem_primeFactors.mp q.property)
  have irr (q : primeFactors P) : Fact (Irreducible q.val) := ⟨(fac q).1⟩
  have cm (q : primeFactors P) : IsCMField (AdjoinRoot q.val) :=
    isCMField_adjoinRoot_of_dvd_charpoly hγ' (fac q).2.2
  -- `X` is invertible modulo `P`, with inverse `v` representing the conjugate roots
  obtain ⟨v, hv_star, hinv⟩ := exists_mk_eq_star_root_and_aeval_mul_eq_one γ'
  have hv_q (q : primeFactors P) : AdjoinRoot.mk q.val v = star (AdjoinRoot.root q.val) :=
    hv_star q.val (fac q).2.2
  -- the image `γ₀` of `γ'` in the finite adeles
  have hkstar (x : E') : k (star x) = star (k x) := algebraMap_star_comm x
  let γ₀ := Matrix.unitaryMap k hkstar γ'
  have hγ₀ : (γ₀ : Matrix n n 𝔸ᶠ[E']).charpoly = P.map k := by
    rw [Matrix.coe_unitaryMap, Matrix.charpoly_map]
  have hv₀ := hinv γ₀ (by rw [← hγ₀, Matrix.aeval_self_charpoly])
  have hdvd (q : primeFactors P) := (Polynomial.map_dvd k (fac q).2.2).trans
    (hz.dvd_sub_pow hγ₀ hv₀)
  -- `σ` permutes the prime factors of `P`, with period `1` or the prime degree
  have hP' : P.map (σ.toRingEquiv : E' →+* E') = P := by
    rw [AlgEquiv.toRingEquiv_toRingHom]
    exact hP
  let τ := primeFactorsPermOfMapEq σ.toRingEquiv hP'
  have hσp : σ.toRingEquiv ^ Module.finrank E E' = 1 := by
    rw [← AlgEquiv.toRingEquiv_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one',
      AlgEquiv.toRingEquiv_one, RingAut.one_eq_refl]
  have hl (q : primeFactors P) : q.val.map (σ : E' →+* E') = q.val ∧
      Function.minimalPeriod τ q = 1 ∨ Function.minimalPeriod τ q = Module.finrank E E' := by
    have h := minimalPeriod_primeFactorsPermOfMapEq_eq_one_or_eq (IsStep.prime_finrank E' μ) hσp
      hP' q
    rw [AlgEquiv.toRingEquiv_toRingHom] at h
    exact h
  -- `σ` carries `E'[X]/(q)` to `E'[X]/(τ q)`, and `T` to a twisted multiplication by `z`
  have hassoc (q : primeFactors P) : Associated (q.val.map (σ : E' →+* E')) (τ q).val := by
    refine .of_eq ?_
    rw [← AlgEquiv.toRingEquiv_toRingHom]
    exact (coe_primeFactorsPermOfMapEq _ hP' q).symm
  let g (q : primeFactors P) : AdjoinRoot q.val ≃+* AdjoinRoot (τ q).val :=
    (AdjoinRoot.mapAlgEquiv σ q.val (τ q).val (hassoc q)).toRingEquiv
  have hθT (q : primeFactors P) (b : 𝔸ᶠ[E'][X]) : (θ (τ q).val) (T b) =
      (θ (τ q).val) z * finiteAdeleEquiv _ _ (g q) ((θ q.val) b) := by
    rw [hT, map_mul, AdjoinRoot.aeval_finiteAdele_map_finiteAdeleEquiv (hassoc q)]
  -- the step lemma at each prime factor
  have h_period (q : primeFactors P) : ∃ (y : (AdjoinRoot q.val)ˣ) (b : 𝔸ᶠ[E'][X]),
      IsUnit ((θ q.val) b) ∧ IsSelfAdjoint (star ((θ q.val) b) *
        (((FiniteAdeleRing.unitEmbedding (𝓞 (AdjoinRoot q.val)) (AdjoinRoot q.val)).toOneHom y :
          (𝔸ᶠ[AdjoinRoot q.val])ˣ) * (θ q.val) (T^[Function.minimalPeriod τ q] b))) := by
    obtain ⟨hu, hμu⟩ := exists_isUnit_aeval_finiteAdele hz hγ₀ (fac q).2.1 (fac q).2.2
    obtain ⟨y, b, hb, hadj⟩ :=
      IsStep.exists_isSelfAdjoint_iterate hσ (hv_q q) hu hμu (hdvd q) (hl q)
    refine ⟨y, b, hb, ?_⟩
    rw [MonoidHom.toOneHom_coe]
    exact hadj
  -- transport the solutions along the orbits of `τ`, starting from one `c₀ q` per factor
  obtain ⟨y, c₀, hyc⟩ := TauCeti.exists_isSelfAdjoint_along_periodicOrbits
    (fun q ↦ (τ.injective.mem_periodicPts q)) (fun q ↦ ⇑(θ q.val))
    (fun q ↦ (FiniteAdeleRing.unitEmbedding (𝓞 (AdjoinRoot q.val)) (AdjoinRoot q.val)).toOneHom)
    (fun q x ↦ (θ (τ q).val) z * finiteAdeleEquiv _ _ (g q) x)
    (fun q {x} hx ↦ (exists_isUnit_aeval_finiteAdele hz hγ₀ (fac (τ q)).2.1
      (fac (τ q)).2.2).1.mul (hx.map _)) hθT h_period
  -- glue the values `c₀ q` at the adelic roots into one adelic polynomial `c`, and the principal
  -- ideles `y q` into one polynomial `w` over `E'`
  obtain ⟨c, hc⟩ := AdjoinRoot.exists_forall_aeval_finiteAdele_eq fun q ↦ (θ q.val) (c₀ q)
  obtain ⟨w, hw_eq⟩ := exists_forall_mk_eq fun q ↦ (y q : AdjoinRoot q.val)
  refine ⟨w, c, fun γ hγ ↦ ?_⟩
  -- at each adelic root, `x = w · T c` is `y q · T c`, which is a unit with self-adjoint twist
  set x : 𝔸ᶠ[E'][X] := w.map k * T c with hx
  have hθx (q : primeFactors P) : (θ q.val) x =
      (((FiniteAdeleRing.unitEmbedding (𝓞 (AdjoinRoot q.val)) (AdjoinRoot q.val)).toOneHom (y q) :
        (𝔸ᶠ[AdjoinRoot q.val])ˣ) : 𝔸ᶠ[AdjoinRoot q.val]) * (θ q.val) (T c) := by
    rw [hx, map_mul, AdjoinRoot.aeval_finiteAdele_map, hw_eq, MonoidHom.toOneHom_coe,
      FiniteAdeleRing.unitEmbedding_apply]
  have hloc (q : primeFactors P) := hyc c hc q
  -- an adelic polynomial `x'` inverting `x` at every adelic root
  obtain ⟨x', hx'⟩ := AdjoinRoot.exists_forall_aeval_finiteAdele_eq fun q ↦
    ((hθx q ▸ (hloc q).1).unit⁻¹ : (𝔸ᶠ[AdjoinRoot q.val])ˣ)
  have hPγ : aeval (γ : Matrix n n 𝔸ᶠ[E']) (P.map k) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.map_dvd k (radical_dvd_self (a := P))) hγ
  -- pass from the adelic roots to `γ` by the Chinese remainder theorem
  refine TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint_comp
    (Unitary.mul_star_self_of_mem γ.prop) (hinv _ hPγ) (fun q : primeFactors P ↦ θ q.val)
    (fun h ↦ aeval_eq_of_forall_map_dvd_sub_primeFactors k hγ fun q hq ↦
      have := irr ⟨q, hq⟩; AdjoinRoot.aeval_finiteAdele_eq_iff.mp (h ⟨q, hq⟩))
    (fun q ↦ AdjoinRoot.aeval_finiteAdele_map_star_comp (hv_q q) x)
    (fun q ↦ AdjoinRoot.aeval_finiteAdele_map_star_comp (hv_q q) c) (x' := x') (fun q ↦ ?_)
    (fun q ↦ by rw [hθx]; exact (hloc q).2)
  rw [hx' q]
  exact IsUnit.mul_val_inv _

end Step

end TauCeti.NumberField.IsCMField
