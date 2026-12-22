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
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Eigenvalue
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.BaseChange
import TauCeti.RingTheory.AdjoinRoot.Automorphism

/-!
# Global norm roots over a step

Let `E'/E` be a step of CM fields with character `μ` (`TauCeti.NumberField.IsCMField.IsStep`),
`σ ≠ 1` in `Gal(E'/E)`, `P` the characteristic polynomial of a unitary matrix over `E'` with
`σ(P) = P`, and `z` a norm root for `P` over the finite adeles of `E'`. This file shows that `z`
can be made rational up to a coboundary: there are `w ∈ E'[X]` and an adelic polynomial `c` such
that, with `x = w · z · σ(c)`, at every adelic unitary `γ` killed by the radical of `P`, `x(γ)` is
a unit and every root quotient of `x` at `γ` is a root quotient of `c` at `γ`
(`TauCeti.NumberField.IsCMField.IsStep.exists_global_root`).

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

* `TauCeti.NumberField.IsCMField.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm`: the Hasse
  principle for self-adjoint ideles over a step.
* `TauCeti.NumberField.IsCMField.IsStep.exists_isSelfAdjoint_iterate`: the step lemma at one prime
  factor.
* `TauCeti.NumberField.IsCMField.IsStep.exists_global_root`: global norm roots.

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

section Root

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {q : E[X]} [Fact (Irreducible q)]
  [IsCMField (AdjoinRoot q)]

/-- If `v` represents the conjugate of the root of `q` and `q` divides a power of
`X * N'(v) - N`, where `N'` conjugates the coefficients of `N`, then at the root of `q` in the
finite adeles of `E[X]/(q)` the value of `N` is the root times the conjugate of that value. -/
theorem root_mul_star_aeval_eq_of_dvd_pow {v : E[X]}
    (hv : AdjoinRoot.mk q v = star (AdjoinRoot.root q)) {N : 𝔸ᶠ[E][X]} {m : ℕ}
    (h : q.map (algebraMap E 𝔸ᶠ[E]) ∣
      (X * (N.map (starRingEnd 𝔸ᶠ[E])).comp (v.map (algebraMap E 𝔸ᶠ[E])) - N) ^ m) :
    algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] (AdjoinRoot.root q) *
        star (aeval (algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] (AdjoinRoot.root q)) N) =
      aeval (algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] (AdjoinRoot.root q)) N := by
  rw [← AdjoinRoot.aeval_finiteAdele_eq_zero_iff, map_pow] at h
  have h0 := eq_zero_of_pow_eq_zero h
  rwa [map_sub, map_mul, aeval_X, AdjoinRoot.aeval_finiteAdele_map_star_comp hv, sub_eq_zero] at h0

end Root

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
theorem IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm [IsStep E E' μ] {L : Type} [Field L]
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
  exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq (E' := E')
    (fun a ↦ IsStep.apply_unitEmbedding_eq_one (E' := E') a)
    (fun t ht ↦ (IsStep.apply_mul_star_eq_one_iff t).mp ht) hgx hx hu hN

/-- **The step lemma at a factor fixed by `σ`.** -/
theorem IsStep.exists_isSelfAdjoint_of_map_eq [IsStep E E' μ] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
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
      finiteAdeleEquiv _ _ g.toRingEquiv ((θ q) f) := by
    rw [AdjoinRoot.finiteAdeleEquiv_aeval_finiteAdele (σ := σ.toRingEquiv) (g := g.toRingEquiv)
      (fun x ↦ (AdjoinRoot.semiconj_mapAlgEquiv σ hassoc x).symm) f]
    rw [AlgEquiv.coe_toRingEquiv, hg_root]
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
  obtain ⟨y, c, hc⟩ := IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm hg_root
    (IntermediateField.adjoin_root_eq_top q) hzμ (by rw [IsUnit.unit_spec]; exact hroot.symm)
  obtain ⟨c', hc'⟩ := AdjoinRoot.aeval_finiteAdele_surjective (c : 𝔸ᶠ[AdjoinRoot q])
  refine ⟨y, c', hc' ▸ c.isUnit, ?_⟩
  rw [map_mul, hT, hc', ← mul_assoc]
  simpa only [IsUnit.unit_spec, mul_assoc] using hc

omit [IsCMField E] in
/-- A norm root is a unit at the adelic root of a monic irreducible factor `q` of `P`, and `μ`
kills its norm. -/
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
  have hu : IsUnit ((θ q) z) := by
    have := (hz.isUnit_aeval hγ ha).map (AdjoinRoot.finiteAdeleAlgEquiv (P := q))
    rwa [AdjoinRoot.aeval_eq, AdjoinRoot.finiteAdeleAlgEquiv_mk] at this
  refine ⟨hu, ?_⟩
  have hN : Units.map (finiteAdeleNorm E (AdjoinRoot q)) hu.unit =
      Units.map (finiteAdeleNorm E E') d := by
    ext
    rw [Units.coe_map, Units.coe_map, IsUnit.unit_spec, ← finiteAdeleNorm_comp E E' (AdjoinRoot q),
      MonoidHom.comp_apply, hdn, AdjoinRoot.aeval_eq, AdjoinRoot.finiteAdeleNorm_aeval_finiteAdele]
  rw [hN]
  exact mem_kerCompNorm.mp hd

/-- **The step lemma at one prime factor.** Let `q` be an irreducible factor of the conjugation
data, and `l = 1` if `σ` fixes `q`, otherwise `l` the degree of the step. Then `star b · y · T^l b`
is self-adjoint at the adelic root of `q` for some principal idele `y` and some `b` that is a unit
there, where `T c = z · σ(c)`. -/
theorem IsStep.exists_isSelfAdjoint_iterate [IsStep E E' μ] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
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

omit [IsCMField E'] in
open scoped Classical in
/-- An element `σ` of the Galois group of a step that fixes `P` permutes the prime factors of `P`
with minimal period `1`, at a factor fixed by `σ`, or the degree of the step. -/
theorem IsStep.minimalPeriod_primeFactorsPermOfMapEq [IsStep E E' μ] {σ : Gal(E'/E)} {P : E'[X]}
    (hP : P.map (σ.toRingEquiv : E' →+* E') = P) (q : UniqueFactorizationMonoid.primeFactors P) :
    q.val.map (σ : E' →+* E') = q.val ∧
        Function.minimalPeriod (primeFactorsPermOfMapEq σ.toRingEquiv hP) q = 1 ∨
      Function.minimalPeriod (primeFactorsPermOfMapEq σ.toRingEquiv hP) q =
        Module.finrank E E' := by
  let τ := primeFactorsPermOfMapEq σ.toRingEquiv hP
  have hσp : σ ^ Module.finrank E E' = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hper : Function.IsPeriodicPt τ (Module.finrank E E') q := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow]
    apply Subtype.ext
    rw [coe_primeFactorsPermOfMapEq_pow, ← AlgEquiv.toRingEquiv_pow, hσp]
    exact Polynomial.map_id
  rcases (IsStep.prime_finrank E' μ).eq_one_or_self_of_dvd _ hper.minimalPeriod_dvd with h | h
  · refine .inl ⟨?_, h⟩
    have := congrArg Subtype.val (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
    simpa [τ] using this
  · exact .inr h

open UniqueFactorizationMonoid in
open scoped Classical in
/-- **Global norm roots.** Let `E'/E` be a step with character `μ`, `σ ≠ 1` in its Galois group,
`P` the characteristic polynomial of a unitary matrix over `E'` with `σ(P) = P`, and `z` a norm
root for `P`. Then there are `w ∈ E'[X]` and `c` over the finite adeles of `E'` such that, with
`x = w · z · σ(c)`, at every adelic unitary `γ` killed by the radical of `P`, `x(γ)` is a unit and
every root quotient of `x` at `γ` is a root quotient of `c` at `γ`. -/
theorem IsStep.exists_global_root [IsStep E E' μ] {n : Type*} [Fintype n] [DecidableEq n]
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
  classical
  set P := (γ' : Matrix n n E').charpoly with hPdef
  set k := algebraMap E' 𝔸ᶠ[E'] with hk
  set T : 𝔸ᶠ[E'][X] → 𝔸ᶠ[E'][X] := fun c ↦ z * c.map (ρ σ) with hT
  have hγ' : (γ' : Matrix n n E').conjTranspose * γ' = 1 := Unitary.star_mul_self_of_mem γ'.prop
  -- `X` is invertible modulo `P`
  obtain ⟨v', v, hv⟩ : IsCoprime P X := by
    rw [hPdef, ← Matrix.isUnit_aeval_iff_isCoprime_charpoly, aeval_X]
    exact Unitary.isUnit_coe
  have P_ne : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have fac (q : primeFactors P) : Irreducible q.val ∧ q.val.Monic ∧ q.val ∣ P :=
    (Polynomial.mem_normalizedFactors_iff P_ne).mp (mem_primeFactors.mp q.property)
  have irr (q : primeFactors P) : Fact (Irreducible q.val) := ⟨(fac q).1⟩
  have cm (q : primeFactors P) : IsCMField (AdjoinRoot q.val) :=
    isCMField_adjoinRoot_of_dvd_charpoly hγ' (fac q).2.2
  have hv_q (q : primeFactors P) : AdjoinRoot.mk q.val v = star (AdjoinRoot.root q.val) :=
    adjoinRoot_mk_eq_star_root_of_dvd_charpoly hγ' (fac q).2.2
      ((fac q).2.2.trans (Dvd.intro (-v') (by linear_combination -hv)))
  -- the image of `γ'` in the finite adeles
  have hkstar (x : E') : k (star x) = star (k x) := by
    rw [_root_.NumberField.IsCMField.star_eq_complexConj, hk,
      FiniteAdeleRing.algebraMap_complexConj]
  let γ₀ := Matrix.unitaryMap k hkstar γ'
  have hγ₀ : (γ₀ : Matrix n n 𝔸ᶠ[E']).charpoly = P.map k := by
    rw [Matrix.coe_unitaryMap, Matrix.charpoly_map]
  have hinv (M : Matrix n n 𝔸ᶠ[E']) (hM : aeval M (P.map k) = 0) : aeval M (v.map k) * M = 1 := by
    have := congrArg (fun f ↦ aeval M (f.map k)) hv
    simpa [Polynomial.map_add, Polynomial.map_mul, hM] using this
  have hv₀ := hinv γ₀ (by rw [← hγ₀, Matrix.aeval_self_charpoly])
  have hdvd (q : primeFactors P) := (Polynomial.map_dvd k (fac q).2.2).trans
    (hz.dvd_sub_pow hγ₀ hv₀)
  -- `σ` permutes the prime factors of `P`, with period `1` or the prime degree
  have hP' : P.map (σ.toRingEquiv : E' →+* E') = P := hP
  let τ := primeFactorsPermOfMapEq σ.toRingEquiv hP'
  have hl := IsStep.minimalPeriod_primeFactorsPermOfMapEq (μ := μ) hP'
  -- `σ` carries `E'[X]/(q)` to `E'[X]/(τ q)`, and `T` to a twisted multiplication by `z`
  have hassoc (q : primeFactors P) : Associated (q.val.map (σ : E' →+* E')) (τ q).val :=
    .of_eq (coe_primeFactorsPermOfMapEq _ hP' q).symm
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
    exact IsStep.exists_isSelfAdjoint_iterate hσ (hv_q q) hu hμu (hdvd q) (hl q)
  obtain ⟨y, c₀, hyc⟩ := TauCeti.exists_isSelfAdjoint_along_periodicOrbits
    (fun q ↦ (τ.injective.mem_periodicPts q)) (fun q ↦ ⇑(θ q.val))
    (fun q ↦ (FiniteAdeleRing.unitEmbedding (𝓞 (AdjoinRoot q.val)) (AdjoinRoot q.val)).toOneHom)
    (fun q x ↦ (θ (τ q).val) z * finiteAdeleEquiv _ _ (g q) x)
    (fun q {x} hx ↦ (exists_isUnit_aeval_finiteAdele hz hγ₀ (fac (τ q)).2.1
      (fac (τ q)).2.2).1.mul (hx.map _)) hθT h_period
  obtain ⟨c, hc⟩ := AdjoinRoot.exists_forall_aeval_finiteAdele_eq fun q ↦ (θ q.val) (c₀ q)
  choose w₀ hw₀ using fun q : primeFactors P ↦ AdjoinRoot.mk_surjective (g := q.val) (y q)
  obtain ⟨w, hw⟩ := exists_forall_map_dvd_sub_primeFactors (RingHom.id E') P w₀
  have hw_eq (q : primeFactors P) : AdjoinRoot.mk q.val w = y q := by
    rw [← hw₀, AdjoinRoot.mk_eq_mk]
    simpa only [Polynomial.map_id] using hw q
  refine ⟨w, c, fun γ hγ ↦ ?_⟩
  set x : 𝔸ᶠ[E'][X] := w.map k * T c with hx
  have hθx (q : primeFactors P) : (θ q.val) x =
      (((FiniteAdeleRing.unitEmbedding (𝓞 (AdjoinRoot q.val)) (AdjoinRoot q.val)).toOneHom (y q) :
        (𝔸ᶠ[AdjoinRoot q.val])ˣ) : 𝔸ᶠ[AdjoinRoot q.val]) * (θ q.val) (T c) := by
    rw [hx, map_mul, AdjoinRoot.aeval_finiteAdele_map, hw_eq, MonoidHom.toOneHom_coe,
      FiniteAdeleRing.unitEmbedding_apply]
  have hloc (q : primeFactors P) := hyc c hc q
  obtain ⟨x', hx'⟩ := AdjoinRoot.exists_forall_aeval_finiteAdele_eq fun q ↦
    ((hθx q ▸ (hloc q).1).unit⁻¹ : (𝔸ᶠ[AdjoinRoot q.val])ˣ)
  have hPγ : aeval (γ : Matrix n n 𝔸ᶠ[E']) (P.map k) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.map_dvd k (radical_dvd_self (a := P))) hγ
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
