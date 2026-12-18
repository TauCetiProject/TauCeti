/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Irreducible polynomials without roots modulo infinitely many primes

Let `K` be a number field and let `f ∈ 𝓞_K[x]`, of degree at least two, be irreducible over `K`.
Then `f` has no root modulo infinitely many primes `𝔭` of `𝓞_K`: no `w ∈ 𝓞_K` has `f(w) ∈ 𝔭`
(`TauCeti.infinite_setOf_forall_eval_notMem`).

For monic `f`, let `L` be the splitting field of `f` over `K`. By Jordan's lemma
(`TauCeti.exists_forall_smul_ne`) the Galois group of `L / K`, acting transitively on the roots,
contains an element `σ` fixing no root; by the Chebotarev density theorem
(`NumberField.Chebotarev.infinite_frobeniusPrimeSet`) `σ` is a Frobenius element at a prime `𝔔`
of `𝓞_L` above infinitely many primes `𝔭`. If `f(w) ∈ 𝔭`, then `w ≡ α (mod 𝔔)` for a root `α`,
hence `w ≡ σ α (mod 𝔔)`, and `α − σ α ∈ 𝔔`; this happens only for the finitely many `𝔭`
containing the norm of the product of the differences of distinct roots. A polynomial `f` with
leading coefficient `a` is reduced to the monic case through its integral normalization `g`, for
which `g(a w) = a^{deg f − 1} f(w)`.

The argument is adapted from `POLY/Irreducibility/HilbertFrobenius.lean` of B. Braams,
`lean-POLY` (<https://github.com/bjbraams/lean-POLY>).

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer, 1976, Part VIII,
  Problem 100, p. 131, and its solution, p. 323.
* J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. 40 (2003), 429–440.
-/

public section

open Polynomial IsDedekindDomain
open scoped NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- Over the ring of integers of the splitting field `L` of `f` over `K`, a monic `f` is the
product of the factors `X − α` over its roots `α` in `L`. -/
private theorem map_eq_prod_X_sub_C_rootSet {f : (𝓞 K)[X]} {g : K[X]} (hf : f.Monic)
    (hfg : f.map (algebraMap (𝓞 K) K) = g) (hsep : g.Separable)
    (ι : g.rootSet g.SplittingField → 𝓞 g.SplittingField)
    (hι : ∀ x, ((ι x : 𝓞 g.SplittingField) : g.SplittingField) = x) :
    f.map (algebraMap (𝓞 K) (𝓞 g.SplittingField)) = ∏ x, (X - C (ι x)) := by
  classical
  apply Polynomial.map_injective (algebraMap (𝓞 g.SplittingField) g.SplittingField)
    NumberField.RingOfIntegers.coe_injective
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod,
    IsScalarTower.algebraMap_eq (𝓞 K) K g.SplittingField, ← Polynomial.map_map, hfg]
  have hm : (g.map (algebraMap K g.SplittingField)).Monic := hfg ▸ (hf.map _).map _
  have hcard := (SplittingField.splits g).natDegree_eq_card_roots
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard.symm]
  have hX (i : g.rootSet g.SplittingField) :
      (X - C (ι i)).map (algebraMap (𝓞 g.SplittingField) g.SplittingField) =
        X - C (i : g.SplittingField) := by
    rw [Polynomial.map_sub, map_X, map_C, ← hι i]
  simp_rw [hX]
  rw [← Finset.prod_subtype ((g.aroots g.SplittingField).toFinset)
      (fun x ↦ by simp [mem_rootSet]) (fun a : g.SplittingField ↦ X - C a),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.2 (nodup_roots hsep.map)]

/-- The monic case of `TauCeti.infinite_setOf_forall_eval_notMem`. -/
private theorem infinite_setOf_forall_eval_notMem_of_monic {f : (𝓞 K)[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap (𝓞 K) K))) (hdeg : 1 < f.natDegree) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | ∀ w, f.eval w ∉ 𝔭.asIdeal}.Infinite := by
  classical
  set g := f.map (algebraMap (𝓞 K) K) with hg
  set L := g.SplittingField
  have : NumberField L := NumberField.of_module_finite K L
  have hsep : g.Separable := hirr.separable
  have : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  have := Gal.galActionAux_isPretransitive hirr
  obtain ⟨σ, hσ⟩ := exists_forall_smul_ne (G := g.Gal) (α := g.rootSet L) (by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep (SplittingField.splits g), hg,
      hf.natDegree_map]
    exact hdeg)
  -- the roots of `f` are integral
  have hint (x : g.rootSet L) : IsIntegral ℤ (x : L) := by
    have hx : aeval (x : L) f = 0 := by
      rw [← aeval_map_algebraMap K, ← hg]
      exact (mem_rootSet.mp x.property).2
    exact isIntegral_trans (R := ℤ) (A := 𝓞 K) _ ⟨f, hf, by rwa [← aeval_def]⟩
  let ι : g.rootSet L → 𝓞 L := fun x ↦ ⟨x, hint x⟩
  have hprod := map_eq_prod_X_sub_C_rootSet hf hg.symm hsep ι fun _ ↦ rfl
  -- the product of the differences of distinct roots, and its norm
  set D : 𝓞 L := ∏ xy ∈ (Finset.univ : Finset (g.rootSet L × g.rootSet L)).filter
    (fun xy ↦ xy.1 ≠ xy.2), (ι xy.1 - ι xy.2)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun xy hxy ↦ sub_ne_zero.2 fun h ↦
    (Finset.mem_filter.1 hxy).2 (Subtype.ext (congrArg (fun y : 𝓞 L ↦ (y : L)) h))
  set e := Algebra.intNorm (𝓞 K) (𝓞 L) D
  have he : e ≠ 0 := by simpa [e] using hD
  refine Set.Infinite.mono ?_ ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K L
    (ConjClasses.mk σ)).sdiff (finite_setOf_mem_asIdeal he))
  rintro 𝔭 ⟨h𝔭S, h𝔭E⟩ w hw
  refine h𝔭E ?_
  obtain ⟨⟨Q, hQ, hQ𝔭⟩, hFrob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭S
  have hover : 𝔭.asIdeal = Q.comap (algebraMap (𝓞 K) (𝓞 L)) := hQ𝔭.over
  have hwQ : algebraMap (𝓞 K) (𝓞 L) (f.eval w) ∈ Q := by rwa [hover] at hw
  rw [← eval₂_at_apply, ← eval_map, hprod, eval_prod] at hwQ
  obtain ⟨x, -, hx⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).1 hwQ
  have hσQ : algebraMap (𝓞 K) (𝓞 L) w - ι (σ • x) ∈ Q := by
    have h := hFrob (algebraMap (𝓞 K) (𝓞 L) w - ι x)
    -- `σ` sends `ι x` to `ι (σ • x)` by the definition of the action on the roots.
    rwa [Q.sub_mem_iff_left (Ideal.pow_mem_of_mem Q (by simpa using hx) _ hFrob.card_pos),
      map_sub, AlgHom.commutes] at h
  have hdiff : ι x - ι (σ • x) ∈ Q := by
    have := Q.sub_mem hσQ (by simpa using hx)
    rwa [sub_sub_sub_cancel_left] at this
  have hDQ : D ∈ Q := Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
    ⟨Finset.mem_univ (x, σ • x), (hσ x).symm⟩)) hdiff
  rw [Set.mem_ofPred_eq, hover]
  exact Ideal.mem_comap.2 (Ideal.mem_of_dvd _ (Algebra.dvd_algebraMap_intNorm_self _ _ D) hDQ)

/-- **Primes without a root** (Pólya–Szegő, Part VIII, Problem 100, for degree two over `ℚ`): a
polynomial `f ∈ 𝓞_K[x]` of degree at least two that is irreducible over the number field `K` has
no root modulo infinitely many primes `𝔭` of `𝓞_K`, that is, `f(w) ∉ 𝔭` for every `w ∈ 𝓞_K`. -/
theorem infinite_setOf_forall_eval_notMem {f : (𝓞 K)[X]}
    (hirr : Irreducible (f.map (algebraMap (𝓞 K) K))) (hdeg : 1 < f.natDegree) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | ∀ w, f.eval w ∉ 𝔭.asIdeal}.Infinite := by
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  have hf0 : f ≠ 0 := fun h ↦ hirr.ne_zero (by rw [h, Polynomial.map_zero])
  have hlc : algebraMap (𝓞 K) K f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (leadingCoeff_ne_zero.2 hf0)
  set g := f.integralNormalization
  have hgirr : Irreducible (g.map (algebraMap (𝓞 K) K)) := by
    rw [← integralNormalization_map _ _ hlc, ← irreducible_mul_isUnit (isUnit_C.2
      (leadingCoeff_ne_zero.2 (hirr.ne_zero)).isUnit), integralNormalization_mul_C_leadingCoeff]
    exact hirr.scaleRoots (leadingCoeff_ne_zero.2 hirr.ne_zero).isUnit
  refine Set.Infinite.mono ?_ (infinite_setOf_forall_eval_notMem_of_monic
    (monic_integralNormalization hf0) hgirr (by rwa [natDegree_integralNormalization]))
  intro 𝔭 h𝔭 w hw
  refine h𝔭 (f.leadingCoeff * w) ?_
  have := integralNormalization_eval₂_leadingCoeff_mul hdeg.le (RingHom.id _) w
  rw [eval₂_id, eval₂_id, RingHom.id_apply] at this
  rw [this]
  exact Ideal.mul_mem_left _ _ hw

end TauCeti
