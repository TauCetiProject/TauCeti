/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.Algebra.Quaternion.RestrictedProduct
import TauCeti.NumberTheory.Quaternion.Ramification.Classification
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Quaternion algebras over the finite adeles away from a set of places

Let `F` be a number field and `S` a set of finite places of `F`. This file proves that two
quaternion algebras `ℍ[F,a,b]` and `ℍ[F,c,d]` become isomorphic over the finite adele ring
`𝔸_f^S` away from `S` if and only if they are ramified at the same finite places outside `S`.

The completions at the places outside `S` are then isomorphic. At almost all places `2`, `a`, `b`,
`c` and `d` are units, both algebras split over the local integers by Hensel's lemma, and the local
isomorphism can be chosen to preserve the quaternions with integral coordinates. So the local
isomorphisms assemble over the restricted product.

In particular the finite adelic points away from `S` of the unit groups of two such algebras are
identified, even if the algebras are not isomorphic over `F`.

## Main results

* `TauCeti.QuaternionAlgebra.exists_nonempty_algEquiv_matrix_adicCompletionIntegers`: at a place
  where `2` and the parameters are units, the completion comes from a split quaternion algebra over
  the local integers.
* `TauCeti.QuaternionAlgebra.exists_algEquiv_adicCompletion_forall_mem_adicCompletionIntegers_iff`:
  at a place where `2` and the parameters are units, the completions are isomorphic by an
  isomorphism that preserves integrality of the coordinates.
* `TauCeti.QuaternionAlgebra.exists_reducedTrace_eq_normForm_eq_of_mem_adicCompletionIntegers`: at
  such a place every integral reduced trace and reduced norm is attained by an element with integral
  coordinates.
* `TauCeti.QuaternionAlgebra.nonempty_algEquiv_finiteAdeleRingAway_iff`: the criterion over
  `𝔸_f^S`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapters 14 and 27.
-/

public section

open IsDedekindDomain NumberField _root_.QuaternionAlgebra

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

/-- Let `K` be the fraction field of a Dedekind domain and `v` a finite place with finite residue
field at which `2`, `a` and `b` are units. Then `ℍ[K_v,a,b]` comes from a split quaternion algebra
over the local integers. -/
theorem exists_nonempty_algEquiv_matrix_adicCompletionIntegers
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R} [Finite (R ⧸ v.asIdeal)]
    {a b : K} (h2 : v.valuation K 2 = 1) (ha : v.valuation K a = 1) (hb : v.valuation K b = 1) :
    ∃ a' b' : v.adicCompletionIntegers K,
      algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) a' = algebraMap K _ a ∧
      algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) b' = algebraMap K _ b ∧
      Nonempty (ℍ[v.adicCompletionIntegers K,a',b'] ≃ₐ[v.adicCompletionIntegers K]
        Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K)) := by
  have hunit {x : K} (hx : v.valuation K x = 1) : ∃ x' : v.adicCompletionIntegers K, IsUnit x' ∧
      algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x' = algebraMap K _ x :=
    v.exists_isUnit_adicCompletionIntegers_of_valuation_eq_one hx
  obtain ⟨t, ht, ht2⟩ := hunit h2
  obtain rfl : t = 2 := FaithfulSMul.algebraMap_injective (v.adicCompletionIntegers K)
    (v.adicCompletion K) (by simp only [ht2, map_ofNat])
  obtain ⟨a', ha', haa⟩ := hunit ha
  obtain ⟨b', hb', hbb⟩ := hunit hb
  exact ⟨a', b', haa, hbb, nonempty_algEquiv_matrix_iff_of_henselianLocalRing.2 ⟨ht, ha', hb'⟩⟩

/-- Let `K` be the fraction field of a Dedekind domain and `v` a finite place with finite residue
field at which `2`, `a`, `b`, `c` and `d` are units. The completions of `ℍ[K,a,b]` and `ℍ[K,c,d]`
at `v` are isomorphic by an isomorphism that preserves and reflects the quaternions with
coordinates in the local integers. -/
theorem exists_algEquiv_adicCompletion_forall_mem_adicCompletionIntegers_iff
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R} [Finite (R ⧸ v.asIdeal)]
    {a b c d : K} (h2 : v.valuation K 2 = 1) (ha : v.valuation K a = 1) (hb : v.valuation K b = 1)
    (hc : v.valuation K c = 1) (hd : v.valuation K d = 1) :
    ∃ e : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b] ≃ₐ[v.adicCompletion K]
      ℍ[v.adicCompletion K,algebraMap K _ c,algebraMap K _ d],
      ∀ x, (∀ k, equivTuple _ _ _ (e x) k ∈ v.adicCompletionIntegers K) ↔
        ∀ k, equivTuple _ _ _ x k ∈ v.adicCompletionIntegers K := by
  -- Both algebras are split over the local integers, so they are isomorphic there.
  obtain ⟨a', b', haa, hbb, ⟨f⟩⟩ :=
    exists_nonempty_algEquiv_matrix_adicCompletionIntegers h2 ha hb
  obtain ⟨c', d', hcc, hdd, ⟨g⟩⟩ :=
    exists_nonempty_algEquiv_matrix_adicCompletionIntegers h2 hc hd
  refine ⟨baseChangeCongr (algebraMap _ _) haa (map_zero _) hbb hcc (map_zero _) hdd
    (f.trans g.symm), fun x ↦ ?_⟩
  have hrange (z : v.adicCompletion K) :
      z ∈ (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).range ↔
        z ∈ v.adicCompletionIntegers K := by simp
  have h := baseChangeCongr_mem_range_map_iff (algebraMap _ _) haa (map_zero _) hbb hcc
    (map_zero _) hdd (f.trans g.symm) (x := x)
  simpa only [mem_range_map, hrange, equivTuple_apply, Fin.forall_fin_succ, Fin.forall_fin_zero_pi,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true] using h

/-- Let `K` be the fraction field of a Dedekind domain and `v` a finite place with finite residue
field at which `2`, `a` and `b` are units. For all `t` and `n` in the local integers there is a
quaternion over `K_v` with coordinates in the local integers, reduced trace `t` and reduced norm
`n`. -/
theorem exists_reducedTrace_eq_normForm_eq_of_mem_adicCompletionIntegers
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R} [Finite (R ⧸ v.asIdeal)]
    {a b : K} (h2 : v.valuation K 2 = 1) (ha : v.valuation K a = 1) (hb : v.valuation K b = 1)
    {t n : v.adicCompletion K} (ht : t ∈ v.adicCompletionIntegers K)
    (hn : n ∈ v.adicCompletionIntegers K) :
    ∃ x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b],
      (∀ k, equivTuple _ _ _ x k ∈ v.adicCompletionIntegers K) ∧
        reducedTrace _ 0 _ x = t ∧ normForm _ 0 _ x = n := by
  obtain ⟨a', b', haa, hbb, ⟨e⟩⟩ :=
    exists_nonempty_algEquiv_matrix_adicCompletionIntegers h2 ha hb
  obtain ⟨x, hxt, hxn⟩ := exists_reducedTrace_eq_normForm_eq_of_algEquiv_matrix e ⟨t, ht⟩ ⟨n, hn⟩
  refine ⟨map a' 0 b' (algebraMap _ _) haa (map_zero _) hbb x, fun k ↦ ?_, ?_, ?_⟩
  · rw [equivTuple_map]
    exact SetLike.coe_mem _
  · rw [reducedTrace_map, hxt, ValuationSubring.algebraMap_apply]
  · rw [normForm_map, hxn, ValuationSubring.algebraMap_apply]

variable {F : Type*} [Field F] [NumberField F] {a b c d : Fˣ}

/-- **Quaternion algebras over the finite adeles away from `S`.** For a set `S` of finite places
of a number field `F`, the quaternion algebras `ℍ[F,a,b]` and `ℍ[F,c,d]` become isomorphic over the
finite adele ring `𝔸_f^S` away from `S` if and only if they are ramified at the same finite places
outside `S`. -/
theorem nonempty_algEquiv_finiteAdeleRingAway_iff (S : Set (HeightOneSpectrum (𝓞 F))) :
    Nonempty (ℍ[FiniteAdeleRing.Away (𝓞 F) F S,algebraMap F _ (a : F),algebraMap F _ (b : F)]
        ≃ₐ[FiniteAdeleRing.Away (𝓞 F) F S]
      ℍ[FiniteAdeleRing.Away (𝓞 F) F S,algebraMap F _ (c : F),algebraMap F _ (d : F)]) ↔
      ∀ v ∉ S, (IsRamifiedAt a b v ↔ IsRamifiedAt c d v) := by
  have hcoe (x : F) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      algebraMap F (FiniteAdeleRing.Away (𝓞 F) F S) x v = algebraMap F (v.val.adicCompletion F) x :=
    FiniteAdeleRing.Away.algebraMap_apply _ _ _ x v
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
  · have hv' (x : F) := hcoe x ⟨v, hv⟩
    exact nonempty_algEquiv_adicCompletion_iff.1 <| nonempty_algEquiv_map
      (RestrictedProduct.evalRingHom
        (fun w : {w : HeightOneSpectrum (𝓞 F) // w ∉ S} ↦ w.val.adicCompletion F) ⟨v, hv⟩)
      (hv' a) (map_zero _) (hv' b) (hv' c) (map_zero _) (hv' d) h
  · -- Choose the local isomorphisms so that they preserve integrality at the good places.
    have hloc (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
        ∃ e : ℍ[v.val.adicCompletion F,algebraMap F (FiniteAdeleRing.Away (𝓞 F) F S) a v,
              (0 : FiniteAdeleRing.Away (𝓞 F) F S) v,
              algebraMap F (FiniteAdeleRing.Away (𝓞 F) F S) b v] ≃ₐ[v.val.adicCompletion F]
            ℍ[v.val.adicCompletion F,algebraMap F (FiniteAdeleRing.Away (𝓞 F) F S) c v,
              (0 : FiniteAdeleRing.Away (𝓞 F) F S) v,
              algebraMap F (FiniteAdeleRing.Away (𝓞 F) F S) d v],
          (v.val.valuation F 2 = 1 ∧ v.val.valuation F a = 1 ∧ v.val.valuation F b = 1 ∧
            v.val.valuation F c = 1 ∧ v.val.valuation F d = 1) →
          ∀ x, (∀ k, equivTuple _ _ _ (e x) k ∈ v.val.adicCompletionIntegers F) ↔
            ∀ k, equivTuple _ _ _ x k ∈ v.val.adicCompletionIntegers F := by
      rw [hcoe, hcoe, hcoe, hcoe, FiniteAdeleRing.Away.zero_apply]
      by_cases hv : v.val.valuation F 2 = 1 ∧ v.val.valuation F a = 1 ∧
          v.val.valuation F b = 1 ∧ v.val.valuation F c = 1 ∧ v.val.valuation F d = 1
      · let : Finite (𝓞 F ⧸ v.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.val.ne_bot
        obtain ⟨h2, ha, hb, hc, hd⟩ := hv
        obtain ⟨e, he⟩ :=
          exists_algEquiv_adicCompletion_forall_mem_adicCompletionIntegers_iff h2 ha hb hc hd
        exact ⟨e, fun _ ↦ he⟩
      · obtain ⟨e⟩ := nonempty_algEquiv_adicCompletion_iff.2 (h v.val v.property)
        exact ⟨e, fun hv' ↦ absurd hv' hv⟩
    choose e he using hloc
    have hgood {x : F} (hx : x ≠ 0) :
        ∀ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} in Filter.cofinite,
          v.val.valuation F x = 1 :=
      Subtype.val_injective.tendsto_cofinite.eventually
        (Filter.eventually_cofinite.2 (HeightOneSpectrum.finite_setOfPred_valuation_ne_one hx))
    exact ⟨restrictedProductCongr e <| by
      filter_upwards [hgood two_ne_zero, hgood a.ne_zero, hgood b.ne_zero, hgood c.ne_zero,
        hgood d.ne_zero] with v h2 ha hb hc hd using he v ⟨h2, ha, hb, hc, hd⟩⟩

end TauCeti.QuaternionAlgebra
