/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import Mathlib.NumberTheory.Padics.Complex
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding

/-!
# Embedding fibres at a split prime of an imaginary quadratic subfield

Let `F` be a CM field containing an imaginary quadratic field `K`, and choose one place `u`
of `K` above a split rational prime `p`. The places of `F` over `u` correspond by contraction
to the places of the maximal real subfield of `F` over `p`.

A comparison `ℂ ≃+* PadicAlgCl p` partitions the complex embeddings of `F` according to the
places they induce at `p`. The fibres over places above `u` form a CM type. This is the
indexing of the local factors and the sets of embeddings used in Caraiani–Scholze,
*On the generic part of the cohomology of compact unitary Shimura varieties*,
Ann. of Math. 186 (2017), §5.4 and Theorem 5.5.7.
-/

public section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K F : Type*} [Field K] [NumberField K] [IsCMField K]
  [Field F] [NumberField F] [IsCMField F] [Algebra K F]

/-- Contraction commutes with complex conjugation in an extension of CM fields. -/
@[simp]
theorem under_conjPlace_cmSubfield (v : HeightOneSpectrum (𝓞 F)) :
    v.conjPlace.under (𝓞 K) = (v.under (𝓞 K)).conjPlace := by
  exact under_eq_iff_liesOver.mpr inferInstance

/-- The places of a CM field above a chosen split place of its imaginary quadratic subfield
correspond by contraction to the places of its maximal real subfield over the rational prime. -/
noncomputable def liesOverEquivMaximalRealSubfield (u : HeightOneSpectrum (𝓞 K))
    (hK : Module.finrank ℚ K = 2) (hu : u.conjPlace ≠ u) :
    {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.LiesOver u.asIdeal} ≃
      {w : HeightOneSpectrum (𝓞 (maximalRealSubfield F)) //
        w.asIdeal.LiesOver (u.asIdeal.under ℤ)} := by
  let f (v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.LiesOver u.asIdeal}) :
      {w : HeightOneSpectrum (𝓞 (maximalRealSubfield F)) //
        w.asIdeal.LiesOver (u.asIdeal.under ℤ)} :=
    ⟨v.val.under _, ⟨by
      rw [under_asIdeal, Ideal.under_under]
      simpa only [Ideal.under_under] using congrArg (Ideal.under ℤ) v.property.over⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w h
    have hvw := under_eq_under_iff_eq_or_eq_conjPlace.mp (congrArg Subtype.val h)
    have hv := under_eq_iff_liesOver.mpr v.property
    have hw := under_eq_iff_liesOver.mpr w.property
    refine Subtype.ext (hvw.resolve_right fun hc ↦ hu ?_)
    rw [hc, under_conjPlace_cmSubfield, hw] at hv
    exact hv
  · intro w
    obtain ⟨v, hv⟩ := under_surjective (𝓞 (maximalRealSubfield F)) (B := 𝓞 F) w.val
    let q := v.under (𝓞 K)
    have hq : q.asIdeal.LiesOver (u.asIdeal.under ℤ) := ⟨calc
      u.asIdeal.under ℤ = w.val.asIdeal.under ℤ := w.property.over
      _ = (v.under (𝓞 (maximalRealSubfield F))).asIdeal.under ℤ := by rw [hv]
      _ = q.asIdeal.under ℤ := by simp only [q, under_asIdeal, Ideal.under_under]⟩
    rcases eq_or_eq_conjPlace_of_finrank_eq_two hK u (Q := q.asIdeal) with h | h
    · exact ⟨⟨v, under_eq_iff_liesOver.mp (HeightOneSpectrum.ext h)⟩, Subtype.ext hv⟩
    · have hqu : v.under (𝓞 K) = u.conjPlace := HeightOneSpectrum.ext h
      have hc : v.conjPlace.under (𝓞 K) = u := by
        rw [under_conjPlace_cmSubfield, hqu, conjPlace_conjPlace]
      exact ⟨⟨v.conjPlace, under_eq_iff_liesOver.mp hc⟩,
        Subtype.ext ((under_conjPlace v).trans hv)⟩

/-- The split-place correspondence sends a place to its contraction. -/
@[simp]
theorem liesOverEquivMaximalRealSubfield_apply (u : HeightOneSpectrum (𝓞 K))
    (hK : Module.finrank ℚ K = 2) (hu : u.conjPlace ≠ u)
    (v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.LiesOver u.asIdeal}) :
    (u.liesOverEquivMaximalRealSubfield hK hu v).val =
      v.val.under (𝓞 (maximalRealSubfield F)) := (rfl)

end IsDedekindDomain.HeightOneSpectrum

namespace RingEquiv

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- The complex embeddings inducing `v` under the comparison with the algebraic closure
of `ℚ_[p]`. -/
noncomputable def complexEmbeddingsAt (ι : ℂ ≃+* PadicAlgCl p) (v : HeightOneSpectrum (𝓞 F)) :
    Set (F →+* ℂ) :=
  (fun τ : F →+* ℂ ↦ (ι.toRingHom.comp τ).padicPrime p) ⁻¹' {v}

/-- Membership in an embedding fibre is equality of the induced prime with its index. -/
@[simp]
theorem mem_complexEmbeddingsAt {ι : ℂ ≃+* PadicAlgCl p} {v : HeightOneSpectrum (𝓞 F)}
    {τ : F →+* ℂ} :
    τ ∈ ι.complexEmbeddingsAt v ↔ (ι.toRingHom.comp τ).padicPrime p = v :=
  Iff.rfl

/-- Distinct places give disjoint sets of complex embeddings. -/
theorem pairwiseDisjoint_complexEmbeddingsAt (ι : ℂ ≃+* PadicAlgCl p) :
    Pairwise (Disjoint on (ι.complexEmbeddingsAt (F := F))) :=
  pairwise_disjoint_fiber _

/-- An embedding fibre is nonempty exactly at the places above `p`. -/
theorem complexEmbeddingsAt_nonempty_iff (ι : ℂ ≃+* PadicAlgCl p)
    (v : HeightOneSpectrum (𝓞 F)) :
    (ι.complexEmbeddingsAt v).Nonempty ↔ (p : 𝓞 F) ∈ v.asIdeal := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact mem_complexEmbeddingsAt.mp hτ ▸ (ι.toRingHom.comp τ).natCast_p_mem_padicPrime p
  · intro hv
    obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq p hv
    refine ⟨ι.symm.toRingHom.comp σ, mem_complexEmbeddingsAt.mpr ?_⟩
    rw [← RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.id_comp, hσ]

/-- A conjugate complex embedding induces the conjugate prime. -/
@[simp]
theorem padicPrime_comp_star [IsCMField F] (ι : ℂ ≃+* PadicAlgCl p) (τ : F →+* ℂ) :
    ((ι : ℂ →+* PadicAlgCl p).comp (star τ)).padicPrime p =
      (((ι : ℂ →+* PadicAlgCl p).comp τ).padicPrime p).conjPlace := by
  have hτ : star τ = τ.comp (complexConj F : F →+* F) := by
    ext x
    simp [RingHom.star_apply, RCLike.star_def]
  rw [hτ, ← RingHom.comp_assoc, RingHom.padicPrime_comp_complexConj]

end RingEquiv

namespace TauCeti.CMType

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {p : ℕ} [Fact p.Prime]

/-- The CM type on an imaginary quadratic field selecting the embedding inducing the chosen
place above a split prime. Use `CMType.induced` to select the extensions of this embedding
to a larger field. -/
noncomputable def ofSplitPrime (ι : ℂ ≃+* PadicAlgCl p) (u : HeightOneSpectrum (𝓞 K))
    (hK : Module.finrank ℚ K = 2) (hp : (p : 𝓞 K) ∈ u.asIdeal) (hu : u.conjPlace ≠ u) :
    CMType K where
  carrier := ι.complexEmbeddingsAt u
  star_mem_iff' τ := by
    let q := (ι.toRingHom.comp τ).padicPrime p
    have over_u : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (TauCeti.NumberField.liesOver_span_natCast_iff u.isPrime.ne_top).2 hp
    have over_q : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (TauCeti.NumberField.liesOver_span_natCast_iff q.isPrime.ne_top).2
        ((ι.toRingHom.comp τ).natCast_p_mem_padicPrime p)
    have : q.asIdeal.LiesOver (u.asIdeal.under ℤ) := by
      rw [← over_u.over]
      exact over_q
    have hpair : q = u ∨ q = u.conjPlace :=
      (eq_or_eq_conjPlace_of_finrank_eq_two hK u (Q := q.asIdeal)).imp
        HeightOneSpectrum.ext HeightOneSpectrum.ext
    simp only [RingEquiv.mem_complexEmbeddingsAt, RingEquiv.toRingHom_eq_coe,
      RingEquiv.padicPrime_comp_star]
    -- Use the local name for the induced prime in both sides of the conjugacy condition.
    change q.conjPlace = u ↔ q ≠ u
    rcases hpair with h | h <;> simp [h, hu]

/-- Membership in the split-prime CM type is determined by the induced prime. -/
@[simp]
theorem mem_ofSplitPrime {ι : ℂ ≃+* PadicAlgCl p} {u : HeightOneSpectrum (𝓞 K)}
    {hK : Module.finrank ℚ K = 2} {hp : (p : 𝓞 K) ∈ u.asIdeal} {hu : u.conjPlace ≠ u}
    {τ : K →+* ℂ} :
    τ ∈ ofSplitPrime ι u hK hp hu ↔ (ι.toRingHom.comp τ).padicPrime p = u :=
  Iff.rfl

/-- The split-prime CM type induced on an extension field is the union of the complex embedding
fibres indexed by the places above the chosen place of the imaginary quadratic subfield. -/
theorem coe_induced_ofSplitPrime {F : Type*} [Field F] [NumberField F] [Algebra K F]
    (ι : ℂ ≃+* PadicAlgCl p) (u : HeightOneSpectrum (𝓞 K))
    (hK : Module.finrank ℚ K = 2) (hp : (p : 𝓞 K) ∈ u.asIdeal) (hu : u.conjPlace ≠ u) :
    ((ofSplitPrime ι u hK hp hu).induced (algebraMap K F) : Set (F →+* ℂ)) =
      ⋃ v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.LiesOver u.asIdeal},
        ι.complexEmbeddingsAt v.val := by
  ext τ
  have hcontract : (((ι.toRingHom.comp τ).comp (algebraMap K F)).padicPrime p) =
      ((ι.toRingHom.comp τ).padicPrime p).under (𝓞 K) := by
    apply HeightOneSpectrum.ext
    rw [RingHom.asIdeal_padicPrime_comp, under_asIdeal, Ideal.under_def]
    rfl
  simp only [SetLike.mem_coe, mem_induced, mem_ofSplitPrime, Set.mem_iUnion,
    RingEquiv.mem_complexEmbeddingsAt]
  rw [← RingHom.comp_assoc, hcontract, under_eq_iff_liesOver]
  simp

end TauCeti.CMType
