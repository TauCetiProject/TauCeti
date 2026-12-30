/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import Mathlib.NumberTheory.RamificationInertia.Unramified
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.Ideal.PrimesOver.Transport
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Complete splitting and unramifiedness in composita and Galois closures

Let `M / K` be a finite Galois extension of number fields with group `G`, let `E` be an
intermediate field, and let `𝔭` be a prime of `𝓞 K`. Say that `𝔭` *splits completely* in `E`
when it has `[E : K]` primes above it in `𝓞 E`. This file proves

* `𝔭` splits completely in `E` exactly when every decomposition group `D(Q) ≤ G`, for `Q` a prime
  of `𝓞 M` above `𝔭`, fixes `E` pointwise;
* `𝔭` is unramified in `E` exactly when every inertia group `I(Q)` fixes `E` pointwise.

Both conditions are about the fixing subgroup of `E`, and the Galois correspondence turns a join
of fields into a meet of fixing subgroups. So both properties pass to composita: `𝔭` splits
completely (or is unramified) in `E₁ ⊔ E₂` exactly when it does in `E₁` and in `E₂`, and likewise
for an arbitrary join. Conjugating `E` by `σ ∈ G` conjugates its fixing subgroup, while the
decomposition and inertia groups over `𝔭` are permuted among themselves by the same conjugation;
so neither property changes. As the normal closure of `E` in `M` is the join of the conjugates of
`E`, the prime `𝔭` splits completely (or is unramified) in `E` exactly when it does in the normal
closure. When `M` is itself the normal closure of `E`, this compares `E` with `M` directly.

The normal closure of a finite extension `X / K` inside an arbitrary normal extension `Ω / K`
(for instance a separable closure of `K`) is a finite Galois extension of `K` that need not be
given in advance. Within it, the normal closure of `X` is the whole field, the compositum of the
images of the `K`-embeddings of `X`, and each image is `K`-isomorphic to `X`. So a prime is
unramified in `X` exactly when it is unramified in the normal closure of `X` in `Ω`.

The decomposition-group criterion rests on the local degree formula
`e(Q ∩ E / 𝔭) f(Q ∩ E / 𝔭) = [D(Q) : D(Q) ∩ Gal(M/E)]`, together with the non-Galois count
criterion "`[E : K]` primes above `𝔭` exactly when `e = f = 1` at each". The inertia-group
criterion rests likewise on `e(Q ∩ E / 𝔭) = [I(Q) : I(Q) ∩ Gal(M/E)]`.

## Main results

* `Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le`: `𝔭` splits completely in `E`
  iff every decomposition group above `𝔭` lies in `Gal(M/E)`.
* `Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_eq_bot`: `𝔭` splits completely in `M`
  iff every decomposition group above `𝔭` is trivial.
* `Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le_range_restrictScalarsHom`: for a
  field `F` in a tower `K ⊆ F ⊆ M`, `𝔭` splits completely in `F` iff every decomposition group
  above `𝔭` comes from `Gal(M/F)`.
* `Ideal.ncard_primesOver_sup_eq_finrank_iff`, `Ideal.ncard_primesOver_iSup_eq_finrank_iff`:
  complete splitting in a compositum.
* `Ideal.ncard_primesOver_map_eq_finrank_iff`: complete splitting in a conjugate field.
* `Ideal.ncard_primesOver_normalClosure_eq_finrank_iff`: `𝔭` splits completely in `E` iff it
  splits completely in the normal closure of `E`.
* `Ideal.ncard_primesOver_eq_finrank_iff_of_normalClosure_eq_top`: the same, when `M` is the
  normal closure of `E`.
* `Ideal.ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le`: a rational prime splits
  completely in a number field `F` embedded in a Galois extension `N / ℚ` iff every decomposition
  group above it fixes `F`.
* `Ideal.isUnramifiedIn_iff_forall_inertia_le`: `𝔭` is unramified in `E` iff every inertia group
  above `𝔭` lies in `Gal(M/E)`.
* `Ideal.isUnramifiedIn_sup_iff`, `Ideal.isUnramifiedIn_iSup_iff`,
  `Ideal.isUnramifiedIn_map_iff`, `Ideal.isUnramifiedIn_normalClosure_iff`: the same four
  consequences for unramifiedness.
* `Ideal.isUnramifiedIn_normalClosure_iff_of_normal`: `𝔭` is unramified in a finite extension
  `X` of `K` iff it is unramified in the normal closure of `X` in a normal extension of `K`.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter I, §9, Exercise 4.
-/

public section

open IntermediateField Module

open scoped NumberField Pointwise

namespace Ideal

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

/-! ### Complete splitting -/

/-- **Complete splitting through decomposition groups.** For `M / K` Galois and `E` an
intermediate field, a prime `p` of `𝓞 K` has `[E : K]` primes above it in `𝓞 E` exactly when the
decomposition group of every prime of `𝓞 M` above `p` fixes `E` pointwise. -/
theorem ncard_primesOver_eq_finrank_iff_forall_stabilizer_le (p : Ideal (𝓞 K)) [p.IsPrime]
    (E : IntermediateField K M) :
    (p.primesOver (𝓞 E)).ncard = finrank K E ↔
      ∀ Q ∈ p.primesOver (𝓞 M), MulAction.stabilizer (M ≃ₐ[K] M) Q ≤ E.fixingSubgroup := by
  obtain ⟨H, rfl⟩ : ∃ H, fixedField H = E := ⟨_, IsGalois.fixedField_fixingSubgroup E⟩
  rw [fixingSubgroup_fixedField, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 (fixedField H)),
    Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
  -- at each prime, `e = f = 1` says the index `[D(Q) : D(Q) ∩ H]` is one
  simp_rw [← mul_eq_one, ← Subgroup.relIndex_eq_one]
  refine ⟨fun h Q hQ ↦ ?_, fun h P hP ↦ ?_⟩
  · have := hQ.1
    rw [← ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex]
    have : Q.under (𝓞 ↥(fixedField H)) ∈ p.primesOver (𝓞 ↥(fixedField H)) := by
      exact ⟨inferInstance, ⟨by rw [under_under]; exact hQ.2.over⟩⟩
    exact h _ this
  · have := hP.1
    have := hP.2
    obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 M)))
    have : Q.IsPrime := hQprime
    have : Q.LiesOver P := hQover
    rw [← (over_def Q P).symm]
    rw [ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex]
    exact h Q ⟨inferInstance, LiesOver.trans Q P p⟩

/-- **Complete splitting in a Galois extension.** For `M / K` Galois, a prime `p` of `𝓞 K` has
`[M : K]` primes above it exactly when the decomposition group of every prime above it is
trivial. -/
theorem ncard_primesOver_eq_finrank_iff_forall_stabilizer_eq_bot (p : Ideal (𝓞 K))
    [p.IsPrime] :
    (p.primesOver (𝓞 M)).ncard = finrank K M ↔
      ∀ Q ∈ p.primesOver (𝓞 M), MulAction.stabilizer (M ≃ₐ[K] M) Q = ⊥ := by
  rw [← IsGaloisGroup.card_eq_finrank (M ≃ₐ[K] M) K M,
    ncard_primesOver_eq_natCard_iff_forall_stabilizer_eq_bot]

/-- **Complete splitting in a compositum.** A prime `p` of `𝓞 K` splits completely in `E₁ ⊔ E₂`
exactly when it splits completely in `E₁` and in `E₂`. -/
theorem ncard_primesOver_sup_eq_finrank_iff (p : Ideal (𝓞 K)) [p.IsPrime]
    (E₁ E₂ : IntermediateField K M) :
    (p.primesOver (𝓞 ↥(E₁ ⊔ E₂))).ncard = finrank K ↥(E₁ ⊔ E₂) ↔
      (p.primesOver (𝓞 E₁)).ncard = finrank K E₁ ∧
        (p.primesOver (𝓞 E₂)).ncard = finrank K E₂ := by
  simp only [ncard_primesOver_eq_finrank_iff_forall_stabilizer_le, fixingSubgroup_sup,
    le_inf_iff, ← forall_and]

/-- **Complete splitting in an arbitrary compositum.** A prime `p` of `𝓞 K` splits completely in
`⨆ i, E i` exactly when it splits completely in every `E i`. -/
theorem ncard_primesOver_iSup_eq_finrank_iff (p : Ideal (𝓞 K)) [p.IsPrime]
    {ι : Sort*} (E : ι → IntermediateField K M) :
    (p.primesOver (𝓞 ↥(⨆ i, E i))).ncard = finrank K ↥(⨆ i, E i) ↔
      ∀ i, (p.primesOver (𝓞 (E i))).ncard = finrank K (E i) := by
  simp only [ncard_primesOver_eq_finrank_iff_forall_stabilizer_le, fixingSubgroup_iSup,
    le_iInf_iff]
  exact ⟨fun h i Q hQ ↦ h Q hQ i, fun h Q hQ i ↦ h i Q hQ⟩

/-- **Complete splitting in a conjugate field.** A prime `p` of `𝓞 K` splits completely in
`σ E` exactly when it splits completely in `E`. -/
theorem ncard_primesOver_map_eq_finrank_iff (p : Ideal (𝓞 K)) [p.IsPrime]
    (E : IntermediateField K M) (σ : M ≃ₐ[K] M) :
    (p.primesOver (𝓞 ↥(E.map (σ : M →ₐ[K] M)))).ncard = finrank K ↥(E.map (σ : M →ₐ[K] M)) ↔
      (p.primesOver (𝓞 E)).ncard = finrank K E := by
  obtain ⟨H, rfl⟩ : ∃ H, fixedField H = E := ⟨_, IsGalois.fixedField_fixingSubgroup E⟩
  rw [← H.fixedField_map_conj σ, ncard_primesOver_eq_finrank_iff_forall_stabilizer_le,
    ncard_primesOver_eq_finrank_iff_forall_stabilizer_le, fixingSubgroup_fixedField,
    fixingSubgroup_fixedField]
  -- `D(σ • Q) = σ D(Q) σ⁻¹`, and `σ` permutes the primes above `p`
  refine ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · have hσQ : σ • Q ∈ p.primesOver (𝓞 M) := by
      have := hQ.1
      have := hQ.2
      exact ⟨inferInstance, inferInstance⟩
    have := h _ hσQ
    rwa [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
      Subgroup.map_le_map_iff_of_injective (MulAut.conj σ).injective] at this
  · rw [← smul_inv_smul σ Q, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    have hσQ : σ⁻¹ • Q ∈ p.primesOver (𝓞 M) := by
      have := hQ.1
      have := hQ.2
      exact ⟨inferInstance, inferInstance⟩
    exact Subgroup.map_mono (h _ hσQ)

/-- **Complete splitting in the normal closure.** A prime `p` of `𝓞 K` splits completely in an
intermediate field `E` of `M / K` exactly when it splits completely in the normal closure of `E`
in `M`. -/
theorem ncard_primesOver_normalClosure_eq_finrank_iff (p : Ideal (𝓞 K)) [p.IsPrime]
    (E : IntermediateField K M) :
    (p.primesOver (𝓞 (normalClosure K E M))).ncard = finrank K (normalClosure K E M) ↔
      (p.primesOver (𝓞 E)).ncard = finrank K E := by
  rw [normalClosure_def'' E, ncard_primesOver_iSup_eq_finrank_iff]
  simp only [ncard_primesOver_map_eq_finrank_iff, forall_const]

/-- **Complete splitting in a field and in its Galois closure.** If `M` is the normal closure of
the intermediate field `E`, a prime `p` of `𝓞 K` splits completely in `E` exactly when it splits
completely in `M`. -/
theorem ncard_primesOver_eq_finrank_iff_of_normalClosure_eq_top (p : Ideal (𝓞 K)) [p.IsPrime]
    {E : IntermediateField K M} (hE : normalClosure K E M = ⊤) :
    (p.primesOver (𝓞 E)).ncard = finrank K E ↔
      (p.primesOver (𝓞 M)).ncard = finrank K M := by
  rw [← ncard_primesOver_normalClosure_eq_finrank_iff,
    ncard_primesOver_eq_finrank_iff_forall_stabilizer_le, hE, fixingSubgroup_top,
    ncard_primesOver_eq_finrank_iff_forall_stabilizer_eq_bot]
  simp only [le_bot_iff]

/-- **Complete splitting through decomposition groups, for a field in a tower.** Let `M / K` be
Galois and `F` a field between them. A prime `p` of `𝓞 K` has `[F : K]` primes above it in
`𝓞 F` exactly when the decomposition group in `Gal(M/K)` of every prime of `𝓞 M` above `p` comes
from `Gal(M/F)`. This is `Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le` for the
image of `F` in `M`. -/
theorem ncard_primesOver_eq_finrank_iff_forall_stabilizer_le_range_restrictScalarsHom
    {F : Type*} [Field F] [Algebra K F] [Algebra F M] [IsScalarTower K F M]
    (p : Ideal (𝓞 K)) [p.IsPrime] :
    (p.primesOver (𝓞 F)).ncard = finrank K F ↔
      ∀ Q ∈ p.primesOver (𝓞 M), MulAction.stabilizer (M ≃ₐ[K] M) Q ≤
        (AlgEquiv.restrictScalarsHom K : (M ≃ₐ[F] M) →* (M ≃ₐ[K] M)).range := by
  set f := IsScalarTower.toAlgHom K F M
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.embeddingSubgroup_def,
    ← ncard_primesOver_eq_finrank_iff_forall_stabilizer_le,
    f.equivFieldRange.toLinearEquiv.finrank_eq,
    ← p.ncard_primesOver_congr (NumberField.RingOfIntegers.mapAlgEquiv f.equivFieldRange)]

/-- **Complete splitting of a rational prime in a subfield of a Galois extension of `ℚ`.** Let
`N / ℚ` be a finite Galois extension and `F` a number field with an embedding `F → N`. A rational
prime `p` splits completely in `F` exactly when the decomposition group in `Gal(N/ℚ)` of every
prime of `𝓞 N` above `p` fixes the image of `F` pointwise.

This is `Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le` for the image of `F`, an
intermediate field of `N / ℚ`, read with base ring `ℤ` and transported back to `F`. -/
theorem ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le {F N : Type*} [Field F]
    [NumberField F] [Field N] [NumberField N] [Algebra F N] [IsGalois ℚ N] (p : ℕ)
    [Fact p.Prime] :
    ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F ↔
      ∀ Q ∈ (span {(p : ℤ)}).primesOver (𝓞 N),
        MulAction.stabilizer (N ≃ₐ[ℚ] N) Q ≤
          (IsScalarTower.toAlgHom ℚ F N).fieldRange.fixingSubgroup := by
  set f := IsScalarTower.toAlgHom ℚ F N
  have : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q₀, hQ₀⟩ : ((span {(p : ℤ)}).primesOver (𝓞 N)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have := hQ₀.1
  have := hQ₀.2
  have hE := ncard_primesOver_eq_finrank_iff_forall_stabilizer_le (Q₀.under (𝓞 ℚ)) f.fieldRange
  rw [primesOver_under_ringOfIntegers_rat_eq (p := span {(p : ℤ)}) Q₀,
    primesOver_under_ringOfIntegers_rat_eq (p := span {(p : ℤ)}) Q₀] at hE
  rw [f.equivFieldRange.toLinearEquiv.finrank_eq, ← ncard_primesOver_congr _
    (NumberField.RingOfIntegers.mapRingEquiv f.equivFieldRange.toRingEquiv).toIntAlgEquiv, hE]

/-! ### Unramifiedness -/

/-- **Unramifiedness through inertia groups.** For `M / K` Galois and `E` an intermediate field,
an ideal `p` of `𝓞 K` is unramified in `E` exactly when the inertia group of every prime of `𝓞 M`
above `p` fixes `E` pointwise. -/
theorem isUnramifiedIn_iff_forall_inertia_le (p : Ideal (𝓞 K)) (E : IntermediateField K M) :
    Algebra.IsUnramifiedIn (𝓞 E) p ↔
      ∀ Q ∈ p.primesOver (𝓞 M), Q.inertia (M ≃ₐ[K] M) ≤ E.fixingSubgroup := by
  obtain ⟨H, rfl⟩ : ∃ H, fixedField H = E := ⟨_, IsGalois.fixedField_fixingSubgroup E⟩
  rw [fixingSubgroup_fixedField, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  -- at each prime, `e = 1` says the index `[I(Q) : I(Q) ∩ H]` is one
  simp_rw [← Subgroup.relIndex_eq_one]
  refine ⟨fun h Q hQ ↦ ?_, fun h P _ hP ↦ ?_⟩
  · have := hQ.1
    rw [← ramificationIdx_under_fixedField_eq_relIndex]
    have : Q.under (𝓞 ↥(fixedField H)) ∈ p.primesOver (𝓞 ↥(fixedField H)) := by
      exact ⟨inferInstance, ⟨by rw [under_under]; exact hQ.2.over⟩⟩
    exact h _ this.2
  · have : P.IsPrime := inferInstance
    have : P.LiesOver p := hP
    obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 M)))
    have : Q.IsPrime := hQprime
    have : Q.LiesOver P := hQover
    rw [← (over_def Q P).symm]
    rw [ramificationIdx_under_fixedField_eq_relIndex]
    exact h Q ⟨inferInstance, LiesOver.trans Q P p⟩

/-- **Unramifiedness in a compositum.** An ideal `p` of `𝓞 K` is unramified in `E₁ ⊔ E₂` exactly
when it is unramified in `E₁` and in `E₂`. -/
theorem isUnramifiedIn_sup_iff (p : Ideal (𝓞 K)) (E₁ E₂ : IntermediateField K M) :
    Algebra.IsUnramifiedIn (𝓞 ↥(E₁ ⊔ E₂)) p ↔
      Algebra.IsUnramifiedIn (𝓞 E₁) p ∧ Algebra.IsUnramifiedIn (𝓞 E₂) p := by
  simp only [isUnramifiedIn_iff_forall_inertia_le, fixingSubgroup_sup, le_inf_iff, ← forall_and]

/-- **Unramifiedness in an arbitrary compositum.** An ideal `p` of `𝓞 K` is unramified in
`⨆ i, E i` exactly when it is unramified in every `E i`. -/
theorem isUnramifiedIn_iSup_iff (p : Ideal (𝓞 K)) {ι : Sort*} (E : ι → IntermediateField K M) :
    Algebra.IsUnramifiedIn (𝓞 ↥(⨆ i, E i)) p ↔ ∀ i, Algebra.IsUnramifiedIn (𝓞 (E i)) p := by
  simp only [isUnramifiedIn_iff_forall_inertia_le, fixingSubgroup_iSup, le_iInf_iff]
  exact ⟨fun h i Q hQ ↦ h Q hQ i, fun h Q hQ i ↦ h i Q hQ⟩

omit [NumberField K] [NumberField M] [IsGalois K M] in
/-- **Unramifiedness in an image field.** For a `K`-embedding `f : M →ₐ[K] M'`, in particular a
conjugation `σ : M ≃ₐ[K] M`, an ideal `p` of `𝓞 K` is unramified in `f E` exactly when it is
unramified in `E`. -/
theorem isUnramifiedIn_map_iff {M' : Type*} [Field M'] [Algebra K M'] (p : Ideal (𝓞 K))
    (E : IntermediateField K M) (f : M →ₐ[K] M') :
    Algebra.IsUnramifiedIn (𝓞 ↥(E.map f)) p ↔ Algebra.IsUnramifiedIn (𝓞 E) p :=
  ((NumberField.RingOfIntegers.mapAlgEquiv (k := K) (E.equivMap f)).isUnramifiedIn_iff p).symm

/-! ### Normal closures in a normal extension -/

section NormalAmbient

variable {X Ω : Type*} [Field X] [Algebra K X] [FiniteDimensional K X] [Field Ω] [Algebra K Ω]
  [Normal K Ω]

/-- **Unramifiedness in a normal closure inside a normal extension.** Let `X` be a finite
extension of `K` admitting a `K`-embedding into a normal extension `Ω` of `K`. An ideal `p` of
`𝓞 K` is unramified in `X` exactly when it is unramified in the normal closure of `X` in `Ω`.
Unlike `Ideal.isUnramifiedIn_normalClosure_iff`, neither `X` nor its normal closure is assumed to
lie in a given finite Galois extension of `K`. -/
theorem isUnramifiedIn_normalClosure_iff_of_normal [Nonempty (X →ₐ[K] Ω)] (p : Ideal (𝓞 K)) :
    Algebra.IsUnramifiedIn (𝓞 (normalClosure K X Ω)) p ↔ Algebra.IsUnramifiedIn (𝓞 X) p := by
  -- The normal closure `M` is finite Galois over `K`, and the normal closure of `X` inside `M`
  -- is `M` itself: the compositum of the images of the `K`-embeddings `X →ₐ[K] M`.
  let M := normalClosure K X Ω
  have : NumberField M := NumberField.of_module_finite K M
  have : IsGalois K M := ⟨⟩
  have : Nonempty (X →ₐ[K] M) :=
    ⟨(normalClosure.algHomEquiv K X Ω).symm (Classical.arbitrary _)⟩
  have htop : normalClosure K X M = ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff.1 (isNormalClosure_normalClosure K X Ω)).2
  have hM := (NumberField.RingOfIntegers.mapAlgEquiv (k := K)
    (topEquiv : (⊤ : IntermediateField K M) ≃ₐ[K] M)).isUnramifiedIn_iff p
  rw [← hM, ← htop, normalClosure_def, isUnramifiedIn_iSup_iff]
  -- Each image of `X` is `K`-isomorphic to `X`.
  have hX (f : X →ₐ[K] M) :=
    (NumberField.RingOfIntegers.mapAlgEquiv (k := K) f.equivFieldRange).isUnramifiedIn_iff p
  exact ⟨fun h ↦ (hX (Classical.arbitrary _)).2 (h _), fun h f ↦ (hX f).1 h⟩

end NormalAmbient

/-- **Unramifiedness in the normal closure.** An ideal `p` of `𝓞 K` is unramified in an
intermediate field `E` of `M / K` exactly when it is unramified in the normal closure of `E`
in `M`. -/
theorem isUnramifiedIn_normalClosure_iff (p : Ideal (𝓞 K)) (E : IntermediateField K M) :
    Algebra.IsUnramifiedIn (𝓞 (normalClosure K E M)) p ↔ Algebra.IsUnramifiedIn (𝓞 E) p :=
  have : Nonempty (E →ₐ[K] M) := ⟨E.val⟩
  isUnramifiedIn_normalClosure_iff_of_normal p

end Ideal
