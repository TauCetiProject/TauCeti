/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FrobeniusRecognition.Finite
public import TauCeti.NumberTheory.GaloisRepresentation.Purity.Finiteness
import TauCeti.NumberTheory.Padics.Cardinality

/-!
# Faltings finiteness for semisimple p-adic representations

A family of bounded dimension, unramified outside a fixed finite set, pure of a
fixed weight and with integral geometric Frobenius polynomials has only finitely
many isomorphism classes. We give representatives in the family. It suffices to
impose purity at a single complex embedding.

The geometric Frobenius polynomials determine the traces of the inverse operators,
which are the arithmetic traces in the uniform test. Integrality bounds the number
of tuples of geometric polynomials at the test places.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §2.3, Lemma 2.3
  (Faltings).
-/

public section

open NumberField IsDedekindDomain Module

namespace TauCeti.ContinuousRep

open GaloisRep

variable {K : Type*} [Field K] [NumberField K]
  {T : Set (HeightOneSpectrum (𝓞 K))} {p : ℕ} [Fact p.Prime] {U : Type*}

local notation "Γ" => Field.absoluteGaloisGroup K
local notation "Places" => HeightOneSpectrum (𝓞 K)

/-- Finiteness up to isomorphism with a dimension bound and purity at one embedding.
Here `F` chooses arithmetic Frobenius lifts outside `T`. The two polynomial conditions
use their inverses. The residue size function `q` can be any common choice of sizes. -/
theorem exists_finite_equiv_of_isIotaPureOutside {V : U → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℚ_[p] (V t)] [∀ t, FiniteDimensional ℚ_[p] (V t)]
    [∀ t, TopologicalSpace (V t)] [∀ t, IsModuleTopology ℚ_[p] (V t)]
    (ρ : ∀ t, ContinuousRep Γ ℚ_[p] (V t)) {S : Set U}
    (hT : T.Finite) {F : Places → Γ} (hF : ∀ v ∉ T, F v ∈ frobeniusSet {v})
    {I : Places → Subgroup Γ} {q : Places → ℕ} {ι : ℚ_[p] →+* ℂ} {w : ℝ}
    (n : ℕ) (hd : ∀ t ∈ S, finrank ℚ_[p] (V t) ≤ n)
    (hu : ∀ t ∈ S, (ρ t).IsUnramifiedOutside T)
    (hp : ∀ t ∈ S, (ρ t).toRepresentation.IsIotaPureOutside ι I (fun v ↦ (F v)⁻¹) q T w)
    (hi : ∀ t ∈ S, (ρ t).toRepresentation.HasIntegralCharpolyOutside I (fun v ↦ (F v)⁻¹) T)
    (hss : ∀ t ∈ S, (ρ t).toRepresentation.IsSemisimpleRepresentation) :
    ∃ B ⊆ S, B.Finite ∧ ∀ t ∈ S, ∃ s ∈ B,
      Nonempty ((ρ s).toRepresentation.Equiv (ρ t).toRepresentation) := by
  obtain ⟨s, hs, htest⟩ := exists_finset_nonempty_equiv_iff hT p n
  obtain ⟨B, hB, hBf, cover⟩ :=
    Representation.exists_finite_character_inv_eq_of_isIotaPureOutside
      (fun t ↦ (ρ t).toRepresentation) s (fun _ hv ↦ hs hv) n hd hp hi
  refine ⟨B, hB, hBf, fun t ht ↦ ?_⟩
  obtain ⟨a, ha, heq⟩ := cover t ht
  have ha' := hB ha
  refine ⟨a, ha, (htest (ρ a) (ρ t) (hu a ha') (hu t ht) (hd a ha') (hd t ht)
    (hss a ha') (hss t ht)).mpr ?_⟩
  intro v hv
  have hf := hF v (hs hv)
  exact ⟨F v, hf, F v, hf, by simpa only [inv_inv] using heq v hv⟩

/-- **Faltings finiteness.** A semisimple family unramified outside `T`, of bounded
dimension, pure of fixed integral weight and with integral geometric Frobenius
polynomials outside `T`, has finitely many representatives up to isomorphism.
The set `T` can include the places above `p`. -/
theorem exists_finite_equiv_of_isPureOutside {V : U → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℚ_[p] (V t)] [∀ t, FiniteDimensional ℚ_[p] (V t)]
    [∀ t, TopologicalSpace (V t)] [∀ t, IsModuleTopology ℚ_[p] (V t)]
    (ρ : ∀ t, ContinuousRep Γ ℚ_[p] (V t)) {S : Set U}
    (hT : T.Finite) {F : Places → Γ} (hF : ∀ v ∉ T, F v ∈ frobeniusSet {v})
    {I : Places → Subgroup Γ} {q : Places → ℕ} {w : ℤ}
    (n : ℕ) (hd : ∀ t ∈ S, finrank ℚ_[p] (V t) ≤ n)
    (hu : ∀ t ∈ S, (ρ t).IsUnramifiedOutside T)
    (hp : ∀ t ∈ S, (ρ t).toRepresentation.IsPureOutside I (fun v ↦ (F v)⁻¹) q T w)
    (hi : ∀ t ∈ S, (ρ t).toRepresentation.HasIntegralCharpolyOutside I (fun v ↦ (F v)⁻¹) T)
    (hss : ∀ t ∈ S, (ρ t).toRepresentation.IsSemisimpleRepresentation) :
    ∃ B ⊆ S, B.Finite ∧ ∀ t ∈ S, ∃ s ∈ B,
      Nonempty ((ρ s).toRepresentation.Equiv (ρ t).toRepresentation) := by
  obtain ⟨e, _⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap p
    (AlgebraicClosure ℚ_[p]) (algebraMap ℚ ℂ)
  let ι := e.toRingHom.comp (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))
  exact exists_finite_equiv_of_isIotaPureOutside ρ hT hF n hd hu
    (fun t ht ↦ (hp t ht).isIotaPureOutside ι) hi hss

end TauCeti.ContinuousRep
