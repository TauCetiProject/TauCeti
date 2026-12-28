/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Purity.Operations
public import TauCeti.NumberTheory.WeilNumber.Induction
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Charpoly

/-!
# Frobenius weights under continuous induction

For the supplied inertia and geometric Frobenius data of
`Representation.IsPureOutside`, one can test triviality on inertia and purity of an
induced representation on one coset per Frobenius orbit. For a nonzero inducing
module and Frobenius normalizing inertia, unramifiedness requires inertia to fix
the cosets and act trivially on the corresponding copies of the module. On an orbit of
length `d`, the first return must be pure relative to `q ^ d`. If all return polynomials
have integer coefficients then so does the induced polynomial.

In the application to an unramified place of a finite extension, the orbits correspond
to places above it and the orbit lengths are the residue degrees. The results here use
group elements and subgroups, leaving those arithmetic identifications to the caller.

## References

* P. Deligne, *La conjecture de Weil. II*, (1.2.5)(i).
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  §2.5, proof of Lemma 2.10.
-/

public section

open Polynomial MulAction Subgroup QuotientGroup

namespace TauCeti.ContinuousRep

variable {Γ V κ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {H : Subgroup Γ} {I : κ → Subgroup Γ} {F : κ → Γ} {T : Set κ}

section Ring

variable {R : Type*} [CommRing R] [TopologicalSpace R] [Module R V] [ContinuousSMul R V]
  (ρ : ContinuousRep H R V)

/-- For a nonzero inducing module, inertia acts trivially on the induced representation
exactly when, at one representative of each Frobenius orbit, conjugated inertia lies in
the subgroup and acts trivially there. Frobenius must normalize inertia for this test. -/
theorem isUnramifiedOutside_ind_iff [Nontrivial V] (hH : IsOpen (H : Set Γ))
    (hF : ∀ v ∉ T, F v ∈ normalizer (I v : Set Γ)) :
    (ind H ρ).toRepresentation.IsUnramifiedOutside I T ↔
      ∀ v ∉ T, ∀ o : orbitRel.Quotient (zpowers (F v)) (Γ ⧸ H), ∀ t ∈ I v,
        o.out.out⁻¹ * t * o.out.out ∈ ρ.toRepresentation.ker.map H.subtype := by
  rw [Representation.isUnramifiedOutside_iff_le_ker, ker_ind ρ hH]
  refine forall₂_congr fun v hv ↦ ⟨fun h o t ht ↦ ?_, fun h t ht y ↦ ?_⟩
  · simpa using h ht o.out.out⁻¹
  -- Write y⁻¹H as a Frobenius translate of the chosen coset.
  obtain ⟨⟨o, j⟩, hj⟩ := (H.quotientEquivSigmaZMod (F v)).symm.surjective
    ((y⁻¹ : Γ) : Γ ⧸ H)
  let a := F v ^ (ZMod.cast j : ℤ)
  have ha : a ∈ normalizer (I v : Set Γ) := zpow_mem (hF v hv) _
  have hc : ((a * o.out.out : Γ) : Γ ⧸ H) = (y⁻¹ : Γ) := by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out]
    rw [quotientEquivSigmaZMod_symm_apply] at hj
    exact hj
  let s : H := ⟨y * (a * o.out.out), by simpa using QuotientGroup.eq.mp hc.symm⟩
  obtain ⟨r, hr, he⟩ := h o _ ((mem_normalizer_iff''.mp ha t).mp ht)
  refine ⟨s * r * s⁻¹, (MonoidHom.normal_ker _).conj_mem _ hr s, ?_⟩
  simp only [map_mul, map_inv, he, s, Subgroup.subtype_apply]
  group

/-- If the induced representation is unramified outside `T` and each first return
outside `T` has integral characteristic polynomial, so does the induced representation. -/
theorem hasIntegralCharpolyOutside_ind [H.FiniteIndex] [Module.Free R V] [Module.Finite R V]
    [Module.Free R (indV H ρ)] [Module.Finite R (indV H ρ)] (hH : IsOpen (H : Set Γ))
    (hI : (ind H ρ).toRepresentation.IsUnramifiedOutside I T)
    (h : ∀ v ∉ T, ∀ o : orbitRel.Quotient (zpowers (F v)) (Γ ⧸ H),
      (ρ ⟨o.out.out⁻¹ * F v ^ Function.minimalPeriod (F v • ·) o.out * o.out.out,
        out_conj_pow_minimalPeriod_mem H (F v) o.out⟩).charpoly ∈ lifts (algebraMap ℤ R)) :
    (ind H ρ).toRepresentation.HasIntegralCharpolyOutside I F T := by
  refine ⟨hI, fun v hv ↦ ?_⟩
  let := Fintype.ofFinite (orbitRel.Quotient (zpowers (F v)) (Γ ⧸ H))
  rw [coe_toRepresentation, charpoly_ind_apply ρ _ hH]
  refine prod_mem fun o _ ↦ ?_
  obtain ⟨p, hp⟩ := (mem_lifts _).mp (h v hv o)
  exact (mem_lifts _).mpr ⟨expand ℤ _ p, by rw [map_expand, hp]⟩

end Ring

/-- **Purity of continuous induction.** For each orbit the weight stays the same and
the residue cardinality is raised to the orbit length. This equivalence also holds
for a zero-dimensional inducing representation. -/
theorem isPureOutside_ind_iff {E : Type*} [Field E] [Algebra ℚ E] [TopologicalSpace E]
    [Module E V] [ContinuousSMul E V] [FiniteDimensional E V] [H.FiniteIndex]
    (ρ : ContinuousRep H E V) [FiniteDimensional E (indV H ρ)] (hH : IsOpen (H : Set Γ))
    {q : κ → ℕ} {w : ℤ} :
    (ind H ρ).toRepresentation.IsPureOutside I F q T w ↔
      (ind H ρ).toRepresentation.IsUnramifiedOutside I T ∧
        ∀ v ∉ T, ∀ o : orbitRel.Quotient (zpowers (F v)) (Γ ⧸ H),
          IsPure ((q v : ℝ) ^ Function.minimalPeriod (F v • ·) o.out) w
            (ρ ⟨o.out.out⁻¹ * F v ^ Function.minimalPeriod (F v • ·) o.out * o.out.out,
              out_conj_pow_minimalPeriod_mem H (F v) o.out⟩) := by
  rw [Representation.isPureOutside_iff_isPure]
  refine and_congr Iff.rfl (forall₂_congr fun v _ ↦ ?_)
  let := Fintype.ofFinite (orbitRel.Quotient (zpowers (F v)) (Γ ⧸ H))
  rw [coe_toRepresentation]
  exact isPure_iff_of_charpoly_eq_prod_expand (fun _ ↦ NeZero.ne _) (Nat.cast_nonneg _)
    (charpoly_ind_apply ρ (F v) hH)

end TauCeti.ContinuousRep
