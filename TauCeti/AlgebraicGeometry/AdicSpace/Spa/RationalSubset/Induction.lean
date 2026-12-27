/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Induction along inclusions of rational subsets through simple Laurent pieces

Let `A` be a Tate ring and `A⁺ ⊆ A` any subring. An inclusion `V ⊆ U` of rational subsets of
`Spa (A, A⁺)` is a finite chain of simple Laurent inclusions: each step cuts a rational subset
`R(T/s)` by one of the conditions `v(t) ≤ v(s)` or `v(s) ≤ v(t)`. Hence a transitive property
of inclusions of rational subsets which holds for all such steps holds for every inclusion.
Neither completeness of `A` nor any property of `A⁺` is used.

## Main statements

* `TauCeti.ValuationSpectrum.rationalInclusion_induction`: the reduction to simple Laurent
  inclusions.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Proposition 2.4.24.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TopologicalSpace _root_.ValuativeRel
open scoped Pointwise

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

omit [IsTopologicalRing A] in
/-- The piece `{v(u) ≤ v(s')}` of `R(T/s)`, for a unit `u`, is a simple Laurent piece. -/
private theorem inf_spaBasicOpen_inv_mul {Aplus : Subring A} {T : Finset A} {s s' : A} (u : Aˣ) :
    spaBasicOpen Aplus T s ⊓ spaBasicOpen Aplus {s} ((u⁻¹ : Aˣ) * (s' * s)) =
      spaBasicOpen Aplus T s ⊓ spaBasicOpen Aplus {(u : A)} s' := by
  ext v
  simp only [SetLike.mem_coe, Opens.mem_inf]
  refine and_congr_right fun hv ↦ ?_
  simp only [mem_spaBasicOpen_iff_vle, Finset.mem_singleton, forall_eq]
  let := (v : Spv A).toValuativeRel
  have hs : 0 <ᵥ s := not_vle.mp (mem_spaBasicOpen_iff_vle.mp hv).2
  have h0 : (u⁻¹ : Aˣ) * (s' * s) ≤ᵥ 0 ↔ s' ≤ᵥ 0 := by
    rw [Units.inv_mul_vle_iff_vle_mul, mul_zero]
    simpa only [zero_mul] using mul_vle_mul_iff_left (x := s') (y := 0) hs
  exact and_congr ((Units.vle_inv_mul_iff_mul_vle u).trans (mul_vle_mul_iff_left hs))
    (not_congr h0)

omit [IsTopologicalRing A] in
/-- On `R(T₀/(s's))` the inequality `v(ts) ≤ v(s's)` is the inequality `v(t) ≤ v(s')`. -/
private theorem mem_spaBasicOpen_singleton_mul {Aplus : Subring A} {T₀ : Finset A}
    {s s' t : A} {v : spa Aplus} (hv : v ∈ spaBasicOpen Aplus T₀ (s' * s)) :
    v ∈ spaBasicOpen Aplus {t * s} (s' * s) ↔ (v : Spv A).toValuativeRel.vle t s' := by
  have h0 := (mem_spaBasicOpen_iff_vle.mp hv).2
  rw [mem_spaBasicOpen_iff_vle]
  simp only [Finset.mem_singleton, forall_eq, and_iff_left h0]
  let := (v : Spv A).toValuativeRel
  have hs : 0 <ᵥ s := not_vle.mp fun h ↦ h0 (mul_zero s' ▸ mul_vle_mul_right h s')
  exact mul_vle_mul_iff_left hs

/-- Imposing the inequalities `v(t) ≤ v(s')`, `t ∈ S`, one at a time on the rational subset
`R(T₁/(s's))` of `U` preserves the property `Q`. -/
private theorem exists_spaBasicOpen_forall_vle {Aplus : Subring A}
    {Q : Opens (spa Aplus) → Opens (spa Aplus) → Prop}
    (trans : ∀ U ∈ spaRationalOpens Aplus, ∀ V ∈ spaRationalOpens Aplus,
      ∀ W ∈ spaRationalOpens Aplus, W ≤ V → V ≤ U → Q V U → Q W V → Q W U)
    (le : ∀ (T : Finset A) (s : A), IsOpen (Ideal.span (T : Set A) : Set A) → ∀ t : A,
      Q (spaBasicOpen Aplus T s ⊓ spaBasicOpen Aplus {t} s) (spaBasicOpen Aplus T s))
    {U : Opens (spa Aplus)} (hU : U ∈ spaRationalOpens Aplus) {T₁ : Finset A} {s s' : A}
    (hT₁ : IsOpen (Ideal.span (T₁ : Set A) : Set A))
    (h₁ : Q (spaBasicOpen Aplus T₁ (s' * s)) U) (hle₁ : spaBasicOpen Aplus T₁ (s' * s) ≤ U)
    (S : Finset A) :
    ∃ T₀ : Finset A, IsOpen (Ideal.span (T₀ : Set A) : Set A) ∧
      Q (spaBasicOpen Aplus T₀ (s' * s)) U ∧ spaBasicOpen Aplus T₀ (s' * s) ≤ U ∧
      ∀ v, v ∈ spaBasicOpen Aplus T₀ (s' * s) ↔
        v ∈ spaBasicOpen Aplus T₁ (s' * s) ∧ ∀ t ∈ S, (v : Spv A).toValuativeRel.vle t s' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨T₁, hT₁, h₁, hle₁, by simp⟩
  | insert t S _ ih =>
    obtain ⟨T₀, hT₀, hQ, hle, hmem⟩ := ih
    have hnew : spaBasicOpen Aplus (insert (t * s) T₀) (s' * s) =
        spaBasicOpen Aplus T₀ (s' * s) ⊓ spaBasicOpen Aplus {t * s} (s' * s) := by
      ext v
      simp only [SetLike.mem_coe, Opens.mem_inf, mem_spaBasicOpen_iff_vle,
        Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      tauto
    have hopen : IsOpen (Ideal.span ((insert (t * s) T₀ : Finset A) : Set A) : Set A) :=
      AddSubgroup.isOpen_mono (H₁ := (Ideal.span (T₀ : Set A)).toAddSubgroup)
        (H₂ := (Ideal.span ((insert (t * s) T₀ : Finset A) : Set A)).toAddSubgroup)
        (Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) hT₀
    have hle' : spaBasicOpen Aplus (insert (t * s) T₀) (s' * s) ≤
        spaBasicOpen Aplus T₀ (s' * s) := hnew ▸ inf_le_left
    refine ⟨_, hopen, ?_, hle'.trans hle, fun v ↦ ?_⟩
    · refine trans _ hU _ (spaBasicOpen_mem_spaRationalOpens hT₀) _
        (spaBasicOpen_mem_spaRationalOpens hopen) hle' hle hQ ?_
      rw [hnew]
      exact le T₀ (s' * s) hT₀ (t * s)
    · rw [hnew, Opens.mem_inf, Finset.forall_mem_insert]
      constructor
      · rintro ⟨hv, ht⟩
        exact ⟨((hmem v).mp hv).1, (mem_spaBasicOpen_singleton_mul hv).mp ht, ((hmem v).mp hv).2⟩
      · rintro ⟨hvW, ht, hS⟩
        have hv := (hmem v).mpr ⟨hvW, hS⟩
        exact ⟨hv, (mem_spaBasicOpen_singleton_mul hv).mpr ht⟩

/-- **Induction along inclusions of rational subsets.** Let `Q V U` be a property of inclusions
`V ≤ U` of rational subsets of `Spa (A, A⁺)`, where `A` is a Tate ring. Suppose that `Q` is
transitive, and that it holds for the two simple Laurent pieces `{v(t) ≤ v(s)}` and
`{v(s) ≤ v(t)}` of every rational subset `R(T/s)` (the second one only when it is again
rational). Then `Q V U` holds for every inclusion `V ≤ U` of rational subsets. -/
theorem rationalInclusion_induction [IsTateRing A] {Aplus : Subring A}
    {Q : Opens (spa Aplus) → Opens (spa Aplus) → Prop}
    (trans : ∀ U ∈ spaRationalOpens Aplus, ∀ V ∈ spaRationalOpens Aplus,
      ∀ W ∈ spaRationalOpens Aplus, W ≤ V → V ≤ U → Q V U → Q W V → Q W U)
    (le : ∀ (T : Finset A) (s : A), IsOpen (Ideal.span (T : Set A) : Set A) → ∀ t : A,
      Q (spaBasicOpen Aplus T s ⊓ spaBasicOpen Aplus {t} s) (spaBasicOpen Aplus T s))
    (ge : ∀ (T : Finset A) (s : A), IsOpen (Ideal.span (T : Set A) : Set A) → ∀ t : A,
      spaBasicOpen Aplus T s ⊓ spaBasicOpen Aplus {s} t ∈ spaRationalOpens Aplus →
      Q (spaBasicOpen Aplus T s ⊓ spaBasicOpen Aplus {s} t) (spaBasicOpen Aplus T s))
    {U V : Opens (spa Aplus)} (hU : U ∈ spaRationalOpens Aplus)
    (hV : V ∈ spaRationalOpens Aplus) (hVU : V ≤ U) : Q V U := by
  classical
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hU
  obtain ⟨T', s', hT', rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hV
  obtain ⟨u, hVu⟩ := exists_unit_spaBasicOpen_le (Aplus := Aplus) (s := s') hT'
  have huopen : IsOpen (Ideal.span (({(u : A)} : Finset A) : Set A) : Set A) := by
    rw [Finset.coe_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit]
    exact isOpen_univ
  set W := spaBasicOpen Aplus T s ⊓ spaBasicOpen Aplus {(u : A)} s' with hW
  have hVW : spaBasicOpen Aplus T' s' ≤ W := le_inf hVU hVu
  -- The first step: `W` is the piece `{v(s) ≤ v(u⁻¹ s' s)}` of `R(T/s)`.
  have hfirst : Q W (spaBasicOpen Aplus T s) := by
    have hmem : W ∈ spaRationalOpens Aplus :=
      inf_mem_spaRationalOpens (spaBasicOpen_mem_spaRationalOpens hT)
        (spaBasicOpen_mem_spaRationalOpens huopen)
    rw [hW, ← inf_spaBasicOpen_inv_mul u] at hmem ⊢
    exact ge T s hT _ hmem
  have h₁ : spaBasicOpen Aplus (insert s T * insert s' ({(u : A)} : Finset A)) (s' * s) = W := by
    ext v
    rw [hW, mul_comm s' s]
    simp only [SetLike.mem_coe, Opens.mem_inf, mem_spaBasicOpen, ← rationalSubset_inter,
      Set.mem_inter_iff]
  -- The other steps impose the inequalities `v(t) ≤ v(s')`, `t ∈ T'`.
  obtain ⟨T₀, -, hQ, -, hmem⟩ := exists_spaBasicOpen_forall_vle trans le hU
    (P.isOpen_span_insert_mul_insert (s₁ := s) (s₂ := s') hT huopen)
    (h₁.symm ▸ hfirst) (h₁.symm ▸ inf_le_left) T'
  have hlast : spaBasicOpen Aplus T₀ (s' * s) = spaBasicOpen Aplus T' s' := by
    ext v
    simp only [SetLike.mem_coe, hmem, h₁]
    exact ⟨fun ⟨hvW, h⟩ ↦ mem_spaBasicOpen_iff_vle.mpr
        ⟨h, (mem_spaBasicOpen_iff_vle.mp (Opens.mem_inf.mp hvW).2).2⟩,
      fun hv ↦ ⟨hVW hv, (mem_spaBasicOpen_iff_vle.mp hv).1⟩⟩
  rwa [hlast] at hQ

end TauCeti.ValuationSpectrum
