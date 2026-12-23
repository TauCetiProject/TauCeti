/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Exact Hodge–Tate jumps from occurrence and a cardinality bound

If every weight in a list of distinct weights occurs among the Hodge–Tate jumps, a bound on the
total number of jumps by the length of the list identifies the multiset of jumps. For a
finite-dimensional representation, its rank supplies the bound.

Adapted from the closing argument of `New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding`,
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField

namespace TauCeti.GaloisRep

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω]
  {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
  {ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V} {A : ValuationSubring Ω}
  {ι : ℂ ≃+* PadicAlgCl ℓ} {J : (K →+* ℂ) → Multiset ℤ}

/-- If every listed jump occurs, the lists have no repeated entries, and the total number of
actual jumps is bounded by the size of the corresponding list, then the jumps agree exactly. -/
theorem JumpsRelAt.hasJumpsAt_of_nodup_of_card_le
    (h : JumpsRelAt K ρ A ι OccursIn J) (hn : ∀ σ, (J σ).Nodup)
    (hcard : ∀ (L : PadicPlaceEmbedding ℓ A) (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ),
      ∃ M : Multiset ℤ, M.card ≤ (J (L.complexEmbedding K ι g)).card ∧
        PadicComplex.HasHodgeTateJumps (L.toGal K) (decompRep K ρ A)
          ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) M) :
    HasJumpsAt K ρ A ι J := by
  refine hasJumpsAt_iff.2 fun L g ↦ ?_
  obtain ⟨M, hMcard, hM⟩ := hcard L g
  have hle : J (L.complexEmbedding K ι g) ≤ M := by
    apply (Multiset.le_iff_subset (hn _)).2
    intro z hz
    have hz' := jumpsRelAt_iff.1 h L g z (Multiset.count_ne_zero.mpr hz)
    rw [(PadicComplex.hasHodgeTateJumps_iff _ _ _ _).1 hM z] at hz'
    exact Multiset.count_ne_zero.mp hz'
  rw [Multiset.eq_of_le_of_card_le hle hMcard]
  exact hM

/-- A list of distinct weights of length the rank of the representation is the full list of
jumps if every weight in it occurs. -/
theorem JumpsRelAt.hasJumpsAt_of_nodup_of_card_eq_finrank [NumberField K]
    [Module.Finite (PadicAlgCl ℓ) V] (h : JumpsRelAt K ρ A ι OccursIn J)
    (hn : ∀ σ, (J σ).Nodup) (hc : ∀ σ, (J σ).card = Module.finrank (PadicAlgCl ℓ) V) :
    HasJumpsAt K ρ A ι J := by
  refine h.hasJumpsAt_of_nodup_of_card_le hn fun L g ↦ ?_
  let γ := (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (g : PadicAlgCl ℓ →+* PadicAlgCl ℓ)
  let b := Module.finBasis (PadicAlgCl ℓ) V
  let bγ := Module.Basis.ofEquivFun (b.semilinearMapEquivFun ℂ_[ℓ] γ)
  let _ : Module.Finite ℂ_[ℓ] (V →ₛₗ[γ] ℂ_[ℓ]) := Module.Finite.of_basis bγ
  have hj : Set.range (L.toGal K) ∈ 𝓝 1 :=
    (L.isOpenEmbedding_toGal K).isOpen_range.mem_nhds ⟨1, map_one _⟩
  obtain ⟨M, hM⟩ := PadicComplex.exists_hasHodgeTateJumps (ρ := decompRep K ρ A) (γ := γ) hj
  refine ⟨M, ?_, hM⟩
  have hsum := PadicComplex.sum_hodgeTateJump_le_finrank (ρ := decompRep K ρ A) (γ := γ) hj
    M.toFinset
  simp_rw [(PadicComplex.hasHodgeTateJumps_iff _ _ _ _).1 hM] at hsum
  rw [Multiset.toFinset_sum_count_eq, Module.finrank_eq_card_basis bγ, Fintype.card_fin] at hsum
  rwa [hc]

end TauCeti.GaloisRep
