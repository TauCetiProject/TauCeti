/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic

import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# CM types over an imaginary quadratic field

For an imaginary quadratic field `K₀`, a commutative `K₀`-algebra `E`, and a complex embedding
`σ : E →+* ℂ`, this file constructs a CM type `Φ` of `E` containing `σ` whose other embeddings all
restrict to `star (σ|_{K₀})` on `K₀`, by taking the CM type induced from `{star (σ|_{K₀})}` on `K₀`
and flipping the single pair `{σ, star σ}` (`TauCeti.CMType.flipPair`).

## Main results

* `TauCeti.CMType.exists_mem_and_forall_ne_comp_eq_star`: existence of a CM type containing `σ`
  whose other embeddings restrict to `star (σ|_{K₀})` on `K₀`.

## References

* Adapted from `New.Variety.exists_cmBase_restrict_ne` in
  `Lib/Shimura/IntegralModel/PELDataExistence.lean` in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField

namespace TauCeti.CMType

variable {K₀ E : Type*} [Field K₀] [CharZero K₀] [IsTotallyComplex K₀] [CommRing E] [Algebra K₀ E]

/-- **A CM type with prescribed base embedding and opposite restriction to `K₀`.** Let `K₀`
be an imaginary quadratic field, `E` a commutative `K₀`-algebra, and `σ : E →+* ℂ`. There is a CM
type `Φ` of `E` containing `σ` such that every other embedding `φ ∈ Φ` restricts to
`star (σ|_{K₀})` on `K₀`, and in particular differs from `σ` on `K₀`. -/
theorem exists_mem_and_forall_ne_comp_eq_star (hK₀ : Module.finrank ℚ K₀ = 2)
    (σ : E →+* ℂ) :
    ∃ (Φ : CMType E) (hσ : σ ∈ Φ),
      ∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
        (φ : E →+* ℂ).comp (algebraMap K₀ E) = star (σ.comp (algebraMap K₀ E)) := by
  classical
  have : FiniteDimensional ℚ K₀ := .of_finrank_pos (by omega)
  have : NumberField K₀ := {}
  let ι : K₀ →+* E := algebraMap K₀ E
  let σ₀ : K₀ →+* ℂ := σ.comp ι
  have hσ₀_ne : star σ₀ ≠ σ₀ :=
    nonempty_iff.mp (nonempty_iff_isTotallyComplex.mpr inferInstance) σ₀
  let Φ₀ : CMType K₀ := ofPair (star σ₀) (by simpa using hσ₀_ne.symm)
    (ComplexEmbedding.eq_or_eq_star_of_finrank_eq_two hK₀ (star σ₀))
  let Φ' : CMType E := Φ₀.induced ι
  have hstar : star σ ∈ Φ' := by
    simp only [Φ', Φ₀, mem_induced, mem_ofPair]
    exact (RingHom.star_comp_right σ ι).symm
  have hσ : σ ∈ Φ'.flipPair σ := by
    rwa [mem_flipPair_self, ← star_mem_iff]
  refine ⟨Φ'.flipPair σ, hσ, fun ⟨φ, hφ⟩ hne ↦ ?_⟩
  have hφσ : φ ≠ σ := fun h ↦ hne (Subtype.ext h)
  have hφ_mem : φ ∈ Φ' := by
    rcases eq_or_ne φ (star σ) with rfl | h
    · exact hstar
    · exact (mem_flipPair_of_ne hφσ h).mp hφ
  simpa [Φ', Φ₀, σ₀] using hφ_mem

end TauCeti.CMType
