/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Character
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration

/-!
# The weight filtration determines the restricted `sl₂`-module

Let `(h, e, f)` be a zero-inclusive `sl₂` triple in a Lie algebra `L` (`TauCeti.IsSl2TripleOrZero`)
and `M` a finite-dimensional `L`-module over an algebraically closed field of characteristic zero.
Pulling `M` back along the homomorphism `TauCeti.IsSl2TripleOrZero.toLieHom` of the triple makes it
an `sl₂`-module `M|_t`, on which the standard basis acts by `h`, `e`, `f`. This file proves that the
dimensions of the steps of the weight filtration `TauCeti.weightFiltration K h M` determine `M|_t`
up to isomorphism, and conversely: for a second triple `(h', e', f')` in `L'` and module `M'`, the
two filtrations have the same dimension in every degree exactly when some linear isomorphism
`M ≃ M'` intertwines the actions of `h`, `e`, `f` with those of `h'`, `e'`, `f'`.

The dimensions of the steps are the cumulative sums of the dimensions of the eigenspaces of `h`
(`TauCeti.finrank_weightFiltration_eq_iff_finrank_eigenspace_eq`), and these eigenspace dimensions
are the formal character of `M|_t` in the coordinate of `h`; a finite-dimensional `sl₂`-module is
determined by them (`TauCeti.nonempty_lieModuleEquiv_iff_finrank_eigenspace_eq_slFinTwo`), and
an isomorphism of the restricted modules is exactly an intertwiner of the three actions. This is how
the recognition of triples compares filtrations: two triples that are to be conjugate must have
isomorphic restrictions on every module.

## Main results

* `TauCeti.IsSl2TripleOrZero.finrank_weightFiltration_eq_iff_exists_intertwiner`: equal dimensions
  of the weight filtrations in every degree are equivalent to an intertwining linear isomorphism.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2 and the proof of Lemma 10.9.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

namespace IsSl2TripleOrZero

variable {K : Type*} [Field K] [CharZero K]
  {L L' M M' : Type*} [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  [AddCommGroup M'] [Module K M'] [LieRingModule L' M'] [LieModule K L' M'] [FiniteDimensional K M']
  {h e f : L} {h' e' f' : L'}

/-- **The weight filtration determines the restricted `sl₂`-module.** For zero-inclusive triples
`(h, e, f)` in `L` and `(h', e', f')` in `L'`, and finite-dimensional modules `M` over `L` and `M'`
over `L'` over an algebraically closed field of characteristic zero, the weight filtrations of `h`
on `M` and of `h'` on `M'` have the same dimension in every degree exactly when some linear
isomorphism `M ≃ M'` intertwines the actions of `h`, `e`, `f` with those of `h'`, `e'`, `f'`, that
is, when the restrictions of `M` and `M'` to `sl₂` along the two triples are isomorphic. -/
theorem finrank_weightFiltration_eq_iff_exists_intertwiner [IsAlgClosed K]
    (t : IsSl2TripleOrZero h e f) (t' : IsSl2TripleOrZero h' e' f') :
    (∀ i : ℤ, finrank K (weightFiltration K h M i) = finrank K (weightFiltration K h' M' i)) ↔
      ∃ φ : M ≃ₗ[K] M', ∀ m : M,
        φ ⁅h, m⁆ = ⁅h', φ m⁆ ∧ φ ⁅e, m⁆ = ⁅e', φ m⁆ ∧ φ ⁅f, m⁆ = ⁅f', φ m⁆ := by
  refine ⟨fun H ↦ ?_, fun ⟨φ, hφ⟩ i ↦
    finrank_weightFiltration_eq_of_intertwine (fun m ↦ (hφ m).1) i⟩
  -- Restrict both modules to `sl₂` along the two triples.
  let := LieRingModule.compLieHom M (t.toLieHom K)
  have := LieModule.compLieHom (R := K) M (t.toLieHom K)
  let := LieRingModule.compLieHom M' (t'.toLieHom K)
  have := LieModule.compLieHom (R := K) M' (t'.toLieHom K)
  -- On the restrictions, `E₀₀ - E₁₁` acts by `h` and `h'`.
  have hH : toEnd K (SpecialLinear.sl (Fin 2) K) M (SpecialLinear.singleSubSingle 0 1 1) =
      toEnd K L M h :=
    LinearMap.ext fun m ↦ by simp [LieRingModule.compLieHom_apply]
  have hH' : toEnd K (SpecialLinear.sl (Fin 2) K) M' (SpecialLinear.singleSubSingle 0 1 1) =
      toEnd K L' M' h' :=
    LinearMap.ext fun m ↦ by simp [LieRingModule.compLieHom_apply]
  -- Equal eigenspace dimensions of `h` and `h'` make the restrictions isomorphic.
  obtain ⟨ψ⟩ :=
    (nonempty_lieModuleEquiv_iff_finrank_eigenspace_eq_slFinTwo (M := M) (N := M')).2 fun s ↦ by
      rw [hH, hH']
      by_cases hs : ∃ z : ℤ, s = z
      · obtain ⟨z, rfl⟩ := hs
        exact finrank_weightFiltration_eq_iff_finrank_eigenspace_eq.1 H z
      · push Not at hs
        rw [t.eigenspace_toEnd_eq_bot_of_forall_ne_intCast hs,
          t'.eigenspace_toEnd_eq_bot_of_forall_ne_intCast hs, finrank_bot, finrank_bot]
  -- An isomorphism of the restrictions intertwines the images of the standard basis.
  refine ⟨ψ.toLinearEquiv, fun m ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa [LieRingModule.compLieHom_apply] using ψ.map_lie (SpecialLinear.singleSubSingle 0 1 1) m
  · simpa [LieRingModule.compLieHom_apply] using
      ψ.map_lie (SpecialLinear.single 0 1 zero_ne_one 1) m
  · simpa [LieRingModule.compLieHom_apply] using
      ψ.map_lie (SpecialLinear.single 1 0 one_ne_zero 1) m

end IsSl2TripleOrZero

end TauCeti
