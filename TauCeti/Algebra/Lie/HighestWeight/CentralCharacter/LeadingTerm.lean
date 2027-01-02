/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.HarishChandra
public import TauCeti.Algebra.Lie.Killing.CartanRestriction
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Basic
-- Non-public: the symmetrization of an abelian Lie algebra is the identification `S(H) ≃ U(H)`,
-- used only inside the proofs.
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Product

/-!
# The leading term of the Harish-Chandra projection

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, `H` a splitting Cartan subalgebra and `b` a base of its root system, so that
`L = n⁻ ⊕ H ⊕ n⁺`. This file shows that the Cartan projection
`TauCeti.cartanProjection b : U(L) → U(H)` is compatible with the PBW filtrations, and computes
its leading term.

* **Filtration.** If `u` has PBW degree at most `n`, so does its Cartan projection
  (`TauCeti.cartanProjection_mem_pbwFiltration`).
* **Leading term.** On a word `ι x₁ ⋯ ι xₙ` the Cartan projection is
  `ι (π x₁) ⋯ ι (π xₙ)` up to PBW degree strictly less than `n`, where
  `π = TauCeti.killingCartanProjection H` is the projection of `L` onto `H` along the root spaces
  (`TauCeti.cartanProjection_prod_map_ι_sub_mem_pbwFiltrationPrevious`).

Both are cases of the results on `TauCeti.UniversalEnvelopingAlgebra.parabolicProjection`, for the
decomposition `L = n⁻ ⊕ 𝔟`: there the linear map `L → H` which gives the leading term is `π`
(`TauCeti.parabolicSymbolMap_borelCartanProjection`).

Read in `S(H)` through `U(H) ≃ S(H)`, the PBW filtration of `U(H)` is the degree filtration of
`S(H)`. On the centre this gives the two facts about the Harish-Chandra projection
`TauCeti.hcProjection b` that the degree induction proving the Harish-Chandra isomorphism needs:
it preserves degrees (`TauCeti.hcProjection_mem_wordFiltration`), and on the symmetrization of a
homogeneous Lie invariant `p` of degree `n` it agrees with the Chevalley restriction
`TauCeti.lieCartanRestriction H p` up to degree strictly less than `n`
(`TauCeti.hcProjection_sub_lieCartanRestriction_mem_wordFiltrationPrevious`).

## Main results

* `TauCeti.parabolicSymbolMap_borelCartanProjection`: the projection `π` is the symbol map of the
  decomposition `L = n⁻ ⊕ 𝔟`.
* `TauCeti.cartanProjection_mem_pbwFiltration`: the Cartan projection preserves PBW degree.
* `TauCeti.cartanProjection_prod_map_ι_sub_mem_pbwFiltrationPrevious`: its leading term on words.
* `TauCeti.cartanProjection_pbwHomogeneousSymmetrization_sub_mem_pbwFiltrationPrevious`: its
  leading term on symmetrizations is the Chevalley restriction.
* `TauCeti.hcProjection_mem_wordFiltration`, `TauCeti.hcProjection_mem_wordFiltrationPrevious` and
  `TauCeti.hcProjection_sub_lieCartanRestriction_mem_wordFiltrationPrevious`: the same for the
  Harish-Chandra projection, in `S(H)`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.3.
-/

public section

namespace TauCeti

open LieAlgebra

universe u v

section Filtration

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

local notation "U" => _root_.UniversalEnvelopingAlgebra K

variable (b : (IsKilling.rootSystem H).Base)

/-- The linear map `L → H` which is the projection along `n⁺` on the Borel subalgebra and vanishes
on `n⁻` is the Killing-orthogonal projection. -/
theorem parabolicSymbolMap_borelCartanProjection :
    UniversalEnvelopingAlgebra.parabolicSymbolMap (isCompl_negativeNilradical_borelSubalgebra H b)
      (borelCartanProjection b) = killingCartanProjection H := by
  ext1 x
  obtain ⟨f, hf, y, hy, rfl⟩ := exists_mem_negativeNilradical_add_mem_borelSubalgebra H b x
  have h := UniversalEnvelopingAlgebra.parabolicSymbolMap_coe
    (isCompl_negativeNilradical_borelSubalgebra H b) (borelCartanProjection b) ⟨y, hy⟩
  rw [borelCartanProjection_apply] at h
  rw [map_add, map_add, UniversalEnvelopingAlgebra.parabolicSymbolMap_of_mem _ _ hf, h,
    killingCartanProjection_eq_zero_of_mem_negativeNilradical b hf]

/-! ### The PBW filtration -/

/-- **The Cartan projection preserves PBW degree**: if `u` is a combination of words of at most
`n` generators in `U(L)`, then `cartanProjection b u` is one in `U(H)`. -/
theorem cartanProjection_mem_pbwFiltration {n : ℕ} {u : U L}
    (hu : u ∈ UniversalEnvelopingAlgebra.pbwFiltration K L n) :
    cartanProjection b u ∈ UniversalEnvelopingAlgebra.pbwFiltration K H n := by
  rw [cartanProjection_def]
  exact UniversalEnvelopingAlgebra.parabolicProjection_mem_pbwFiltration _ _ hu

/-- **The Cartan projection preserves a strict PBW degree bound**: the companion of
`TauCeti.cartanProjection_mem_pbwFiltration` for the step preceding degree `n`. -/
theorem cartanProjection_mem_pbwFiltrationPrevious {n : ℕ} {u : U L}
    (hu : u ∈ UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n) :
    cartanProjection b u ∈ UniversalEnvelopingAlgebra.pbwFiltrationPrevious K H n := by
  rw [cartanProjection_def]
  exact UniversalEnvelopingAlgebra.parabolicProjection_mem_pbwFiltrationPrevious _ _ hu

/-- **The leading term of the Cartan projection on a word**: the Cartan projection of
`ι x₁ ⋯ ι xₙ` is `ι (π x₁) ⋯ ι (π xₙ)` up to PBW degree strictly less than `n`, where `π` is the
Killing-orthogonal projection `TauCeti.killingCartanProjection H` of `L` onto `H`. -/
theorem cartanProjection_prod_map_ι_sub_mem_pbwFiltrationPrevious (l : List L) :
    cartanProjection b (l.map (_root_.UniversalEnvelopingAlgebra.ι K)).prod -
        (l.map fun x ↦ _root_.UniversalEnvelopingAlgebra.ι K (killingCartanProjection H x)).prod ∈
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious K H l.length := by
  rw [cartanProjection_def, ← parabolicSymbolMap_borelCartanProjection b]
  apply UniversalEnvelopingAlgebra.parabolicProjection_prod_map_ι_sub_mem_pbwFiltrationPrevious

/-- **The Harish-Chandra projection preserves degree**: a central element of PBW degree at most
`n` has Harish-Chandra projection of degree at most `n` in `S(H)`. -/
theorem hcProjection_mem_wordFiltration {n : ℕ} {z : Subalgebra.center K (U L)}
    (hz : (z : U L) ∈ UniversalEnvelopingAlgebra.pbwFiltration K L n) :
    hcProjection b z ∈ Algebra.wordFiltration (SymmetricAlgebra.ι K H) n := by
  rw [hcProjection_apply,
    UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_mem_wordFiltration_iff]
  exact cartanProjection_mem_pbwFiltration b hz

/-- A central element of PBW degree below `n` has Harish-Chandra projection of degree below `n`
in `S(H)`. -/
theorem hcProjection_mem_wordFiltrationPrevious {n : ℕ} {z : Subalgebra.center K (U L)}
    (hz : (z : U L) ∈ UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n) :
    hcProjection b z ∈ Algebra.wordFiltrationPrevious (SymmetricAlgebra.ι K H) n := by
  rw [hcProjection_apply,
    UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_mem_wordFiltrationPrevious_iff]
  exact cartanProjection_mem_pbwFiltrationPrevious b hz

end Filtration

/-! ### Symmetrizations -/

section Symmetrization

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

local notation "U" => _root_.UniversalEnvelopingAlgebra K

/-- **The leading term of the Cartan projection on a symmetrization is the Chevalley
restriction**: for `p` homogeneous of degree `n` in `S(L)`, the Cartan projection of its PBW
symmetrization agrees with the restriction `TauCeti.lieCartanRestriction H p`, read in
`U(H) = S(H)`, up to PBW degree strictly less than `n`. -/
theorem cartanProjection_pbwHomogeneousSymmetrization_sub_mem_pbwFiltrationPrevious {n : ℕ}
    (hn : IsUnit (n.factorial : K)) (p : SymmetricAlgebra.homogeneousSubmodule K L n) :
    cartanProjection b (UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization K L n hn p) -
        UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K H (lieCartanRestriction H p) ∈
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious K H n := by
  have h := open _root_.TauCeti.UniversalEnvelopingAlgebra in
    parabolicProjection_pbwSymmetrizationMap_sub_mem_pbwFiltrationPrevious
    (isCompl_negativeNilradical_borelSubalgebra H b) (borelCartanProjection b)
    (Algebra.range_pow_le_wordFiltration _ _ p.property)
  have hres : SymmetricAlgebra.map K (killingCartanProjection H) = lieCartanRestriction H :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by simp)
  rwa [UniversalEnvelopingAlgebra.pbwSymmetrizationMap_of_mem K L p.property,
    UniversalEnvelopingAlgebra.pbwSymmetrizationMap_apply_of_isLieAbelian,
    parabolicSymbolMap_borelCartanProjection, hres, ← cartanProjection_def] at h

/-- **The leading term of the Harish-Chandra projection is the Chevalley restriction**: if the
central element `z` is the PBW symmetrization of `p`, homogeneous of degree `n` (such a `p` is a
Lie invariant, by `TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_mem_center_iff`),
then `hcProjection b z` agrees with the restriction `TauCeti.lieCartanRestriction H p` up to degree
strictly less than `n` in `S(H)`. -/
theorem hcProjection_sub_lieCartanRestriction_mem_wordFiltrationPrevious {n : ℕ}
    (hn : IsUnit (n.factorial : K)) (p : SymmetricAlgebra.homogeneousSubmodule K L n)
    {z : Subalgebra.center K (U L)}
    (hz : (z : U L) = UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization K L n hn p) :
    hcProjection b z - lieCartanRestriction H p ∈
      Algebra.wordFiltrationPrevious (SymmetricAlgebra.ι K H) n := by
  rw [hcProjection_apply, hz, ← AlgEquiv.symm_apply_apply
      (UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K H) (lieCartanRestriction H p),
    ← map_sub, UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_mem_wordFiltrationPrevious_iff]
  exact cartanProjection_pbwHomogeneousSymmetrization_sub_mem_pbwFiltrationPrevious b hn p

end Symmetrization

end TauCeti
