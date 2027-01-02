/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactQuotient.Mahler
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Mahler
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compactness of adelic quotients from semi-invariant polynomials

Let `G` be a linearly reductive group over a number field `K`, for instance a reductive group, with
a closed immersion `G → GLₙ`. A polynomial `f` on `Kⁿ` is semi-invariant under `G` if
`f(g v) = χ(g) f(v)` for a rational character `χ` of `G`. Suppose that for every nonzero `ξ ∈ Kⁿ`
there is a semi-invariant polynomial `f` without constant term such that `f(ξ) ≠ 0`. This file
proves that `G(K)\G(𝔸_K)¹` is then compact
(`TauCeti.AdelicPoints.compactSpace_normOne_quotient_of_aeval`).

For the proof, let `y ∈ G(𝔸_K)¹` and `ξ ≠ 0`. Then `f(y⁻¹ ξ) = χ(y)⁻¹ f(ξ)` is an idele of norm `1`,
by the definition of `G(𝔸_K)¹` and the product formula. So `y⁻¹ ξ` is not small, and Mahler's
criterion applies.

If `G` is connected reductive and every split torus of `G` is central, then the hypothesis follows
from the theorem of Kempf on rational one-parameter subgroups. That implication is not proved here.
For the orthogonal group of an anisotropic quadratic form `q` one can take `f = q`, and for the
group of units of a division algebra `D`, acting on `D` by left multiplication, one can take for `f`
the norm form of `D`.

## Main results

* `TauCeti.AdelicPoints.exists_isCompact_subset_range_diagonal_mul_of_aeval`: a subset `S` of
  `G(𝔸_K)` on which the characters of the polynomials have norm `1` lies in `G(K) C` for a compact
  set `C`.
* `TauCeti.AdelicPoints.compactSpace_normOne_quotient_of_aeval`: compactness of `G(𝔸_K)¹ / G(K)`.
* `TauCeti.AdelicPoints.compactSpace_quotient_range_diagonal_of_aeval`: compactness of
  `G(𝔸_K) / G(K)` if the polynomials are invariant, as they are if `G` has no nontrivial rational
  character.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.8, p. 22.
* G. D. Mostow and T. Tamagawa, *On the compactness of arithmetically defined homogeneous spaces*,
  Ann. of Math. 76 (1962), 446–463.
* R. Godement, *Domaines fondamentaux des groupes arithmétiques*, Séminaire Bourbaki 257 (1963).
* G. R. Kempf, *Instability in invariant theory*, Ann. of Math. 108 (1978), 299–316.
-/

public section

open IsDedekindDomain Matrix MvPolynomial NumberField Set Topology TauCeti.PointTopology
open scoped NNReal NumberField.AdeleRing Pointwise

namespace TauCeti.AdelicPoints

open GeneralLinear GlobalNumberFields

universe u v

variable {K : Type u} [Field K] [NumberField K] {H : Type v} [CommRing H] [HopfAlgebra K H]
  {e : ClosedImmersion K H} (hH : Coalgebra.IsLinearlyReductive.{u, v, u} K H)

include hH

/-- **Compactness from semi-invariant polynomials.** Let `G` be a linearly reductive group over a
number field `K`, with a closed immersion into `GLₙ`, and let `S` be a subset of `G(𝔸_K)`. Suppose
that every nonzero `ξ ∈ Kⁿ` has `f(ξ) ≠ 0` for a polynomial `f` without constant term and a rational
character `χ` of `G` such that `f(y η) = χ(y) f(η)` for `y ∈ G(𝔸_K)` and `η ∈ Kⁿ`, and `|χ(y)| = 1`
for `y ∈ S`. Then `S ⊆ G(K) C` for a compact subset `C` of `G(𝔸_K)`. -/
theorem exists_isCompact_subset_range_diagonal_mul_of_aeval {S : Set (AdelicPoints (𝓞 K) K H)}
    (he : ∀ ξ : Fin e.dim → K, ξ ≠ 0 → ∃ (f : MvPolynomial (Fin e.dim) K) (χ : GroupLike K H),
      constantCoeff f = 0 ∧ eval ξ f ≠ 0 ∧ (∀ y ∈ S, ideleNorm (χ.characterValue 𝔸[K] y) = 1) ∧
        ∀ (y : AdelicPoints (𝓞 K) K H) (η : Fin e.dim → K),
          aeval ((e.onPoints 𝔸[K] y : Matrix (Fin e.dim) (Fin e.dim) 𝔸[K]) *ᵥ
            (algebraMap K 𝔸[K] ∘ η)) f =
              χ.characterValue 𝔸[K] y * algebraMap K 𝔸[K] (eval η f)) :
    ∃ C : Set (AdelicPoints (𝓞 K) K H), IsCompact C ∧
      S ⊆ ((diagonal (𝓞 K) K H).range : Set (AdelicPoints (𝓞 K) K H)) * C := by
  have h := GeneralLinearGroup.exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero_of_aeval
    (S := e.onPoints 𝔸[K] '' (S ∪ S⁻¹))
    (P := {f | constantCoeff f = 0 ∧ ∃ χ : GroupLike K H,
      (∀ y ∈ S, ideleNorm (χ.characterValue 𝔸[K] y) = 1) ∧
      ∀ (y : AdelicPoints (𝓞 K) K H) (η : Fin e.dim → K),
        aeval ((e.onPoints 𝔸[K] y : Matrix (Fin e.dim) (Fin e.dim) 𝔸[K]) *ᵥ
          (algebraMap K 𝔸[K] ∘ η)) f =
            χ.characterValue 𝔸[K] y * algebraMap K 𝔸[K] (eval η f)})
    one_pos (fun f hf ↦ hf.1) ?_ ?_
  · -- neither `y` nor `y⁻¹` has small vectors, so `|det y⁻¹|` is bounded above
    obtain ⟨U, hU, h0⟩ := h
    rw [forall_mem_image] at h0
    obtain ⟨R, hR⟩ :=
      GeneralLinearGroup.exists_ideleNorm_det_le_of_forall_inv_mulVec_mem_eq_zero hU
    refine (exists_isCompact_subset_range_diagonal_mul_iff e hH).2
      ⟨⟨(max R 1)⁻¹, by positivity, fun y hy ↦ ?_⟩, U, hU, fun y hy ↦ h0 (.inl hy)⟩
    have hy' := hR _ (h0 (.inr (Set.inv_mem_inv.2 hy)))
    rw [map_inv, map_inv, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv] at hy'
    exact inv_le_of_inv_le₀ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _)))
      (hy'.trans (le_max_left _ _))
  · rintro f ⟨-, χ, hχ1, hχ⟩ _ ⟨y, hy, rfl⟩ ξ hξ
    have hy1 : ideleNorm (χ.characterValue 𝔸[K] y) = 1 := hy.elim (hχ1 y) fun hy ↦ by
      simpa using hχ1 _ (Set.mem_inv.1 hy)
    -- `f(y⁻¹ ξ) = χ(y⁻¹) f(ξ)` is an idele of norm one
    refine ⟨χ.characterValue 𝔸[K] y⁻¹ * IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 _ hξ), ?_, ?_⟩
    · rw [map_mul, map_inv, map_inv, hy1, ideleNorm_unitEmbedding]
      simp
    · rw [← map_inv, hχ, Units.val_mul, IdeleGroup.val_unitEmbedding_apply, Units.val_mk0]
  · intro ξ hξ
    obtain ⟨f, χ, hf0, hfξ, hχ⟩ := he ξ hξ
    exact ⟨f, ⟨hf0, χ, hχ⟩, hfξ⟩

/-- **Compactness of `G(𝔸_K) / G(K)`.** Let `G` be a linearly reductive group over a number field
`K`, with a closed immersion into `GLₙ`. Suppose that every nonzero `ξ ∈ Kⁿ` has `f(ξ) ≠ 0` for a
`G`-invariant polynomial `f` without constant term. Then the space `G(𝔸_K) / G(K)` of left cosets is
compact. If `G` has no nontrivial rational character, then every semi-invariant polynomial is
invariant. -/
theorem compactSpace_quotient_range_diagonal_of_aeval
    (he : ∀ ξ : Fin e.dim → K, ξ ≠ 0 → ∃ f : MvPolynomial (Fin e.dim) K,
      constantCoeff f = 0 ∧ eval ξ f ≠ 0 ∧ ∀ (y : AdelicPoints (𝓞 K) K H) (η : Fin e.dim → K),
        aeval ((e.onPoints 𝔸[K] y : Matrix (Fin e.dim) (Fin e.dim) 𝔸[K]) *ᵥ
          (algebraMap K 𝔸[K] ∘ η)) f = algebraMap K 𝔸[K] (eval η f)) :
    CompactSpace (AdelicPoints (𝓞 K) K H ⧸ (diagonal (𝓞 K) K H).range) := by
  obtain ⟨C, hC, h⟩ := exists_isCompact_subset_range_diagonal_mul_of_aeval (e := e) (S := univ) hH
    fun ξ hξ ↦ by
      obtain ⟨f, hf0, hfξ, hf⟩ := he ξ hξ
      exact ⟨f, 1, hf0, hfξ, by simp, fun y η ↦ by simpa using hf y η⟩
  exact QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hC (univ_subset_iff.1 h)

section NormOne

variable
  (he : ∀ ξ : Fin e.dim → K, ξ ≠ 0 → ∃ (f : MvPolynomial (Fin e.dim) K) (χ : GroupLike K H),
    constantCoeff f = 0 ∧ eval ξ f ≠ 0 ∧ ∀ (y : AdelicPoints (𝓞 K) K H) (η : Fin e.dim → K),
      aeval ((e.onPoints 𝔸[K] y : Matrix (Fin e.dim) (Fin e.dim) 𝔸[K]) *ᵥ
        (algebraMap K 𝔸[K] ∘ η)) f =
          χ.characterValue 𝔸[K] y * algebraMap K 𝔸[K] (eval η f))

include he

/-- Let `G` be a linearly reductive group over a number field `K`, with a closed immersion into
`GLₙ`. Suppose that every nonzero `ξ ∈ Kⁿ` has `f(ξ) ≠ 0` for a semi-invariant polynomial `f`
without constant term. Then `G(𝔸_K)¹ ⊆ G(K) C` for a compact subset `C` of `G(𝔸_K)`. -/
theorem exists_isCompact_normOne_subset_range_diagonal_mul_of_aeval :
    ∃ C : Set (AdelicPoints (𝓞 K) K H), IsCompact C ∧
      (normOne K H : Set (AdelicPoints (𝓞 K) K H)) ⊆
        ((diagonal (𝓞 K) K H).range : Set (AdelicPoints (𝓞 K) K H)) * C := by
  refine exists_isCompact_subset_range_diagonal_mul_of_aeval (e := e) hH fun ξ hξ ↦ ?_
  obtain ⟨f, χ, hf0, hfξ, hχ⟩ := he ξ hξ
  exact ⟨f, χ, hf0, hfξ, fun y hy ↦ mem_normOne_iff.1 hy χ, hχ⟩

/-- **Compactness of `G(𝔸_K)¹ / G(K)`.** Let `G` be a linearly reductive group over a number field
`K`, with a closed immersion into `GLₙ`. Suppose that every nonzero `ξ ∈ Kⁿ` has `f(ξ) ≠ 0` for a
semi-invariant polynomial `f` without constant term. Then the space `G(𝔸_K)¹ / G(K)` of left cosets
is compact. -/
theorem compactSpace_normOne_quotient_of_aeval :
    CompactSpace (normOne K H ⧸ rationalSubgroupOfNormOne K H) := by
  obtain ⟨C, hC, h⟩ := exists_isCompact_normOne_subset_range_diagonal_mul_of_aeval hH he
  exact Subgroup.compactSpace_quotient_subgroupOf_of_subset_mul (range_diagonal_le_normOne K H)
    (isClosed_normOne K H) hC h

end NormOne

end TauCeti.AdelicPoints
