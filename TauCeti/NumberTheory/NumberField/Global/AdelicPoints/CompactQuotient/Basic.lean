/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.InvariantTheory
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Injective
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compact quotients of adelic points

Let `G` be an affine group over a number field `K`. This file collects general facts about compact
subsets and quotients of `G(𝔸_K)` modulo `G(K)`.

The main one is that, for a linearly reductive closed subgroup `G'` of an affine algebraic group
`G`, the map `G'(K)\G'(𝔸_K) → G(K)\G(𝔸_K)` is proper: if `C` is a compact subset of `G(𝔸_K)`, then
there is a compact subset `C'` of `G'(𝔸_K)` with `G'(𝔸_K) ∩ G(K) C ⊆ G'(K) C'`
(`TauCeti.AdelicPoints.exists_isCompact_preimage_range_diagonal_mul_subset`). This fails for other
subgroups, for instance for a Borel subgroup of `SL₂`. The proof uses the algebra `B` of the
functions on `G` that are invariant under right translation by `G'`. It is finitely generated, and
two rational points of `G` with the same values at the elements of `B` lie in the same left coset of
`G'(K)`. If `γ y ∈ C` with `γ ∈ G(K)` and `y ∈ G'(𝔸_K)`, then `b(γ) = b(γ y)` lies in `K` and in the
compact set `b(C)`, so it takes finitely many values for every `b ∈ B`. Hence `γ` lies in finitely
many cosets `γᵢ G'(K)`, and `G'(K) y` meets the compact set `⋃ᵢ γᵢ⁻¹ C`.

## Main results

* `TauCeti.AdelicPoints.exists_isCompact_preimage_range_diagonal_mul_subset`: properness of
  `G'(K)\G'(𝔸_K) → G(K)\G(𝔸_K)` for a linearly reductive closed subgroup `G'` of `G`.
* `TauCeti.AdelicPoints.compactSpace_normOne_quotient_of_subset`: the space `G(𝔸_K)¹ / G(K)` is
  compact if `G(𝔸_K)¹ ⊆ G(K) C` for a compact subset `C` of `G(𝔸_K)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, for the use of closed orbits of reductive subgroups.
-/

public section

open NumberField Set TauCeti.PointTopology WithConv
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.AdelicPoints

section

variable {K H : Type*} [Field K] [NumberField K] [Semiring H] [HopfAlgebra K H]

/-- If `G(𝔸_K)¹ ⊆ G(K) C` for a compact set `C`, then the space `G(𝔸_K)¹ / G(K)` of left cosets is
compact. -/
theorem compactSpace_normOne_quotient_of_subset {C : Set (AdelicPoints (𝓞 K) K H)}
    (hC : IsCompact C) (h : (normOne K H : Set (AdelicPoints (𝓞 K) K H)) ⊆
      ((diagonal (𝓞 K) K H).range : Set (AdelicPoints (𝓞 K) K H)) * C) :
    CompactSpace (normOne K H ⧸ rationalSubgroupOfNormOne K H) := by
  refine QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ
    ((isClosed_normOne K H).isClosedEmbedding_subtypeVal.isCompact_preimage hC)
    (eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, hx⟩ := h x.property
  have hkx : k = (diagonal (𝓞 K) K H γ)⁻¹ * x := by rw [← hx, inv_mul_cancel_left]
  exact mem_mul.2 ⟨⟨_, diagonal_mem_normOne γ⟩, ⟨γ, rfl⟩,
    ⟨k, hkx ▸ mul_mem (inv_mem (diagonal_mem_normOne γ)) x.property⟩, hk, Subtype.ext hx⟩

end

universe u v w

variable {K : Type u} [Field K] [NumberField K] {H : Type v} [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H] {H' : Type w} [CommRing H'] [HopfAlgebra K H']

/-- **Linearly reductive subgroups and compact sets modulo rational points.** Let `G` be an affine
algebraic group over a number field `K` and `G'` a linearly reductive closed subgroup, with
restriction map `φ : O(G) → O(G')`. For every compact subset `C` of `G(𝔸_K)` there is a compact
subset `C'` of `G'(𝔸_K)` such that `G'(𝔸_K) ∩ G(K) C ⊆ G'(K) C'`. In other words, the map
`G'(K)\G'(𝔸_K) → G(K)\G(𝔸_K)` is proper. -/
theorem exists_isCompact_preimage_range_diagonal_mul_subset (φ : H →ₐc[K] H')
    (hφ : Function.Surjective φ) (hH' : Coalgebra.IsLinearlyReductive.{u, w, u} K H')
    {C : Set (AdelicPoints (𝓞 K) K H)} (hC : IsCompact C) :
    ∃ C' : Set (AdelicPoints (𝓞 K) K H'), IsCompact C' ∧
      BialgHom.mapDomain φ ⁻¹' (((diagonal (𝓞 K) K H).range : Set (AdelicPoints (𝓞 K) K H)) * C) ⊆
        ((diagonal (𝓞 K) K H').range : Set (AdelicPoints (𝓞 K) K H')) * C' := by
  set I := HopfIdeal.kerOfSurjective φ hφ
  have hI : Coalgebra.IsLinearlyReductive.{u, v, u} K (H ⧸ I.toIdeal) :=
    hH'.of_injective (HopfIdeal.kerLiftBialgEquiv φ hφ).toBialgHom.toCoalgHom
      (HopfIdeal.kerLiftBialgEquiv φ hφ).injective
  have hpts (R : Type u) [CommRing R] [Algebra K R] :
      CommHopfAlgCat.quotientPointsSubgroup (.of K H) I (.of K R) =
        (BialgHom.mapDomain (A := R) φ).range :=
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range φ hφ (CommAlgCat.of K R)
  -- finitely many right `G'`-invariant functions `b ∈ T` generate the algebra of all of them
  obtain ⟨T, hT⟩ := (I.finiteType_coinvariants_of_isGeometricallyReductive (H := .of K H)
    hI.isGeometricallyReductive).out
  -- the values `b(γ)` at the rational points `γ` with `γ y ∈ C` for some `y ∈ G'(𝔸)` form a
  -- finite set, since `b(γ) = b(γ y)` is a rational number in the compact set `b(C)`
  set A : Set (WithConv (H →ₐ[K] K)) :=
    {γ | ∃ y : AdelicPoints (𝓞 K) K H', diagonal (𝓞 K) K H γ * BialgHom.mapDomain φ y ∈ C}
  let F (γ : WithConv (H →ₐ[K] K)) (b : T) : K := γ (b : I.coinvariants)
  have hfin : (F '' A).Finite := by
    refine (Set.Finite.pi' fun b : T ↦ GlobalNumberFields.finite_preimage_algebraMap_of_isCompact
      (hC.image (continuous_eval_ofConv ((b : I.coinvariants) : H)))).subset ?_
    rintro _ ⟨γ, ⟨y, hy⟩, rfl⟩ b
    refine ⟨_, hy, ?_⟩
    have h := HopfIdeal.ofConv_mul_apply_of_mem_coinvariants (b : I.coinvariants).property
      (A := .of K 𝔸[K]) (diagonal (𝓞 K) K H γ) ((hpts 𝔸[K]).ge ⟨y, rfl⟩)
    exact h.trans (diagonal_apply_apply γ _)
  -- choose one `γ` for every value; the set `C'` consists of the points of `G'(𝔸)` in the finitely
  -- many translates `γ⁻¹ C`
  let s (τ : T → K) : WithConv (H →ₐ[K] K) := Function.invFunOn F A τ
  refine ⟨BialgHom.mapDomain φ ⁻¹' ⋃ τ ∈ F '' A, (diagonal (𝓞 K) K H (s τ))⁻¹ • C,
    (BialgHom.isClosedEmbedding_mapDomain_of_surjective hφ).isCompact_preimage
      (hfin.isCompact_biUnion fun τ _ ↦ hC.smul _), ?_⟩
  rintro y ⟨_, ⟨γ, rfl⟩, k, hk, hy⟩
  have hγA : γ⁻¹ ∈ A := ⟨y, by rw [← hy, map_inv]; simpa using hk⟩
  have hs : F (s (F γ⁻¹)) = F γ⁻¹ := Function.invFunOn_eq ⟨_, hγA, rfl⟩
  -- the representative of `γ⁻¹` differs from it by a rational point of `G'`
  obtain ⟨δ, hδ⟩ : (s (F γ⁻¹))⁻¹ * γ⁻¹ ∈ (BialgHom.mapDomain (A := K) φ).range := by
    rw [← hpts, HopfIdeal.inv_mul_mem_quotientPointsSubgroup_iff_comp_val_eq
      (I.toIdeal_eq_span_coinvariants_counit_eq_zero_of_isLinearlyReductive hI)]
    exact AlgHom.ext_of_adjoin_eq_top hT fun b hb ↦ congrFun hs ⟨b, hb⟩
  refine mem_mul.2 ⟨_, ⟨δ⁻¹, rfl⟩, diagonal (𝓞 K) K H' δ * y, ?_, by simp⟩
  refine mem_iUnion₂.2 ⟨_, mem_image_of_mem F hγA, mem_smul_set.2 ⟨k, hk, ?_⟩⟩
  rw [map_mul, mapDomain_diagonal, hδ, ← hy, map_mul, map_inv, map_inv]
  simp

end TauCeti.AdelicPoints
