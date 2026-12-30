/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Decomposition
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.MinimalParabolic
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Quotient.MapComap

/-!
# The Langlands decomposition of the minimal parabolic subgroup

Let `P = M A N₊` be the minimal parabolic subgroup of Iwasawa data of a real Lie group `G`
(`TauCeti.Lie.IwasawaData.minimalParabolic`). This file proves that multiplication
`M × A × N₊ → P` is a homeomorphism, and a diffeomorphism for all smooth structures on the four
groups for which the inclusions into `G` are smooth embeddings, such as those of the closed-subgroup
theorem (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`).

It also proves `G = K P`. As `K ∩ P = M`, the inclusion of `K` induces a homeomorphism
`K ⧸ M ≃ₜ G ⧸ P`, which commutes with the actions of `K`. In particular `G ⧸ P` is compact.

## Main definitions

* `TauCeti.Lie.IwasawaData.langlandsHomeomorph`: the homeomorphism `M × A × N₊ ≃ₜ P`.
* `TauCeti.Lie.IwasawaData.langlandsDiffeomorph`: the diffeomorphism `M × A × N₊ ≃ P`.
* `TauCeti.Lie.IwasawaData.quotientMHomeomorph`: the homeomorphism `K ⧸ M ≃ₜ G ⧸ P`.

## Main results

* `TauCeti.Lie.IwasawaData.coe_K_mul_coe_minimalParabolic`: `G = K P`.
* `TauCeti.Lie.IwasawaData.compactSpace_quotient_minimalParabolic`: `G ⧸ P` is compact.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §§2, 7.
-/

public noncomputable section

open Manifold
open scoped ContDiff Manifold Pointwise

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie.IwasawaData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

variable (D : IwasawaData I G)

/-! ### The product map `M × A × N₊ → P` -/

/-- The product map `M × A × N₊ → P` as a bijection. -/
private def langlandsEquiv : D.M × D.A × D.Nplus ≃ D.minimalParabolic :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1 * p.2.1 * p.2.2, D.mem_minimalParabolic.2
      ⟨p.1, p.1.property, p.2.1, p.2.1.property, p.2.2, p.2.2.property, rfl⟩⟩)
    ⟨fun _ _ h ↦ D.injective_mul_mul (congrArg Subtype.val h), fun g ↦
      (D.existsUnique_mul_mul_eq g.property).exists.imp fun _ h ↦ Subtype.ext h⟩

private theorem coe_langlandsEquiv_apply (p : D.M × D.A × D.Nplus) :
    (D.langlandsEquiv p : G) = p.1 * p.2.1 * p.2.2 := rfl

/-- The factors of an element of `P` are the restrictions of smooth functions on `G`. -/
private theorem exists_contMDiff_langlandsEquiv_symm :
    ∃ m a n : G → G, ContMDiff I I ∞ m ∧ ContMDiff I I ∞ a ∧ ContMDiff I I ∞ n ∧
      ∀ g : D.minimalParabolic, ((D.langlandsEquiv.symm g).1 : G) = m g ∧
        ((D.langlandsEquiv.symm g).2.1 : G) = a g ∧ ((D.langlandsEquiv.symm g).2.2 : G) = n g := by
  obtain ⟨m, a, n, hm, ha, hn, h⟩ := D.isIwasawaTriple_Nplus.exists_contMDiff_factors
  refine ⟨m, a, n, hm, ha, hn, fun g ↦ ?_⟩
  obtain ⟨p, rfl⟩ := D.langlandsEquiv.surjective g
  obtain ⟨h1, h2, h3⟩ := h p.1 (D.M_le_K p.1.property) p.2.1 p.2.1.property p.2.2 p.2.2.property
  rw [Equiv.symm_apply_apply, coe_langlandsEquiv_apply, h1, h2, h3]
  exact ⟨rfl, rfl, rfl⟩

/-- **The Langlands decomposition of `P`**: `(m, a, n) ↦ m * a * n` as a homeomorphism from
`M × A × N₊` onto `P`. -/
def langlandsHomeomorph : D.M × D.A × D.Nplus ≃ₜ D.minimalParabolic where
  toEquiv := D.langlandsEquiv
  continuous_toFun := by
    have := topologicalGroup_of_lieGroup (G := G) I ∞
    exact continuous_induced_rng.2 (((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun := by
    obtain ⟨m, a, n, hm, ha, hn, h⟩ := D.exists_contMDiff_langlandsEquiv_symm
    exact (continuous_induced_rng.2 ((hm.continuous.comp continuous_subtypeVal).congr
        fun g ↦ (h g).1.symm)).prodMk
      ((continuous_induced_rng.2 ((ha.continuous.comp continuous_subtypeVal).congr
        fun g ↦ (h g).2.1.symm)).prodMk
      (continuous_induced_rng.2 ((hn.continuous.comp continuous_subtypeVal).congr
        fun g ↦ (h g).2.2.symm)))

@[simp]
theorem coe_langlandsHomeomorph_apply (p : D.M × D.A × D.Nplus) :
    (D.langlandsHomeomorph p : G) = p.1 * p.2.1 * p.2.2 :=
  D.coe_langlandsEquiv_apply p

/-- The inverse of the Langlands decomposition sends `m * a * n` to its factors. -/
@[simp]
theorem langlandsHomeomorph_symm_mul_mul (m : D.M) (a : D.A) (n : D.Nplus)
    (h : (m * a * n : G) ∈ D.minimalParabolic) :
    D.langlandsHomeomorph.symm ⟨m * a * n, h⟩ = (m, a, n) :=
  D.langlandsHomeomorph.symm_apply_eq.2 <|
    Subtype.ext (D.coe_langlandsHomeomorph_apply (m, a, n)).symm

section Smooth

variable {EM EA EN EP : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [NormedAddCommGroup EA]
  [NormedSpace ℝ EA] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [NormedAddCommGroup EP]
  [NormedSpace ℝ EP] {HM HA HN HP : Type*} [TopologicalSpace HM] [TopologicalSpace HA]
  [TopologicalSpace HN] [TopologicalSpace HP] {IM : ModelWithCorners ℝ EM HM}
  {IA : ModelWithCorners ℝ EA HA} {IN : ModelWithCorners ℝ EN HN} {IP : ModelWithCorners ℝ EP HP}
  [ChartedSpace HM D.M] [ChartedSpace HA D.A] [ChartedSpace HN D.Nplus]
  [ChartedSpace HP D.minimalParabolic]

/-- **The smooth Langlands decomposition of `P`**: `(m, a, n) ↦ m * a * n` is a diffeomorphism from
`M × A × N₊` onto `P`, for all smooth structures on `M`, `A`, `N₊` and `P` for which the inclusions
into `G` are smooth embeddings. -/
def langlandsDiffeomorph (hM : IsSmoothEmbedding IM I ∞ (Subtype.val : D.M → G))
    (hA : IsSmoothEmbedding IA I ∞ (Subtype.val : D.A → G))
    (hN : IsSmoothEmbedding IN I ∞ (Subtype.val : D.Nplus → G))
    (hP : IsSmoothEmbedding IP I ∞ (Subtype.val : D.minimalParabolic → G)) :
    (D.M × D.A × D.Nplus) ≃ₘ^∞⟮IM.prod (IA.prod IN), IP⟯ D.minimalParabolic where
  toEquiv := D.langlandsHomeomorph.toEquiv
  contMDiff_toFun := hP.contMDiff_iff_comp.2 <| (((hM.contMDiff.comp contMDiff_fst).mul
    (hA.contMDiff.comp (contMDiff_fst.comp contMDiff_snd))).mul
    (hN.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))).congr D.coe_langlandsHomeomorph_apply
  contMDiff_invFun := by
    obtain ⟨m, a, n, hm, ha, hn, h⟩ := D.exists_contMDiff_langlandsEquiv_symm
    exact (hM.contMDiff_iff_comp.2 ((hm.comp hP.contMDiff).congr fun g ↦ (h g).1)).prodMk
      ((hA.contMDiff_iff_comp.2 ((ha.comp hP.contMDiff).congr fun g ↦ (h g).2.1)).prodMk
        (hN.contMDiff_iff_comp.2 ((hn.comp hP.contMDiff).congr fun g ↦ (h g).2.2)))

@[simp]
theorem coe_langlandsDiffeomorph (hM : IsSmoothEmbedding IM I ∞ (Subtype.val : D.M → G))
    (hA : IsSmoothEmbedding IA I ∞ (Subtype.val : D.A → G))
    (hN : IsSmoothEmbedding IN I ∞ (Subtype.val : D.Nplus → G))
    (hP : IsSmoothEmbedding IP I ∞ (Subtype.val : D.minimalParabolic → G)) :
    ⇑(D.langlandsDiffeomorph hM hA hN hP) = D.langlandsHomeomorph :=
  (rfl)

@[simp]
theorem coe_langlandsDiffeomorph_symm (hM : IsSmoothEmbedding IM I ∞ (Subtype.val : D.M → G))
    (hA : IsSmoothEmbedding IA I ∞ (Subtype.val : D.A → G))
    (hN : IsSmoothEmbedding IN I ∞ (Subtype.val : D.Nplus → G))
    (hP : IsSmoothEmbedding IP I ∞ (Subtype.val : D.minimalParabolic → G)) :
    ⇑(D.langlandsDiffeomorph hM hA hN hP).symm = D.langlandsHomeomorph.symm :=
  (rfl)

end Smooth

/-! ### `G = K P` and the quotient `G ⧸ P` -/

/-- **`G = K P`.** -/
theorem coe_K_mul_coe_minimalParabolic :
    (D.K : Set G) * (D.minimalParabolic : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨⟨k, a, n⟩, rfl, -⟩ := iwasawaDecomposition D.isIwasawaTriple_Nplus g
  exact ⟨k, k.property, a * n, mul_mem (D.A_le_minimalParabolic a.property)
    (D.Nplus_le_minimalParabolic n.property), (mul_assoc _ _ _).symm⟩

/-- `M` and `P` have the same intersection with `K`. -/
theorem minimalParabolic_subgroupOf_K :
    D.minimalParabolic.subgroupOf D.K = D.M.subgroupOf D.K := by
  rw [← Subgroup.inf_subgroupOf_left, K_inf_minimalParabolic]

/-- `TauCeti.Lie.IwasawaData.minimalParabolic_subgroupOf_K`, with the preimage under the inclusion of
`K` in place of `Subgroup.subgroupOf`. -/
private theorem comap_subtype_minimalParabolic :
    D.minimalParabolic.comap D.K.subtype = D.M.subgroupOf D.K :=
  D.minimalParabolic_subgroupOf_K

/-- Every coset of `P` has a representative in `K`. -/
private theorem surjective_mk_K :
    Function.Surjective fun k : D.K ↦ (D.K.subtype k : G ⧸ D.minimalParabolic) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | _ g
  obtain ⟨k, p, rfl⟩ := Subgroup.exists_mul_eq_of_mul_eq_univ D.coe_K_mul_coe_minimalParabolic g
  exact ⟨k, (QuotientGroup.mk_mul_of_mem _ p.property).symm⟩

private theorem compactSpace_K : CompactSpace D.K :=
  isCompact_iff_compactSpace.1 D.cartan.isCompact_fixedSubgroup

private theorem continuous_subtype_K : Continuous D.K.subtype := by
  rw [Subgroup.coe_subtype]
  exact continuous_subtypeVal

/-- **`K ⧸ M ≃ₜ G ⧸ P`**, the homeomorphism induced by the inclusion of `K` in `G`. -/
def quotientMHomeomorph : D.K ⧸ D.M.subgroupOf D.K ≃ₜ G ⧸ D.minimalParabolic :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := D.compactSpace_K
  have := D.isClosed_minimalParabolic
  (Subgroup.quotientHomeomorphOfEq D.comap_subtype_minimalParabolic.symm).trans
    (QuotientGroup.homeomorphComapOfSurjectiveMk D.continuous_subtype_K D.minimalParabolic
      D.surjective_mk_K)

/-- The homeomorphism `K ⧸ M ≃ₜ G ⧸ P` sends `k M` to `k P`. -/
@[simp]
theorem quotientMHomeomorph_mk (k : D.K) :
    D.quotientMHomeomorph (k : D.K ⧸ D.M.subgroupOf D.K) = ((k : G) : G ⧸ D.minimalParabolic) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := D.compactSpace_K
  have := D.isClosed_minimalParabolic
  dsimp only [quotientMHomeomorph]
  rw [Homeomorph.trans_apply, Subgroup.quotientHomeomorphOfEq_mk,
    TauCeti.QuotientGroup.coe_homeomorphComapOfSurjectiveMk, TauCeti.QuotientGroup.mapComap_mk,
    Subgroup.subtype_apply]

/-- The homeomorphism `K ⧸ M ≃ₜ G ⧸ P` commutes with the actions of `K`. -/
theorem quotientMHomeomorph_smul (k : D.K) (q : D.K ⧸ D.M.subgroupOf D.K) :
    D.quotientMHomeomorph (k • q) = (k : G) • D.quotientMHomeomorph q := by
  induction q using QuotientGroup.induction_on with | _ l
  rw [MulAction.Quotient.smul_coe, quotientMHomeomorph_mk, quotientMHomeomorph_mk,
    MulAction.Quotient.smul_coe, smul_eq_mul, smul_eq_mul, Subgroup.coe_mul]

/-- **`G ⧸ P` is compact.** -/
instance compactSpace_quotient_minimalParabolic : CompactSpace (G ⧸ D.minimalParabolic) :=
  have := D.compactSpace_K
  D.quotientMHomeomorph.compactSpace

end TauCeti.Lie.IwasawaData
