/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominant
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Algebra.Order.Group.Equiv
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Minor
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Word
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.LinearAlgebra.RootSystem.Dominance.TraceForm
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Double cosets of a Chevalley group and the dominance order on cocharacters

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T` and positive unipotent
subgroup `U`. Let `O → K` be an injective homomorphism of commutative rings, and `π` a unit of `K`
that is the image of a nonunit of `O`, for instance a uniformizer of a discrete valuation ring. This
file compares the translates `π^l U(K)` with the double cosets of `𝒢(O)`: if

`π^l u ∈ 𝒢(O) π^l' 𝒢(O)`, with `u ∈ U(K)` and `l'` a dominant cocharacter,

then `⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ` of the torus. If `l = l'` and `O` is local,
this happens only if `π^l u π^{-l}` lies in `𝒢(O)`. These are the two facts on which the
triangularity of the Satake transform rests.

For the inequality, some multiple of `χ` is `∑ j, η (ω j) • ω j`, where the `ω j` are the weights of
the representation of `D`, with multiplicity, and `η` is a dominant cocharacter. This is a sum of
the weights `μ_c = ∑ ω j`, over the `j` with `η (ω j) ≥ c`, of the minors of a matrix of `𝒢` on the
weight vectors with `η (ω j) ≥ c`. These minors are invariant under `U⁻` on the left and under `U`
on the right. Localize, so that `O` is local. A Weyl translate of the big cell of `𝒢(O)` contains
the right factor of `π^l u` in `𝒢(O) π^l' 𝒢(O)`, and comparing the values of the minors gives
`⟨l, μ_c⟩ ≤ ⟨l', w μ_c⟩` for an element `w` of the Weyl group that does not depend on `c`. Hence
`⟨l, χ⟩ ≤ ⟨l', w χ⟩ ≤ ⟨l', χ⟩`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.DominanceLE`: the relation `⟨l, χ⟩ ≤ ⟨l', χ⟩` for all dominant
  characters `χ`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.finite_setOf_dominanceLE`: only finitely many dominant
  cocharacters lie below a given cocharacter.
* `TauCeti.DynkinType.ChevalleyDatum.dominanceLE_of_torusPoints_zpow_mul_mem_doubleCoset`: the
  inequality.
* `TauCeti.DynkinType.ChevalleyDatum.torusPoints_zpow_mul_mem_doubleCoset_self_iff`: the case
  `l = l'`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.4.
* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
-/

public section

open scoped Matrix
open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### The dominance order -/

/-- The **dominance order** on the cocharacters of the torus of a Chevalley datum: `l` is below `l'`
if `⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ`, that is, for every character that is
nonnegative on the simple coroots. For root pairings over an ordered field, this test on dominant
weights describes `RootPairing.rootConeLE`, by
`RootPairing.rootConeLE_iff_forall_toLinearMap_apply_le`. -/
def DominanceLE (l l' : Fin t.rank → ℤ) : Prop :=
  ∀ χ : Fin t.rank → ℤ, (∀ i, 0 ≤ D.weightLatticeEmbedding χ i) → l ⬝ᵥ χ ≤ l' ⬝ᵥ χ

variable {D}

/-- The defining property of the dominance order. -/
theorem dominanceLE_iff {l l' : Fin t.rank → ℤ} : D.DominanceLE l l' ↔
    ∀ χ : Fin t.rank → ℤ, (∀ i, 0 ≤ D.weightLatticeEmbedding χ i) → l ⬝ᵥ χ ≤ l' ⬝ᵥ χ :=
  .rfl

/-- The dominance order is reflexive. -/
@[refl]
theorem DominanceLE.refl (l : Fin t.rank → ℤ) : D.DominanceLE l l :=
  fun _ _ ↦ le_rfl

/-- The dominance order is transitive. -/
@[trans]
theorem DominanceLE.trans {l l' l'' : Fin t.rank → ℤ} (h : D.DominanceLE l l')
    (h' : D.DominanceLE l' l'') : D.DominanceLE l l'' :=
  fun χ hχ ↦ (h χ hχ).trans (h' χ hχ)

variable (D) in
/-- The weights of the leading weight-block minors are dominant characters. -/
private theorem weightLatticeEmbedding_leadingBlockWeight_nonneg
    (a : Fin (Nat.card (Set.range D.weight))) (i : Fin t.rank) :
    0 ≤ D.weightLatticeEmbedding (D.weightLatticeBasis.repr (D.leadingBlockWeight a)) i := by
  simpa only [weightLatticeEmbedding_repr, t.coroot'_simpleIndex_apply ht] using
    D.coroot'_leadingBlockWeight_nonneg a (simpleIndex_mem_posRoots i)

/-- The dominance order is antisymmetric: the dominant characters separate cocharacters. -/
theorem DominanceLE.antisymm {l l' : Fin t.rank → ℤ} (h : D.DominanceLE l l')
    (h' : D.DominanceLE l' l) : l = l' :=
  D.eq_of_forall_dotProduct_leadingBlockWeight_eq fun a ↦
    have ha := D.weightLatticeEmbedding_leadingBlockWeight_nonneg a
    le_antisymm (h _ ha) (h' _ ha)

variable (D)

/-- Only finitely many dominant cocharacters lie below a given cocharacter in the dominance order.
-/
theorem finite_setOf_dominanceLE (l : Fin t.rank → ℤ) :
    {m ∈ D.dominantCocharacters | D.DominanceLE m l}.Finite := by
  classical
  let M : Matrix (Fin t.rank) (Fin t.rank) ℤ := .of fun i ↦ D.coordinateRoot (t.simpleIndex ht i)
  have hM : M.det ≠ 0 := fun h ↦ by
    obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hv (funext (Fintype.linearIndependent_iff.mp
      D.linearIndependent_coordinateRoot_simpleIndex v ?_))
    rwa [Matrix.vecMul_eq_sum] at h
  -- The sum of the positive roots is a dominant character.
  let χ := ∑ γ ∈ posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht),
    D.coordinateRoot γ
  have hχ (i : Fin t.rank) : 0 ≤ D.weightLatticeEmbedding χ i := by
    have := t.isReduced_simplyConnectedRootDatum ht
    simp only [χ, map_sum, weightLatticeEmbedding_coordinateRoot]
    rw [← twoWeylVector_def, ← t.coroot'_simpleIndex_apply ht i (twoWeylVector _ _),
      coroot'_twoWeylVector]
    · exact zero_le_two
    · rw [← support_rationalBase]
      exact simpleIndex_mem_support i
  -- Its pairing with a dominant cocharacter bounds the pairings with the simple roots.
  refine Set.Finite.of_finite_image (f := M.mulVec)
    ((Set.finite_Icc 0 fun _ : Fin t.rank ↦ l ⬝ᵥ χ).subset ?_)
    (M.mulVec_injective_of_det_ne_zero hM).injOn
  rintro _ ⟨m, ⟨hm, hml⟩, rfl⟩
  have hmul (i : Fin t.rank) :
      (M *ᵥ m) i = m ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i) := dotProduct_comm _ _
  refine ⟨fun i ↦ (hmul i).symm ▸ D.mem_dominantCocharacters_iff.mp hm i, fun i ↦ ?_⟩
  refine (hmul i).trans_le (le_trans ?_ (hml χ hχ))
  rw [dotProduct_sum]
  refine Finset.single_le_sum (f := fun γ ↦ m ⬝ᵥ D.coordinateRoot γ) (fun γ hγ ↦ ?_)
    ((mem_posRootsFinset _ _ _).mpr (t.posRoots_rationalRootSystem ht ▸ simpleIndex_mem_posRoots i))
  refine D.dotProduct_nonneg_of_mem_dominantCocharacters hm ?_
  rw [weightLatticeEmbedding_coordinateRoot]
  exact root_mem_posRootCone_of_mem_posRoots _ _ ((mem_posRootsFinset _ _ _).mp hγ)

/-- A nonzero multiple of an additive map on the weight lattice of `D` extends to the lattice of all
integral weights, which has the same rank. -/
private theorem exists_addMonoidHom_apply_eq_nsmul (ξ : D.weightLattice →+ ℤ) :
    ∃ (N : ℕ) (η : (Fin t.rank → ℤ) →+ ℤ), N ≠ 0 ∧ ∀ μ : D.weightLattice, η μ = N * ξ μ := by
  have : Finite ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
    refine Submodule.finiteQuotientOfFreeOfRankEq _ ?_
    rw [Module.finrank_eq_card_basis D.weightLatticeBasis, Module.finrank_fintype_fun_eq_card]
  have : D.weightLattice.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mpr this
  refine ⟨D.weightLattice.toAddSubgroup.index, ξ.comp ((nsmulAddMonoidHom _).codRestrict
    D.weightLattice.toAddSubgroup fun μ ↦ AddSubgroup.nsmul_index_mem _ μ),
    AddSubgroup.FiniteIndex.index_ne_zero, fun μ ↦ ?_⟩
  rw [← nsmul_eq_mul, ← map_nsmul]
  -- Both sides are the value of `ξ` at the same multiple of `μ`.
  rfl

/-- A nonzero multiple of a dominant character `χ` is `∑ j, η (ω j) • ω j`, where the `ω j` are the
weights of the representation and `η` is nonnegative on the simple roots. -/
private theorem exists_nsmul_eq_sum_zsmul_coordinateWeight {χ : Fin t.rank → ℤ}
    (hχ : ∀ i, 0 ≤ D.weightLatticeEmbedding χ i) :
    ∃ (n : ℕ) (η : (Fin t.rank → ℤ) →+ ℤ), n ≠ 0 ∧
      (∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) ∧
      n • χ = ∑ j, η (D.weight j) • D.coordinateWeight j := by
  let P := D.rootDatum
  let ω (j : Fin D.dim) : D.weightLattice := ⟨D.weight j, D.weight_mem_weightLattice j⟩
  have hcoroot (i : Fin t.rank) (μ : D.weightLattice) :
      P.coroot' (t.simpleIndex ht i) μ = (μ : Fin t.rank → ℤ) i := by
    rw [← t.coroot'_simpleIndex_apply ht i (μ : Fin t.rank → ℤ), ← D.rootDatum_coroot_apply]
    simp [P, RootPairing.coroot']
  have hω : AddSubgroup.closure (Set.range ω) = ⊤ := by
    have hrange : Set.range ω = (↑) ⁻¹' Set.range D.weight := by
      ext μ
      simp [ω, Subtype.ext_iff]
    rw [← Submodule.span_int_eq_addSubgroupClosure, hrange, Submodule.span_span_coe_preimage,
      Submodule.top_toAddSubgroup]
  have hrefl : ∀ i ∈ Set.range (t.simpleIndex ht), ∃ e : Equiv.Perm (Fin D.dim),
      ∀ j, ω (e j) = P.reflection i (ω j) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨e, he⟩ := D.exists_perm_coordinateWeight_eq i
    refine ⟨e, fun j ↦ Subtype.ext ?_⟩
    have h := congrArg D.weightLatticeEmbedding (he j)
    rw [simpleReflectionCharacterMap_apply, map_sub, map_smul,
      weightLatticeEmbedding_coordinateRoot, weightLatticeEmbedding_coordinateWeight,
      weightLatticeEmbedding_coordinateWeight] at h
    rw [RootPairing.reflection_apply, hcoroot, Submodule.coe_sub, Submodule.coe_smul,
      coe_rootDatum_root]
    exact h
  have hx : ∀ i ∈ Set.range (t.simpleIndex ht),
      0 ≤ P.coroot' i (D.weightLatticeBasis.equivFun.symm χ) := by
    rintro _ ⟨i, rfl⟩
    rw [hcoroot, ← weightLatticeEmbedding_repr, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]
    exact hχ i
  obtain ⟨n, ξ, hn, hξ, h⟩ :=
    P.exists_nsmul_eq_sum_apply_zsmul_of_forall_coroot'_nonneg hω hrefl hx
  obtain ⟨N, η, hN, hη⟩ := D.exists_addMonoidHom_apply_eq_nsmul ξ
  refine ⟨N * n, η, mul_ne_zero hN hn, fun i ↦ ?_, ?_⟩
  · have := hη (P.root (t.simpleIndex ht i))
    rw [coe_rootDatum_root] at this
    rw [this]
    exact mul_nonneg N.cast_nonneg (hξ _ ⟨i, rfl⟩)
  · have h2 := congrArg (fun x ↦ (N • D.weightLatticeBasis.equivFun x)) h
    simp only [map_nsmul, LinearEquiv.apply_symm_apply, map_sum, map_zsmul] at h2
    rw [mul_smul, h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show D.weight j = (ω j : Fin t.rank → ℤ) from rfl, hη, mul_smul, natCast_zsmul,
      coordinateWeight_def, Module.Basis.equivFun_apply]

/-! ### Minors on the weight vectors of large degree -/

section LevelMinor

variable {A : Type v} [CommRing A] (η : (Fin t.rank → ℤ) →+ ℤ) (c : ℤ)

/-- The minor of a point on the weight vectors whose weight has `η`-degree at least `c`. For
`leadingBlockMinor` the weights are ordered by height instead; the weights of those minors do not
suffice to test the dominance order. -/
private noncomputable def levelMinor (g : D.points A) : A :=
  (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A).toBlock
    (fun j ↦ c ≤ η (D.weight j)) (fun j ↦ c ≤ η (D.weight j))).det

/-- The weight of this minor. -/
private noncomputable def levelWeight : Fin t.rank → ℤ :=
  ∑ j with c ≤ η (D.weight j), D.coordinateWeight j

private theorem levelMinor_map {B : Type w} [CommRing B] (f : A →+* B) (g : D.points A) :
    D.levelMinor η c ((D.pointsPresentation A).map (D.pointsPresentation B) f g) =
      f (D.levelMinor η c g) := by
  rw [levelMinor, levelMinor, GeneralLinear.IntegralPointsPresentation.coe_map,
    Matrix.GeneralLinearGroup.val_map_apply, Matrix.det_map_toSquareBlockProp]

private theorem levelMinor_torusPoints (s : Fin t.rank → Aˣ) :
    D.levelMinor η c (D.torusPoints A s) = torusCharacter s (D.levelWeight η c) := by
  rw [levelMinor, coe_torusPoints, kostantTorusMatrix_apply,
    Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.toBlock_diagonal_self, Matrix.det_diagonal,
    levelWeight, torusCharacter_sum, Units.coe_prod,
    Finset.prod_subtype _ (p := fun j ↦ c ≤ η (D.weight j)) (by simp)]

private theorem levelMinor_one : D.levelMinor η c (1 : D.points A) = 1 := by
  rw [← map_one (D.torusPoints A), levelMinor_torusPoints, torusCharacter_one, Units.val_one]

/-- The degree `η`, refined by the height to separate the weights of a root string. -/
private noncomputable def levelDegree (ht : t.Valid) (η : (Fin t.rank → ℤ) →+ ℤ) :
    (Fin t.rank → ℤ) →+ ℤ ×ₗ ℚ :=
  (toLexAddEquiv (ℤ × ℚ)).toAddMonoidHom.comp (η.prod (t.weightDegree ht))

private theorem levelMinor_mul_mul {l g r : D.points A}
    (hl : ((l : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular
        (OrderDual.toDual ∘ orderedWeightBlock (levelDegree ht η) D.weight))
    (hr : ((r : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular
        (orderedWeightBlock (levelDegree ht η) D.weight)) :
    D.levelMinor η c (l * g * r) =
      D.levelMinor η c l * D.levelMinor η c g * D.levelMinor η c r := by
  simp only [levelMinor, Subgroup.coe_mul, Units.val_mul]
  refine Matrix.det_toSquareBlockProp_mul_mul hl hr fun i j hji hi ↦ ?_
  by_contra! hj
  exact hji.not_gt (orderedWeightBlock_lt_of_degree_lt _ _
    (Prod.Lex.toLex_lt_toLex.mpr (.inl (hj.trans_le hi))))

private theorem levelMinor_torusPoints_mul (s : Fin t.rank → Aˣ) (g : D.points A) :
    D.levelMinor η c (D.torusPoints A s * g) =
      torusCharacter s (D.levelWeight η c) * D.levelMinor η c g := by
  have h := D.levelMinor_mul_mul η c (g := g) (D.blockTriangular_torusPoints A _ s) (r := 1)
    (by rw [Subgroup.coe_one, Units.val_one]; exact Matrix.blockTriangular_one)
  rwa [mul_one, levelMinor_one, mul_one, levelMinor_torusPoints] at h

private theorem levelMinor_mul_torusPoints (g : D.points A) (s : Fin t.rank → Aˣ) :
    D.levelMinor η c (g * D.torusPoints A s) =
      D.levelMinor η c g * torusCharacter s (D.levelWeight η c) := by
  have h := D.levelMinor_mul_mul η c (l := 1) (g := g)
    (by rw [Subgroup.coe_one, Units.val_one]; exact Matrix.blockTriangular_one)
    (D.blockTriangular_torusPoints A _ s)
  rwa [one_mul, levelMinor_one, one_mul, levelMinor_torusPoints] at h

variable {η}

/-- A degree that is nonnegative on the simple roots is positive on the positive roots after the
refinement by the height. -/
private theorem levelDegree_root_pos
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)))
    {γ : Fin t.numRoots} (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 < levelDegree ht η ((t.simplyConnectedRootDatum ht).root γ) := by
  have h0 : 0 ≤ η ((t.simplyConnectedRootDatum ht).root γ) := by
    refine RootPairing.map_nonneg_of_mem_posRootCone (b := t.simplyConnectedBase ht) η
      (fun j hj ↦ ?_) (root_mem_posRootCone_of_mem_posRoots _ _
        (t.posRoots_rationalRootSystem ht ▸ hγ))
    obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support (by rwa [support_rationalBase])
    exact hη i
  exact Prod.Lex.toLex_lt_toLex.mpr
    (h0.lt_or_eq.imp_right fun h ↦ ⟨h, t.weightDegree_root_pos ht hγ⟩)

private theorem levelMinor_mul_of_mem_positivePoints
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)))
    (g : D.points A) {u : D.points A} (hu : u ∈ D.positivePoints A) :
    D.levelMinor η c (g * u) = D.levelMinor η c g := by
  have hU := D.blockUnitriangular_of_mem_subsystemPoints_of_degree A (levelDegree ht η)
    (fun _ hγ ↦ levelDegree_root_pos hη hγ) ((D.positivePoints_def A).le hu)
  have h := D.levelMinor_mul_mul η c (l := 1) (g := g)
    (by rw [Subgroup.coe_one, Units.val_one]; exact Matrix.blockTriangular_one) hU.blockTriangular
  have h1 : D.levelMinor η c u = 1 := (hU.toSquareBlockProp _).det_eq_one
  rwa [one_mul, levelMinor_one, one_mul, h1, mul_one] at h

/-- The minor is a unit on the big cell. -/
private theorem isUnit_levelMinor
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)))
    {g : D.points A} (hg : g ∈ Set.range (D.bigCellMul A)) : IsUnit (D.levelMinor η c g) := by
  obtain ⟨v, hv, s, u, hu, rfl⟩ := D.mem_range_bigCellMul_iff.mp hg
  have hneg {γ : Fin t.numRoots}
      (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
      levelDegree ht η ((t.simplyConnectedRootDatum ht).root γ) < 0 := by
    have h := levelDegree_root_pos hη
      ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots _ _ _).mpr hγ)
    rw [t.reflectionPerm_rationalRootSystem ht, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, map_neg] at h
    exact neg_pos.mp h
  have hV := D.blockUnitriangular_toDual_of_mem_subsystemPoints_of_degree A
    (levelDegree ht η) (fun _ hγ ↦ hneg hγ) ((D.negativePoints_def A).le hv)
  have h := D.levelMinor_mul_mul η c (g := 1) hV.blockTriangular
    (D.blockTriangular_torusPoints A _ s)
  rw [mul_one, levelMinor_one, mul_one, levelMinor_torusPoints] at h
  have h1 : D.levelMinor η c v = 1 := (hV.toSquareBlockProp _).det_eq_one
  rw [D.levelMinor_mul_of_mem_positivePoints c hη _ hu, h, h1, one_mul]
  exact Units.isUnit _

end LevelMinor

/-! ### Comparison of the minors -/

section RingHom

variable {O : Type w} {K : Type v} [CommRing O] [CommRing K] {f : O →+* K}

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "ψ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) f

/-- If `π ^ a * f u = f b * π ^ e` for a unit `u` of the local ring `O`, then `e ≤ a`. -/
private theorem le_of_zpow_mul_map_eq [IsLocalRing O] [Nontrivial K] {p : O} (hp : ¬IsUnit p)
    {π : Kˣ} (hπ : (π : K) = f p) {a e : ℤ} {u b : O} (hu : IsUnit u)
    (h : (π ^ a : Kˣ) * f u = f b * (π ^ e : Kˣ)) : e ≤ a := by
  -- Otherwise `f u = f (b * p ^ (j + 1))`.
  by_contra! hlt
  obtain ⟨j, hj⟩ := Int.le.dest (Int.add_one_le_iff.mpr hlt)
  rw [← hj, add_assoc, zpow_add, Units.val_mul, mul_left_comm] at h
  have hfu : f u = f (b * p ^ (j + 1)) := by
    rw [(π ^ _).mul_right_inj.mp h, map_mul, map_pow, ← hπ, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, Nat.cast_add_one, add_comm (j : ℤ)]
  -- As `O` is local, the difference of the two arguments is a unit, in the kernel of `f`.
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add ((sub_add_cancel u (b * p ^ (j + 1))).symm ▸ hu)
    with hd | hd
  · have := hd.map f
    rw [map_sub, hfu, sub_self] at this
    exact not_isUnit_zero this
  · exact hp (isUnit_pow_succ_iff.mp (isUnit_of_mul_isUnit_right hd))

/-- Let `O` be local. If `g = k π^l' k'` with `l'` dominant, then `π^m y = z g` for a cocharacter
`m` below `l'`, a point `y` of the big cell of `𝒢(O)` and a point `z` of `𝒢(O)`. The cocharacter `m`
is a Weyl translate of `l'`. -/
private theorem exists_torusPoints_zpow_mul_map_eq [IsLocalRing O] {π : Kˣ} {l' : Fin t.rank → ℤ}
    (hl' : l' ∈ D.dominantCocharacters) {g : D.points K}
    (h : g ∈ DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ l' i) (ψ).range (ψ).range) :
    ∃ m, D.DominanceLE m l' ∧ ∃ y ∈ Set.range (D.bigCellMul O), ∃ z,
      D.torusPoints K (fun i ↦ π ^ m i) * ψ y = ψ z * g := by
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨k', rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
  -- Write `k' = n y` with `y` in the big cell and `n` a word in the simple Weyl representatives.
  choose r hr using t.simplyConnectedWeylWordProd_surjective ht
  obtain ⟨w, hw⟩ := D.exists_inv_mul_mem_range_bigCellMul O
    (fun w ↦ ((r w).map (D.simpleWeylLift O)).prod) (fun w ↦ by
      rw [D.list_prod_map_simpleWeylLift, ← D.weylQuotientLift_simplyConnectedWeylWordProd, hr,
        weylSubgroupQuotientMulEquiv_weylQuotientLift]) k'
  rw [coe_list_prod_simpleWeylLift] at hw
  generalize r w = w at hw
  set n := (w.map fun i ↦ D.weylElement (t.simpleIndex ht i) O 1).prod
  have hn : ψ n = (w.map fun i ↦ D.weylElement (t.simpleIndex ht i) K 1).prod :=
    D.map_list_prod_weylElement f w
  have hconj := (D.isCharacterMap_conj_inv_weylWord w K).map_apply fun i ↦ π ^ l' i
  rw [← hn] at hconj
  let W := (w.map D.simpleReflectionCharacterMap).prod
  have hm (χ : Fin t.rank → ℤ) : (fun i ↦ l' ⬝ᵥ W (Pi.single i 1)) ⬝ᵥ χ = l' ⬝ᵥ W χ := by
    conv_rhs => rw [pi_eq_sum_univ' χ]
    simp only [map_sum, map_zsmul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨fun i ↦ l' ⬝ᵥ W (Pi.single i 1), fun χ hχ ↦ ?_, n⁻¹ * k', hw, n⁻¹ * k⁻¹, ?_⟩
  · rw [hm]
    exact D.dotProduct_list_prod_simpleReflectionCharacterMap_le_of_mem_dominantCocharacters
      hl' hχ w
  · have hT : (fun i ↦ π ^ (l' ⬝ᵥ W (Pi.single i 1))) = torusPointMap W fun i ↦ π ^ l' i :=
      funext fun i ↦ by rw [torusPointMap_apply, torusCharacter_zpow, dotProduct]
    rw [hT, ← hconj]
    simp [mul_assoc]

/-- The inequality over a local ring `O`. -/
private theorem dominanceLE_of_isLocalRing [IsLocalRing O] [Nontrivial K]
    {p : O} (hp : ¬IsUnit p) {π : Kˣ} (hπ : (π : K) = f p) {l l' : Fin t.rank → ℤ}
    (hl' : l' ∈ D.dominantCocharacters) {u : D.points K} (hu : u ∈ D.positivePoints K)
    (h : D.torusPoints K (fun i ↦ π ^ l i) * u ∈
      DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ l' i) (ψ).range (ψ).range) :
    D.DominanceLE l l' := by
  obtain ⟨m, hm, y, hy, z, hyz⟩ := D.exists_torusPoints_zpow_mul_map_eq hl' h
  refine DominanceLE.trans (fun χ hχ ↦ ?_) hm
  obtain ⟨n, η, hn, hη, hsum⟩ := D.exists_nsmul_eq_sum_zsmul_coordinateWeight hχ
  -- Compare the minors of the two sides on the weight vectors of degree at least `c`.
  have key (c : ℤ) : l ⬝ᵥ D.levelWeight η c ≤ m ⬝ᵥ D.levelWeight η c := by
    refine le_of_zpow_mul_map_eq hp hπ (D.isUnit_levelMinor c hη hy) (b := D.levelMinor η c z) ?_
    have h := congrArg (D.levelMinor η c) hyz
    rw [← mul_assoc, D.levelMinor_mul_of_mem_positivePoints c hη _ hu, levelMinor_torusPoints_mul,
      levelMinor_mul_torusPoints, levelMinor_map, levelMinor_map, torusCharacter_zpow,
      torusCharacter_zpow] at h
    exact h
  -- Sum over all `c`.
  have hcake := (AddSubmonoid.nonneg ℤ).sum_zsmul_mem_of_forall_sum_filter_le_mem Finset.univ
    (d := fun j ↦ (m - l) ⬝ᵥ D.coordinateWeight j) (w := fun j ↦ η (D.weight j))
    (fun c ↦ by
      rw [← dotProduct_sum, AddSubmonoid.mem_nonneg, sub_dotProduct, sub_nonneg]
      exact key c)
    (by rw [← dotProduct_sum, sum_coordinateWeight, dotProduct_zero, neg_zero]; exact zero_mem _)
  simp only [← dotProduct_smul] at hcake
  rw [← dotProduct_sum, ← hsum, AddSubmonoid.mem_nonneg, dotProduct_smul, sub_dotProduct,
    nsmul_eq_mul] at hcake
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hcake (by positivity))

/-- **Double cosets and the dominance order.** Let `f : O →+* K` be an injective homomorphism of
commutative rings and `π` a unit of `K` that is the image of a nonunit of `O`. If `l'` is a dominant
cocharacter and `π^l u`, with `u ∈ U(K)`, lies in the double coset of `π^l'` for the image of
`𝒢(O)`, then `l` is below `l'` in the dominance order. -/
theorem dominanceLE_of_torusPoints_zpow_mul_mem_doubleCoset (hf : Function.Injective f) {p : O}
    (hp : ¬IsUnit p) {π : Kˣ} (hπ : (π : K) = f p) {l l' : Fin t.rank → ℤ}
    (hl' : l' ∈ D.dominantCocharacters) {u : D.points K} (hu : u ∈ D.positivePoints K)
    (h : D.torusPoints K (fun i ↦ π ^ l i) * u ∈
      DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ l' i) (ψ).range (ψ).range) :
    D.DominanceLE l l' := by
  -- Localize `O` and `K` at a maximal ideal of `O` containing `p`.
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits hp
  let e := algebraMap O (Localization.AtPrime m)
  let e' := algebraMap K (Localization (m.primeCompl.map f))
  let F : Localization.AtPrime m →+* Localization (m.primeCompl.map f) :=
    IsLocalization.map _ f m.primeCompl.le_comap_map
  have hF : F.comp e = e'.comp f := IsLocalization.map_comp _
  have := (IsLocalization.map_injective_of_injective m.primeCompl (Localization.AtPrime m)
    (Localization (m.primeCompl.map f)) hf).nontrivial
  have hpe : ¬IsUnit (e p) := by
    rwa [IsLocalization.AtPrime.isUnit_to_map_iff _ m, Ideal.mem_primeCompl_iff, not_not]
  have hπ' : (Units.map (e' : K →* Localization (m.primeCompl.map f)) π).val = F (e p) := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, hπ, ← RingHom.comp_apply, ← RingHom.comp_apply, hF]
  let κ := (D.pointsPresentation K).map (D.pointsPresentation _) e'
  let ε := (D.pointsPresentation O).map (D.pointsPresentation _) e
  let Φ := (D.pointsPresentation _).map (D.pointsPresentation _) F
  have hcomp (g : D.points O) : κ (ψ g) = Φ (ε g) := by
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
      ← (D.pointsPresentation O).map_comp (D.pointsPresentation _),
      ← (D.pointsPresentation O).map_comp (D.pointsPresentation _), hF]
  have hT (l : Fin t.rank → ℤ) : κ (D.torusPoints K fun i ↦ π ^ l i) =
      D.torusPoints _ fun i ↦ Units.map (e' : K →* _) π ^ l i := by
    rw [map_torusPoints]
    simp only [RingHom.toMonoidHom_eq_coe, map_zpow]
  refine D.dominanceLE_of_isLocalRing hpe hπ' hl' (D.map_positivePoints_le e' ⟨u, hu, rfl⟩) ?_
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨k', rfl⟩, h⟩ := DoubleCoset.mem_doubleCoset.mp h
  refine DoubleCoset.mem_doubleCoset.mpr ⟨_, ⟨ε k, rfl⟩, _, ⟨ε k', rfl⟩, ?_⟩
  rw [← hT, ← hT, ← hcomp, ← hcomp, ← map_mul, ← map_mul, ← map_mul, h]

/-- Conjugation by `π^l`, for a dominant cocharacter `l`, maps the integral points of `U` to
integral points. -/
theorem torusPoints_zpow_mul_map_mul_inv_mem_range {p : O} {π : Kˣ} (hπ : (π : K) = f p)
    {l : Fin t.rank → ℤ} (hl : l ∈ D.dominantCocharacters) {u : D.points O}
    (hu : u ∈ D.positivePoints O) :
    D.torusPoints K (fun i ↦ π ^ l i) * ψ u * (D.torusPoints K fun i ↦ π ^ l i)⁻¹ ∈ (ψ).range := by
  have hle : D.positivePoints O ≤ (ψ).range.comap
      ((MulAut.conj (D.torusPoints K fun i ↦ π ^ l i)).toMonoidHom.comp ψ) := by
    refine D.positivePoints_le_iff.mpr fun γ hγ v ↦ ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (D.dotProduct_nonneg_of_mem_dominantCocharacters hl (χ := D.coordinateRoot γ) (by
        rw [weightLatticeEmbedding_coordinateRoot]
        exact root_mem_posRootCone_of_mem_posRoots _ _ (t.posRoots_rationalRootSystem ht ▸ hγ)))
    refine ⟨D.rootSubgroupPoints γ O (.ofAdd (p ^ n * v.toAdd)), ?_⟩
    rw [MonoidHom.comp_apply, D.map_rootSubgroupPoints, D.map_rootSubgroupPoints,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, torusPoints_conj_rootSubgroupPoints,
      torusCharacter_zpow, ← dotProduct, hn, zpow_natCast, Units.val_pow_eq_pow_val, hπ,
      toAdd_ofAdd, map_mul, map_pow]
  exact hle hu

/-- **The double coset of `π^l` meets `π^l U(K)` in the trivial coset.** Let `O` be a local ring,
and `l` a dominant cocharacter. For `u ∈ U(K)`, the point `π^l u` lies in the double coset of `π^l`
for the image of `𝒢(O)` exactly when `π^l u π^{-l}` comes from a point of `𝒢(O)`. -/
theorem torusPoints_zpow_mul_mem_doubleCoset_self_iff [IsLocalRing O] (hf : Function.Injective f)
    {p : O} (hp : ¬IsUnit p) {π : Kˣ} (hπ : (π : K) = f p) {l : Fin t.rank → ℤ}
    (hl : l ∈ D.dominantCocharacters) {u : D.points K} (hu : u ∈ D.positivePoints K) :
    D.torusPoints K (fun i ↦ π ^ l i) * u ∈
        DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ l i) (ψ).range (ψ).range ↔
      D.torusPoints K (fun i ↦ π ^ l i) * u * (D.torusPoints K fun i ↦ π ^ l i)⁻¹ ∈ (ψ).range := by
  have := hf.nontrivial
  constructor
  swap
  · exact fun ⟨k, hk⟩ ↦ DoubleCoset.mem_doubleCoset.mpr ⟨_, ⟨k, rfl⟩, 1, one_mem _, by simp [hk]⟩
  intro h
  obtain ⟨m, hm, y, hy, z, hyz⟩ := D.exists_torusPoints_zpow_mul_map_eq hl h
  -- Compare the leading weight-block minors. First `m = l`, and then `z` is in the big cell.
  have key (a : Fin (Nat.card (Set.range D.weight))) :
      (π ^ (m ⬝ᵥ D.weightLatticeBasis.repr (D.leadingBlockWeight a)) : Kˣ) *
        f (D.leadingBlockMinor a y) = f (D.leadingBlockMinor a z) *
          (π ^ (l ⬝ᵥ D.weightLatticeBasis.repr (D.leadingBlockWeight a)) : Kˣ) := by
    have h := congrArg (D.leadingBlockMinor a) hyz
    rw [← mul_assoc, D.leadingBlockMinor_mul_of_mem_positivePoints a _ hu,
      leadingBlockMinor_torusPoints_mul, leadingBlockMinor_mul_torusPoints, leadingBlockMinor_map,
      leadingBlockMinor_map, torusCharacter_zpow, torusCharacter_zpow] at h
    exact h
  have hyu := D.mem_range_bigCellMul_iff_forall_isUnit_leadingBlockMinor.mp hy
  obtain rfl : m = l := D.eq_of_forall_dotProduct_leadingBlockWeight_eq fun a ↦ le_antisymm
    (hm _ (D.weightLatticeEmbedding_leadingBlockWeight_nonneg a))
    (le_of_zpow_mul_map_eq hp hπ (hyu a) (key a))
  have hz : z ∈ Set.range (D.bigCellMul O) :=
    D.mem_range_bigCellMul_iff_forall_isUnit_leadingBlockMinor.mpr fun a ↦ by
      have h := key a
      rw [mul_comm, Units.mul_left_inj] at h
      exact hf h ▸ hyu a
  obtain ⟨v₁, hv₁, s₁, u₁, hu₁, rfl⟩ := D.mem_range_bigCellMul_iff.mp hy
  obtain ⟨v₂, hv₂, s₂, u₂, hu₂, rfl⟩ := D.mem_range_bigCellMul_iff.mp hz
  -- Compare the factors of the two sides in `U⁻ T U`.
  obtain ⟨v, hv, hTv⟩ := D.exists_mem_subsystemPoints_torusPoints_mul_eq
    ((D.negativePoints_def K).le (D.map_negativePoints_le f ⟨v₁, hv₁, rfl⟩)) fun i ↦ π ^ m i
  obtain ⟨u', hu', hTu⟩ := D.exists_mem_subsystemPoints_mul_torusPoints_eq
    ((D.positivePoints_def K).le (D.map_positivePoints_le f ⟨u₂, hu₂, rfl⟩)) fun i ↦ π ^ m i
  rw [← negativePoints_def] at hv
  rw [← positivePoints_def] at hu'
  obtain ⟨r₁, hr₁⟩ : ∃ r, ψ (D.torusPoints O s₁) = D.torusPoints K r := ⟨_, D.map_torusPoints f s₁⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, ψ (D.torusPoints O s₂) = D.torusPoints K r := ⟨_, D.map_torusPoints f s₂⟩
  replace hyz : v * D.torusPoints K ((fun i ↦ π ^ m i) * r₁) * ψ u₁ =
      ψ v₂ * D.torusPoints K (r₂ * fun i ↦ π ^ m i) * (u' * u) := by
    simp only [map_mul ψ, hr₁, hr₂, ← mul_assoc, hTv] at hyz
    rw [mul_assoc _ (ψ u₂), hTu] at hyz
    simpa only [map_mul, mul_assoc] using hyz
  obtain ⟨-, -, hu₁u⟩ := D.eq_of_negativePoints_mul_torusPoints_mul_positivePoints_eq hv
    (D.map_negativePoints_le f ⟨v₂, hv₂, rfl⟩) (D.map_positivePoints_le f ⟨u₁, hu₁, rfl⟩)
    (mul_mem hu' hu) hyz
  obtain ⟨k, hk⟩ := D.torusPoints_zpow_mul_map_mul_inv_mem_range hπ hl hu₁
  refine ⟨u₂⁻¹ * k, ?_⟩
  rw [map_mul, hk, hu₁u, map_inv, inv_mul_eq_iff_eq_mul]
  simp only [← mul_assoc, hTu]

end RingHom

end TauCeti.DynkinType.ChevalleyDatum
