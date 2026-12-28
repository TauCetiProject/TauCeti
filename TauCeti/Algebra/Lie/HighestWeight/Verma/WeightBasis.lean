/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Verma.Flag
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.HighestWeight.Weight.Verma
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Restriction
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Span.Triangular

/-!
# Weight bases of modules with Verma flags

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, with a splitting Cartan subalgebra `H`, a base `b` of its root system and the
corresponding negative nilradical `n⁻`. A Verma module `M(λ)` is a free `U(n⁻)`-module of rank
one on its canonical generator, a weight vector of weight `λ`. This file shows that a module with a
Verma flag is free over `U(n⁻)` on weight vectors, one of weight `λ` for each factor `M(λ)`, when it
is the sum of its weight spaces. It then gives a criterion for a family of weight vectors in such a
module to be another `U(n⁻)`-basis.

The criterion rests on a triangularity. Let `e` be a `U(n⁻)`-basis of weight vectors, of weights
`μ i`. Reading the `j`-th coordinate in `M(μ j) ≅ U(n⁻)` preserves weights, so a weight vector of
weight `χ` has a nonzero `j`-th coordinate only if `χ ≤ μ j` in the dominance order
`RootPairing.rootLE` (`μ j - χ` lies in the positive root cone), and its
coordinate at a basis vector of the same weight is a scalar, since the top weight space of `M(μ j)`
is a line. A family `v` with `v i` of weight `μ i` is therefore triangular with respect to `e` for
the dominance order of the weights, with scalar diagonal blocks, and
`Submodule.span_range_eq_top_of_triangular` shows that it spans. Having as many vectors as the
basis `e`, it is then a basis, `U(n⁻)` being Noetherian.

The `U(n⁻)`-module structures are arbitrary instances, tied to the action of `L` by hypotheses:
`a • m = map incl a • m` for a `U(L)`-module, and `ι x • m = ⁅x, m⁆` for `x ∈ n⁻`
(`TauCeti.UniversalEnvelopingAlgebra.ι_smul_eq_lie_of_smul_eq_map_smul` derives the second from
the first).

## Main definitions

* `Module.Basis.ofWeightVectors`: let `e` be a finite `U(n⁻)`-basis of weight vectors, of weights
  `μ i`. A family `v` with `v i` of weight `μ i` is a `U(n⁻)`-basis as soon as no `v i` lies in
  the `U(n⁻)`-span of the `v j` with `j ≠ i` and `μ i ≤ μ j` in the dominance order.

## Main results

* `TauCeti.HasVermaFlag.exists_basis_mem_weightSpace`: a module which is the sum of its weight
  spaces and has a Verma flag with factors `M(μ i)` has a `U(n⁻)`-basis `e` with `e i` of weight
  `μ i`.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§3.7, 6.1.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module Submodule

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base}

local notation "U" => _root_.UniversalEnvelopingAlgebra K L
local notation "U⁻" => _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)

variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Module (_root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) M]
  [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) M]

/-! ### Coordinates in a weight basis -/

section Coordinates

variable {ι : Type*}

variable (b) in
/-- The `j`-th coordinate for a `U(n⁻)`-basis, read in the Verma module `M(lam)` through the
isomorphism `U(n⁻) ≃ M(lam)`. -/
private noncomputable def vermaCoord (e : Basis ι U⁻ M) (j : ι) (lam : Dual K H) :
    M →ₗ[U⁻] VermaModule b lam :=
  (universalEnvelopingEquivVermaModule b lam).toLinearMap ∘ₗ e.coord j

omit [Module K M] [LieRingModule L M] [LieModule K L M]
  [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) M] in
private theorem vermaCoord_apply (e : Basis ι U⁻ M) (j : ι) (lam : Dual K H) (m : M) :
    vermaCoord b e j lam m = universalEnvelopingEquivVermaModule b lam (e.repr m j) :=
  rfl

/-- For a `U(n⁻)`-basis of weight vectors `e i`, of weights `μ i`, the `j`-th coordinate read in
`M(μ j)` preserves weights: it commutes with the Cartan subalgebra on the basis vectors, hence
everywhere. -/
private theorem vermaCoord_mem_weightSpace
    (hM : ∀ (x : negativeNilradical H b) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅(x : L), m⁆)
    (e : Basis ι U⁻ M) {μ : ι → Dual K H} (he : ∀ i, e i ∈ weightSpace M (μ i : H → K)) (j : ι)
    {χ : H → K} {m : M} (hm : m ∈ weightSpace M χ) :
    vermaCoord b e j (μ j) m ∈ weightSpace (VermaModule b (μ j)) χ := by
  classical
  rw [mem_weightSpace] at hm ⊢
  intro h
  have he' (i : ι) : ⁅(h : L), e i⁆ = μ i h • e i := by
    rw [← LieSubalgebra.coe_bracket_of_module, (mem_weightSpace _ _).mp (he i) h]
  -- `n⁻` acts on `M(μ j)` through the bracket, and `h` normalizes `n⁻`, a sum of root spaces.
  have hcomm := (vermaCoord b e j (μ j)).map_lie_of_span_eq_top hM
    (UniversalEnvelopingAlgebra.ι_smul_eq_lie_of_smul_eq_map_smul
      (UniversalEnvelopingAlgebra.cyclicModule_ι_smul _) (LieSubalgebra.smul_cyclicModule _))
    e.span_eq (fun x hx ↦ (mem_negativeNilradical H b _).mpr <| LieSubmodule.lie_mem _ (x := h)
      ((mem_negativeNilradical H b _).mp hx)) (s := Set.range e) ?_ m
  · rw [LieSubalgebra.coe_bracket_of_module, ← hcomm, ← LieSubalgebra.coe_bracket_of_module, hm h,
      LinearMap.map_smul_of_tower]
  rintro _ ⟨i, rfl⟩
  rw [he', LinearMap.map_smul_of_tower, vermaCoord_apply, Basis.repr_self,
    Finsupp.single_apply]
  split_ifs with hij
  · subst hij
    rw [universalEnvelopingEquivVermaModule_one, lie_vermaGenerator_eq_smul]
  · rw [map_zero, lie_zero, smul_zero]

/-- A weight vector of weight `χ` has a nonzero coordinate at a basis vector of weight `μ j` only if
`χ ≤ μ j` in the dominance order, that is, `μ j - χ` lies in the positive root cone. -/
private theorem rootLE_of_repr_ne_zero
    (hM : ∀ (x : negativeNilradical H b) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅(x : L), m⁆)
    (e : Basis ι U⁻ M) {μ : ι → Dual K H} (he : ∀ i, e i ∈ weightSpace M (μ i : H → K))
    {χ : Dual K H} {m : M} (hm : m ∈ weightSpace M (χ : H → K)) {j : ι} (hj : e.repr m j ≠ 0) :
    (IsKilling.rootSystem H).rootLE b χ (μ j) := by
  rw [RootPairing.rootLE_iff_sub_mem_posRootCone]
  refine sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
    (isHighestWeightVector_vermaGenerator b (μ j))
    (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top _)
    fun h0 ↦ hj ?_
  have h1 := (LieSubmodule.eq_bot_iff _).mp h0 _
    (weightSpace_le_genWeightSpace _ _ (vermaCoord_mem_weightSpace hM e he j hm))
  rwa [vermaCoord_apply, LinearEquiv.map_eq_zero_iff] at h1

/-- The coordinate of a weight vector at a basis vector of the same weight is a scalar, the top
weight space of a Verma module being a line. -/
private theorem exists_repr_eq_algebraMap
    (hM : ∀ (x : negativeNilradical H b) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅(x : L), m⁆)
    (e : Basis ι U⁻ M) {μ : ι → Dual K H} (he : ∀ i, e i ∈ weightSpace M (μ i : H → K)) {j : ι}
    {m : M} (hm : m ∈ weightSpace M (μ j : H → K)) : ∃ c : K, e.repr m j = algebraMap K U⁻ c := by
  have h1 := weightSpace_le_genWeightSpace _ _ (vermaCoord_mem_weightSpace hM e he j hm)
  rw [← LieSubmodule.mem_toSubmodule,
    genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top
      (isHighestWeightVector_vermaGenerator b (μ j))
      (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top _),
    Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, (universalEnvelopingEquivVermaModule b (μ j)).injective ?_⟩
  rw [← vermaCoord_apply, ← hc, universalEnvelopingEquivVermaModule_apply, AlgHom.commutes,
    algebraMap_smul]

end Coordinates

/-! ### The basis criterion -/

section Criterion

variable {ι : Type*} [Finite ι]

/-- Weight vectors `v i`, of the weights `μ i` of a `U(n⁻)`-basis `e` of weight vectors, span over
`U(n⁻)` as soon as no `v i` lies in the span of the `v j` with `j ≠ i` and `μ i ≤ μ j` in the
dominance order: for that order, `v` is triangular with respect to `e`, with scalar diagonal
blocks. -/
private theorem span_range_eq_top_of_notMem_span
    (hM : ∀ (x : negativeNilradical H b) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅(x : L), m⁆)
    (e : Basis ι U⁻ M) {μ : ι → Dual K H} (he : ∀ i, e i ∈ weightSpace M (μ i : H → K))
    {v : ι → M} (hv : ∀ i, v i ∈ weightSpace M (μ i : H → K))
    (hv' : ∀ i, v i ∉
      span U⁻ (v '' {j | j ≠ i ∧ (IsKilling.rootSystem H).rootLE b (μ i) (μ j)})) :
    span U⁻ (Set.range v) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  -- The dominance order `RootPairing.rootLE` of the weights, as a preorder.
  let dominance : Preorder (Dual K H) :=
    { le := (IsKilling.rootSystem H).rootLE b
      le_refl := (IsKilling.rootSystem H).rootLE_refl b
      le_trans := fun _ _ _ ↦ (IsKilling.rootSystem H).rootLE_trans b }
  -- In `dominance`, `μ i ≤ μ j` is `rootLE b (μ i) (μ j)`, the form of `hv'` and of `hle` below.
  refine span_range_eq_top_of_triangular (K := K) (f := μ) e.span_eq (fun i ↦ ?_) hv'
  refine ⟨∑ j with μ j = μ i, e.repr (v i) j • e j, sum_mem fun j hj ↦ ?_, ?_⟩
  · have hj := (Finset.mem_filter.mp hj).2
    obtain ⟨c, hc⟩ := exists_repr_eq_algebraMap hM e he (j := j) (by rw [hj]; exact hv i)
    rw [hc, algebraMap_smul]
    exact smul_mem _ _ (subset_span ⟨j, hj, rfl⟩)
  have hsplit : v i - ∑ j with μ j = μ i, e.repr (v i) j • e j =
      ∑ j with ¬μ j = μ i, e.repr (v i) j • e j := by
    rw [sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not, e.sum_repr]
  rw [hsplit]
  refine sum_mem fun j hj ↦ ?_
  obtain h0 | h0 := eq_or_ne (e.repr (v i) j) 0
  · rw [h0, zero_smul]
    exact zero_mem _
  have hle := rootLE_of_repr_ne_zero hM e he (hv i) h0
  have hlt : μ i < μ j := lt_of_le_not_ge hle fun hge ↦
    (Finset.mem_filter.mp hj).2 ((IsKilling.rootSystem H).rootLE_antisymm b hle hge).symm
  exact smul_mem _ _ (subset_span ⟨j, hlt, rfl⟩)

/-- Weight vectors as in `TauCeti.span_range_eq_top_of_notMem_span` are linearly independent over
`U(n⁻)`: they are as many as the vectors of the basis `e` and span, and `U(n⁻)` is Noetherian. -/
private theorem linearIndependent_of_notMem_span
    (hM : ∀ (x : negativeNilradical H b) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅(x : L), m⁆)
    (e : Basis ι U⁻ M) {μ : ι → Dual K H} (he : ∀ i, e i ∈ weightSpace M (μ i : H → K))
    {v : ι → M} (hv : ∀ i, v i ∈ weightSpace M (μ i : H → K))
    (hv' : ∀ i, v i ∉
      span U⁻ (v '' {j | j ≠ i ∧ (IsKilling.rootSystem H).rootLE b (μ i) (μ j)})) :
    LinearIndependent U⁻ v := by
  have := Fintype.ofFinite ι
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    (span_range_eq_top_of_notMem_span hM e he hv hv').ge (finrank_eq_card_basis e).symm

/-- **A criterion for weight vectors to form a `U(n⁻)`-basis.** Let `e` be a `U(n⁻)`-basis of `M`
made of weight vectors `e i`, of weights `μ i`, and let each `v i` be a weight vector of weight
`μ i`. If no `v i` lies in the `U(n⁻)`-span of the `v j` with `j ≠ i` and `μ i ≤ μ j` in the
dominance order `RootPairing.rootLE`, that is, with `μ j - μ i` in the positive root cone, then `v`
is a `U(n⁻)`-basis of `M` (`Module.Basis.coe_ofWeightVectors`). The
weights need not be distinct. The family `v` spans, being triangular with respect to `e` for the
dominance order of the weights, with scalar diagonal blocks; it is then linearly independent,
`U(n⁻)` being Noetherian. -/
noncomputable def _root_.Module.Basis.ofWeightVectors (e : Basis ι U⁻ M)
    (hM : ∀ (x : negativeNilradical H b) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅(x : L), m⁆)
    {μ : ι → Dual K H} (he : ∀ i, e i ∈ weightSpace M (μ i : H → K))
    {v : ι → M} (hv : ∀ i, v i ∈ weightSpace M (μ i : H → K))
    (hv' : ∀ i, v i ∉
      span U⁻ (v '' {j | j ≠ i ∧ (IsKilling.rootSystem H).rootLE b (μ i) (μ j)})) :
    Basis ι U⁻ M :=
  .mk (linearIndependent_of_notMem_span hM e he hv hv')
    (span_range_eq_top_of_notMem_span hM e he hv hv').ge

/-- The basis `Module.Basis.ofWeightVectors` is the family `v`. -/
@[simp]
theorem _root_.Module.Basis.coe_ofWeightVectors (e : Basis ι U⁻ M)
    (hM : ∀ (x : negativeNilradical H b) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅(x : L), m⁆)
    {μ : ι → Dual K H} (he : ∀ i, e i ∈ weightSpace M (μ i : H → K))
    {v : ι → M} (hv : ∀ i, v i ∈ weightSpace M (μ i : H → K))
    (hv' : ∀ i, v i ∉
      span U⁻ (v '' {j | j ≠ i ∧ (IsKilling.rootSystem H).rootLE b (μ i) (μ j)})) :
    ⇑(e.ofWeightVectors hM he hv hv') = v :=
  Basis.coe_mk _ _

end Criterion

/-! ### The weight basis of a module with a Verma flag -/

section Flag

variable [Module (_root_.UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K L) M]

omit [Module (_root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) M]
  [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) M] in
/-- A subquotient `Q / P` of `M` isomorphic to `M(lam)` has a lift of the canonical generator of
`M(lam)` which is a weight vector of weight `lam`, when `M` is the sum of its weight spaces: the
components of another weight of any lift lie in `P`. -/
private theorem exists_mem_weightSpace_mk_eq_vermaGenerator
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅x, m⁆)
    (hW : ⨆ χ : Dual K H, weightSpace M (χ : H → K) = ⊤) {P Q : Submodule U M} (hPQ : P ≤ Q)
    {lam : Dual K H} (e : Q.Subquotient P ≃ₗ[U] VermaModule b lam) :
    ∃ m : Q, (m : M) ∈ weightSpace M (lam : H → K) ∧
      e (Submodule.Quotient.mk m) = vermaGenerator b lam := by
  classical
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (e.symm (vermaGenerator b lam))
  have hq' : (q : M) ∈ ⨆ χ : Dual K H, (weightSpace M (χ : H → K)).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, hW]
    exact mem_top
  obtain ⟨f, hf, hfq⟩ := (mem_iSup_iff_exists_finsupp _ _).mp hq'
  have hP (y : H) :
      Set.MapsTo (toEnd K H M y) (P.restrictScalars K) (P.restrictScalars K) := fun m hm ↦ by
    have := P.smul_mem (_root_.UniversalEnvelopingAlgebra.ι K (y : L)) hm
    rwa [hM, ← LieSubalgebra.coe_bracket_of_module] at this
  -- The components of `q` of a weight other than `lam` lie in `P`.
  have hne (χ : Dual K H) (hχ : χ ∈ f.support) (hχlam : χ ≠ lam) : f χ ∈ P := by
    obtain ⟨h, hh⟩ : ∃ h : H, χ h ≠ lam h := not_forall.mp fun h ↦ hχlam (LinearMap.ext h)
    -- `ι h - lam h` kills the class of `q`, the canonical generator of `M(lam)`.
    have h1 : (_root_.UniversalEnvelopingAlgebra.ι K (h : L) - algebraMap K U (lam h)) •
        vermaGenerator b lam = 0 := by
      rw [sub_smul, algebraMap_smul, UniversalEnvelopingAlgebra.cyclicModule_ι_smul,
        lie_vermaGenerator_eq_smul, sub_self]
    have h0 : (_root_.UniversalEnvelopingAlgebra.ι K (h : L) - algebraMap K U (lam h)) • (q : M) ∈
        P := by
      rw [← Submodule.coe_smul, ← Submodule.Subquotient.mk_eq_zero_iff, Submodule.Quotient.mk_smul,
        hq, ← map_smul, h1, map_zero]
    have hsum : ∑ χ' ∈ f.support, (χ' h - lam h) • f χ' ∈ P.restrictScalars K := by
      rw [Submodule.restrictScalars_mem]
      convert h0 using 1
      rw [← hfq, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun χ' _ ↦ ?_
      rw [sub_smul, sub_smul, algebraMap_smul, hM, ← LieSubalgebra.coe_bracket_of_module,
        (mem_weightSpace _ _).mp (hf χ') h]
    have := (P.restrictScalars K).mem_of_sum_mem_iInf_eigenspace hP
      (g := fun χ : Dual K H ↦ ⇑χ) DFunLike.coe_injective.injOn
      (fun χ' _ ↦ smul_mem _ _ (hf χ')) hsum hχ
    exact (smul_mem_iff _ (sub_ne_zero.mpr hh)).mp this
  set m := ∑ χ ∈ f.support with χ = lam, f χ
  have hd : ∑ χ ∈ f.support with χ ≠ lam, f χ ∈ P :=
    sum_mem fun χ hχ ↦ hne χ (Finset.mem_filter.mp hχ).1 (Finset.mem_filter.mp hχ).2
  have hmq : m + ∑ χ ∈ f.support with χ ≠ lam, f χ = q := by
    rw [Finset.sum_filter_add_sum_filter_not, ← hfq, Finsupp.sum]
  have hmQ : m ∈ Q := by
    rw [eq_sub_of_add_eq hmq]
    exact sub_mem q.property (hPQ hd)
  refine ⟨⟨m, hmQ⟩, sum_mem fun χ hχ ↦ ?_, ?_⟩
  · obtain rfl := (Finset.mem_filter.mp hχ).2
    exact hf χ
  have hmk : (Submodule.Quotient.mk ⟨m, hmQ⟩ : Q.Subquotient P) = Submodule.Quotient.mk q := by
    rw [Submodule.Subquotient.mk_eq_mk_iff, Submodule.coe_mk,
      show m - (q : M) = -∑ χ ∈ f.support with χ ≠ lam, f χ by rw [← hmq]; abel]
    exact neg_mem hd
  rw [hmk, hq, LinearEquiv.apply_symm_apply]

omit [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) M] in
/-- The inductive form of `TauCeti.HasVermaFlag.exists_basis_mem_weightSpace`: a submodule with a
Verma flag has, over `U(n⁻)`, linearly independent weight vectors spanning it, one of weight `lam`
for each factor `M(lam)`. -/
private theorem exists_linearIndependent_of_hasFiltrationFactors
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅x, m⁆)
    (hn : ∀ (a : U⁻) (m : M),
      a • m = UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl a • m)
    (hW : ⨆ χ : Dual K H, weightSpace M (χ : H → K) = ⊤) {N : Submodule U M}
    {s : Multiset (Dual K H)} (hN : N.HasFiltrationFactors (VermaModule b) s) :
    ∃ (n : ℕ) (ν : Fin n → Dual K H) (w : Fin n → M), Finset.univ.val.map ν = s ∧
      (∀ k, w k ∈ N) ∧ (∀ k, w k ∈ weightSpace M (ν k : H → K)) ∧ LinearIndependent U⁻ w ∧
      ∀ x ∈ N, x ∈ span U⁻ (Set.range w) := by
  induction hN with
  | bot =>
    refine ⟨0, Fin.elim0, Fin.elim0, by simp, fun k ↦ k.elim0, fun k ↦ k.elim0,
      linearIndependent_empty_type, fun x hx ↦ ?_⟩
    rw [(mem_bot _).mp hx]
    exact zero_mem _
  | @step P Q s lam _ hPQ e ih =>
    obtain ⟨n, ν, w, hν, hwP, hww, hli, hspan⟩ := ih
    obtain ⟨⟨m, hmQ⟩, hm, hme⟩ := exists_mem_weightSpace_mk_eq_vermaGenerator hM hW hPQ e
    -- Under `Q / P ≃ M(lam) ≃ U(n⁻)`, the class of `a • m` is `a`.
    have hsmul (a : U⁻) : e (Submodule.Quotient.mk
        (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl a • (⟨m, hmQ⟩ : Q))) =
        universalEnvelopingEquivVermaModule b lam a := by
      rw [Submodule.Quotient.mk_smul, map_smul, hme, universalEnvelopingEquivVermaModule_apply]
    have hspanP (y : M) (hy : y ∈ span U⁻ (Set.range w)) : y ∈ P := by
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hwP k
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul a y _ hy => rw [hn]; exact P.smul_mem _ hy
    refine ⟨n + 1, Fin.cons lam ν, Fin.cons m w, by simp [← hν, List.ofFn_succ],
      Fin.forall_fin_succ.mpr ⟨by simpa using hmQ, fun k ↦ by simpa using hPQ (hwP k)⟩,
      Fin.forall_fin_succ.mpr ⟨by simpa using hm, fun k ↦ by simpa using hww k⟩,
      hli.finCons' m w fun c y hy hcy ↦ ?_, fun x hx ↦ ?_⟩
    · -- `c • m` lies in `P`, so its class vanishes, and so does `c`.
      have hc : ((UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl c •
          (⟨m, hmQ⟩ : Q) : Q) : M) ∈ P := by
        rw [Submodule.coe_smul, Submodule.coe_mk, ← hn, eq_neg_of_add_eq_zero_left hcy]
        exact neg_mem (hspanP y hy)
      rw [← Submodule.Subquotient.mk_eq_zero_iff] at hc
      have h1 := hsmul c
      rw [hc, map_zero] at h1
      exact (universalEnvelopingEquivVermaModule b lam).map_eq_zero_iff.mp h1.symm
    · -- `x - a • m` lies in `P` for the `a` whose class is that of `x`.
      set a := (universalEnvelopingEquivVermaModule b lam).symm (e (Submodule.Quotient.mk ⟨x, hx⟩))
      have h1 : e (Submodule.Quotient.mk
          (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl a • (⟨m, hmQ⟩ : Q))) =
          e (Submodule.Quotient.mk ⟨x, hx⟩) := by
        rw [hsmul, LinearEquiv.apply_symm_apply]
      rw [e.injective.eq_iff, Submodule.Subquotient.mk_eq_mk_iff, Submodule.coe_smul,
        Submodule.coe_mk, ← hn] at h1
      rw [Fin.range_cons, mem_span_insert]
      exact ⟨a, x - a • m, hspan _ (by simpa using neg_mem h1), by abel⟩

omit [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) M] in
/-- **A module with a Verma flag is free over `U(n⁻)` on weight vectors.** Let `M` be a
`U(L)`-module which is the sum of its weight spaces, with a Verma flag whose factors are the Verma
modules `M(μ i)`. Then `M` has a `U(n⁻)`-basis `e` with `e i` a weight vector of weight `μ i`:
each factor `M(μ i)` is free of rank one over `U(n⁻)` on its canonical generator, which lifts to a
weight vector of `M`. -/
theorem HasVermaFlag.exists_basis_mem_weightSpace {ι : Type*} [Fintype ι] {μ : ι → Dual K H}
    (h : HasVermaFlag b M (Finset.univ.val.map μ))
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅x, m⁆)
    (hn : ∀ (a : U⁻) (m : M),
      a • m = UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl a • m)
    (hW : ⨆ χ : Dual K H, weightSpace M (χ : H → K) = ⊤) :
    ∃ e : Basis ι U⁻ M, ∀ i, e i ∈ weightSpace M (μ i : H → K) := by
  obtain ⟨n, ν, w, hν, -, hw, hli, hspan⟩ :=
    exists_linearIndependent_of_hasFiltrationFactors hM hn hW h
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq hν.symm
  refine ⟨(Basis.mk hli fun x _ ↦ hspan x mem_top).reindex σ.symm, fun i ↦ ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, Basis.mk_apply, ← hσ]
  exact hw (σ i)

end Flag

end TauCeti
