/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.LinearAlgebra.Basis.CoordAddSubgroup
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Algebra.Module.ZLattice.Coordinates
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Module.CompactQuotient
import TauCeti.Topology.Algebra.Module.DiscreteSubgroup

/-!
# Closed subgroups of a finite-dimensional real space

A closed additive subgroup `H` of a finite-dimensional real normed space `E` is, in the coordinates
of a suitable basis, the set of vectors with arbitrary coordinates on a set `s` of indices, integer
coordinates on a disjoint set `t`, and zero coordinates elsewhere
(`AddSubgroup.exists_basis_of_isClosed`). Hence `H` is isomorphic to `ℝᵃ × ℤᵇ` and `E ⧸ H` to
`ℝᶜ × (ℝ/ℤ)ᵇ`, with `a + b + c = dim E`. The numbers are determined by `H`: `a` is the dimension of
the largest linear subspace `H.lineal ℝ` contained in `H`, and `a + b` is the dimension of the
span of `H`.

The basis is obtained by splitting off the subspace `V = H.lineal ℝ`. The trace of `H` on a
complement of `V` is closed and contains no line, so it is discrete, and a `ℤ`-basis of it is
linearly independent over `ℝ`.

## Main definitions

* `Module.Basis.coordAddSubgroupEquiv`: the subgroup with free coordinates on `s` and integer
  coordinates on `t` is `(s → ℝ) × (t → ℤ)`.
* `Module.Basis.quotientCoordAddSubgroupEquiv`: the quotient by it is
  `(↥(s ∪ t)ᶜ → ℝ) × (t → ℝ/ℤ)`.

## Main results

* `AddSubgroup.discreteTopology_iff_forall_smul_mem_imp_eq_zero`,
  `AddSubgroup.discreteTopology_iff_lineal_eq_bot`: a closed subgroup is discrete if and only if
  it contains no line through the origin.
* `AddSubgroup.exists_basis_of_isClosed`: the normal form of a closed subgroup.
* `AddSubgroup.exists_continuousAddEquiv_quotient_of_isClosed`: the isomorphism types of a closed
  subgroup and of the quotient by it.
* `AddSubgroup.compactSpace_quotient_iff_span_eq_top`: the quotient by a closed subgroup is compact
  if and only if the subgroup spans the space.

## References

* N. Bourbaki, *General Topology*, Chapter VII, § 1, no. 2, Theorem 2 (closed subgroups of `ℝⁿ`),
  and no. 5 (quotient groups of `ℝⁿ`).
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, § 9.
-/

public section

open Filter Topology Module Submodule

namespace Module.Basis

section Coordinates

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] (v : Basis ι ℝ E) {s t : Set ι}

/-- On `v.coordAddSubgroup s t`, rounding a coordinate with index in `t` does not change it. -/
private theorem intCast_round_repr (x : v.coordAddSubgroup s t) (i : t) :
    (round (v.repr x i) : ℝ) = v.repr x i := by
  obtain ⟨n, hn⟩ := (mem_coordAddSubgroup.1 x.property).1 i i.property
  rw [hn, round_intCast]

open scoped Classical in
/-- The vector of coordinates with the given values on `s` and `t`, and zero elsewhere. -/
private noncomputable def extendCoord (p : (s → ℝ) × (t → ℤ)) (i : ι) : ℝ :=
  if hs : i ∈ s then p.1 ⟨i, hs⟩ else if ht : i ∈ t then p.2 ⟨i, ht⟩ else 0

private theorem extendCoord_left (p : (s → ℝ) × (t → ℤ)) (i : s) : extendCoord p i = p.1 i := by
  simp [extendCoord]

private theorem extendCoord_right (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ)) (i : t) :
    extendCoord p i = p.2 i := by
  simp [extendCoord, hst.notMem_of_mem_right i.property]

private theorem extendCoord_of_notMem (p : (s → ℝ) × (t → ℤ)) {i : ι} (hi : i ∉ s ∪ t) :
    extendCoord p i = 0 := by
  rw [Set.mem_union, not_or] at hi
  simp [extendCoord, hi.1, hi.2]

private theorem continuous_extendCoord :
    Continuous (extendCoord : (s → ℝ) × (t → ℤ) → ι → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  unfold extendCoord
  split_ifs <;> fun_prop

private theorem symm_extendCoord_mem [Finite ι] (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ)) :
    v.equivFun.symm (extendCoord p) ∈ v.coordAddSubgroup s t := by
  simp only [mem_coordAddSubgroup, ← v.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact ⟨fun i hi ↦ ⟨p.2 ⟨i, hi⟩, extendCoord_right hst p ⟨i, hi⟩⟩,
    fun i hi ↦ extendCoord_of_notMem p hi⟩

variable (s t) in
/-- The coordinates outside `s ∪ t`, and the coordinates on `t` modulo `1`. -/
private noncomputable def coordQuotientMap :
    E →+ (↥(s ∪ t)ᶜ → ℝ) × (t → UnitAddCircle) where
  toFun x := (fun i ↦ v.repr x i, fun i ↦ (v.repr x i : UnitAddCircle))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

variable (s t) in
private theorem ker_coordQuotientMap : (v.coordQuotientMap s t).ker = v.coordAddSubgroup s t := by
  ext x
  have h (r : ℝ) : (r : UnitAddCircle) = 0 ↔ ∃ n : ℤ, r = n := by
    rw [AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  simp [coordQuotientMap, AddMonoidHom.mem_ker, funext_iff, h, and_comm]

end Coordinates

variable {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (v : Basis ι ℝ E)

/-- The coordinates of a finite basis of a real topological vector space are continuous. -/
private theorem continuous_repr_apply (i : ι) : Continuous fun x ↦ v.repr x i := by
  cases nonempty_fintype ι
  exact (continuous_apply i).comp v.equivFunL.continuous

/-- The subgroup with free coordinates on `s`, integer coordinates on `t` and zero coordinates
elsewhere is closed. -/
theorem isClosed_coordAddSubgroup (s t : Set ι) :
    IsClosed (v.coordAddSubgroup s t : Set E) := by
  have h : (v.coordAddSubgroup s t : Set E) =
      (⋂ i ∈ t, (fun x ↦ v.repr x i) ⁻¹' Set.range ((↑) : ℤ → ℝ)) ∩
        ⋂ i ∈ (s ∪ t)ᶜ, (fun x ↦ v.repr x i) ⁻¹' {0} := by
    ext x
    simp [eq_comm]
  rw [h]
  exact (isClosed_biInter fun i _ ↦
      Real.isClosed_range_intCast.preimage (v.continuous_repr_apply i)).inter
    (isClosed_biInter fun i _ ↦ isClosed_singleton.preimage (v.continuous_repr_apply i))

variable {s t : Set ι}

/-- For disjoint `s` and `t`, the subgroup with free coordinates on `s`, integer coordinates on `t`
and zero coordinates elsewhere is isomorphic to `(s → ℝ) × (t → ℤ)`, through the coordinates. -/
noncomputable def coordAddSubgroupEquiv (hst : Disjoint s t) :
    v.coordAddSubgroup s t ≃ₜ+ (s → ℝ) × (t → ℤ) where
  toFun x := (fun i ↦ v.repr x i, fun i ↦ round (v.repr x i))
  invFun p := ⟨v.equivFun.symm (extendCoord p), v.symm_extendCoord_mem hst p⟩
  left_inv x := by
    refine Subtype.ext (v.equivFun.symm_apply_eq.2 (funext fun i ↦ ?_))
    by_cases hi : i ∈ s ∪ t
    · obtain hs | ht := hi
      · exact extendCoord_left _ ⟨i, hs⟩
      · exact (extendCoord_right hst _ ⟨i, ht⟩).trans (v.intCast_round_repr x ⟨i, ht⟩)
    · exact (extendCoord_of_notMem _ hi).trans ((mem_coordAddSubgroup.1 x.property).2 i hi).symm
  right_inv p := by
    ext i <;> simp only [← v.equivFun_apply, LinearEquiv.apply_symm_apply]
    · exact extendCoord_left p i
    · rw [extendCoord_right hst, round_intCast]
  map_add' x y := by
    ext i
    · simp
    · obtain ⟨m, hm⟩ := (mem_coordAddSubgroup.1 x.property).1 i i.property
      obtain ⟨n, hn⟩ := (mem_coordAddSubgroup.1 y.property).1 i i.property
      simp [hm, hn, ← Int.cast_add]
  continuous_toFun := by
    refine .prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · exact (v.continuous_repr_apply i).comp continuous_subtypeVal
    · refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
      exact ((v.continuous_repr_apply i).comp continuous_subtypeVal).congr
        fun x ↦ (v.intCast_round_repr x i).symm
  continuous_invFun :=
    (v.equivFunL.symm.continuous.comp continuous_extendCoord).subtype_mk _

/-- The real component of `v.coordAddSubgroupEquiv hst x` consists of the coordinates on `s`. -/
@[simp]
theorem coordAddSubgroupEquiv_apply_fst (hst : Disjoint s t) (x : v.coordAddSubgroup s t)
    (i : s) : (v.coordAddSubgroupEquiv hst x).1 i = v.repr x i :=
  (rfl)

/-- The integer component of `v.coordAddSubgroupEquiv hst x` consists of the coordinates on `t`. -/
@[simp]
theorem intCast_coordAddSubgroupEquiv_apply_snd (hst : Disjoint s t) (x : v.coordAddSubgroup s t)
    (i : t) : ((v.coordAddSubgroupEquiv hst x).2 i : ℝ) = v.repr x i :=
  v.intCast_round_repr x i

/-- The coordinates on `s` of the vector with components `p` are the real component of `p`. -/
@[simp]
theorem repr_coordAddSubgroupEquiv_symm_left (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ)) (i : s) :
    v.repr ((v.coordAddSubgroupEquiv hst).symm p) i = p.1 i := by
  rw [← coordAddSubgroupEquiv_apply_fst v hst, ContinuousAddEquiv.apply_symm_apply]

/-- The coordinates on `t` of the vector with components `p` are the integer component of `p`. -/
@[simp]
theorem repr_coordAddSubgroupEquiv_symm_right (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ))
    (i : t) : v.repr ((v.coordAddSubgroupEquiv hst).symm p) i = p.2 i := by
  rw [← intCast_coordAddSubgroupEquiv_apply_snd v hst, ContinuousAddEquiv.apply_symm_apply]

variable (s t) in
private theorem isOpenQuotientMap_coordQuotientMap :
    IsOpenQuotientMap (v.coordQuotientMap s t) := by
  have := v.finiteDimensional_of_finite
  -- The coordinates outside `s ∪ t` and those on `t` form an open surjection,
  -- and reduction modulo `1` is an open surjection too.
  let f : E →ₗ[ℝ] (↥(s ∪ t)ᶜ → ℝ) × (t → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ (↑)).prod (LinearMap.funLeft ℝ ℝ (↑))) ∘ₗ v.equivFun.toLinearMap
  have hf : Function.Surjective f := by
    classical
    intro p
    refine ⟨v.equivFun.symm fun i ↦
      if h : i ∈ t then p.2 ⟨i, h⟩ else if h' : i ∈ (s ∪ t)ᶜ then p.1 ⟨i, h'⟩ else 0, ?_⟩
    ext ⟨i, hi⟩
    · have hi' := hi
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at hi'
      simp [f, LinearMap.funLeft_apply, hi'.1, hi'.2]
    · simp [f, LinearMap.funLeft_apply, hi]
  have hfo : IsOpenQuotientMap f :=
    ⟨hf, f.continuous_of_finiteDimensional, f.isOpenMap_of_finiteDimensional hf⟩
  exact (IsOpenQuotientMap.id.prodMap (.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)).comp
    hfo

variable (s t) in
/-- The quotient by the subgroup with free coordinates on `s`, integer coordinates on `t` and zero
coordinates elsewhere is isomorphic to `(↥(s ∪ t)ᶜ → ℝ) × (t → ℝ/ℤ)`, through the coordinates
outside `s ∪ t` and the coordinates on `t` modulo `1`. -/
noncomputable def quotientCoordAddSubgroupEquiv :
    E ⧸ v.coordAddSubgroup s t ≃ₜ+ (↥(s ∪ t)ᶜ → ℝ) × (t → UnitAddCircle) :=
  (AddSubgroup.quotientContinuousAddEquivOfEq (v.ker_coordQuotientMap s t).symm).trans
    (ContinuousAddEquiv.quotientKerEquivOfSurjective _
      ((v.isOpenQuotientMap_coordQuotientMap s t).isOpenMap.isStrictMap
        (v.isOpenQuotientMap_coordQuotientMap s t).continuous)
      (v.isOpenQuotientMap_coordQuotientMap s t).surjective)

/-- The class of `x` corresponds to the coordinates of `x` outside `s ∪ t` and to its coordinates
on `t` modulo `1`. -/
@[simp]
theorem quotientCoordAddSubgroupEquiv_mk (x : E) :
    v.quotientCoordAddSubgroupEquiv s t (x : E ⧸ v.coordAddSubgroup s t) =
      (fun i : ↥(s ∪ t)ᶜ ↦ v.repr x i, fun i : t ↦ (v.repr x i : UnitAddCircle)) := by
  rw [quotientCoordAddSubgroupEquiv, ContinuousAddEquiv.trans_apply,
    AddSubgroup.quotientContinuousAddEquivOfEq_mk,
    ContinuousAddEquiv.quotientKerEquivOfSurjective_apply_mk]
  simp [coordQuotientMap]

end Module.Basis

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed additive subgroup of a finite-dimensional real normed space is discrete if and only
if it contains no line through the origin. -/
theorem discreteTopology_iff_forall_smul_mem_imp_eq_zero {G : AddSubgroup E}
    (hG : IsClosed (G : Set E)) :
    DiscreteTopology G ↔ ∀ v : E, (∀ t : ℝ, t • v ∈ G) → v = 0 := by
  refine ⟨fun _ v hv ↦ G.eq_zero_of_forall_smul_mem hv, fun hline ↦ ?_⟩
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  by_contra! h
  -- Nonzero elements `g k` of norm `r k < 1 / (k + 1)`, with unit vectors `u k = g k / r k`.
  choose g hg hg0 using fun k : ℕ ↦ h (1 / (k + 1)) Nat.one_div_pos_of_nat
  set r : ℕ → ℝ := fun k ↦ ‖(g k : E)‖
  have hr : ∀ k, 0 < r k := fun k ↦ norm_pos_iff.2 fun h0 ↦ hg0 k (Subtype.ext h0)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hr k).le) (fun k ↦ by simpa [dist_zero_right] using (hg k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  set u : ℕ → E := fun k ↦ (r k)⁻¹ • (g k : E)
  have hu : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    simpa [u, r] using norm_smul_inv_norm (𝕜 := ℝ) fun h0 ↦ hg0 k (Subtype.ext h0)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_sphere hu
  rw [Metric.isClosed_sphere.closure_eq, mem_sphere_zero_iff_norm] at ha
  refine (norm_ne_zero_iff.1 (ha ▸ one_ne_zero)) (hline a fun t ↦ ?_)
  -- The multiples `⌊t / r k⌋ • g k ∈ G` lie within `r k` of `t • u k`, so they tend to `t • a`.
  have hclose : ∀ k, ‖(⌊t / r k⌋ : ℝ) • (g k : E) - t • u k‖ ≤ r k := fun k ↦ by
    have : (⌊t / r k⌋ : ℝ) • (g k : E) - t • u k = -(Int.fract (t / r k) • (g k : E)) := by
      simp only [u, smul_smul, Int.fract, ← sub_smul, ← neg_smul, div_eq_mul_inv]
      ring_nf
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (hr k).le (Int.fract_lt_one _).le
  have hdiff : Tendsto (fun k ↦ (⌊t / r k⌋ : ℝ) • (g k : E) - t • u k) atTop (𝓝 0) :=
    squeeze_zero_norm hclose hr0
  have hmem : Tendsto (fun k ↦ (⌊t / r (φ k)⌋ : ℝ) • (g (φ k) : E)) atTop (𝓝 (t • a)) := by
    simpa using (hdiff.comp hφ.tendsto_atTop).add (hlim.const_smul t)
  refine hG.mem_of_tendsto hmem (Eventually.of_forall fun k ↦ ?_)
  rw [Int.cast_smul_eq_zsmul]
  exact G.zsmul_mem (g (φ k)).property _

/-- A closed additive subgroup of a finite-dimensional real normed space is discrete if and only
if the largest linear subspace contained in it is zero. -/
theorem discreteTopology_iff_lineal_eq_bot {H : AddSubgroup E} (hH : IsClosed (H : Set E)) :
    DiscreteTopology H ↔ H.lineal ℝ = ⊥ := by
  simp [discreteTopology_iff_forall_smul_mem_imp_eq_zero hH, Submodule.eq_bot_iff]

/-- **Closed subgroups of a finite-dimensional real space.** A closed additive subgroup `H` of a
finite-dimensional real normed space `E` is, in the coordinates of a suitable basis, the set of
vectors with arbitrary coordinates on a set `s` of indices, integer coordinates on a disjoint set
`t`, and zero coordinates elsewhere. -/
theorem exists_basis_of_isClosed (H : AddSubgroup E) (hH : IsClosed (H : Set E)) :
    ∃ (v : Basis (Fin (finrank ℝ E)) ℝ E) (s t : Set (Fin (finrank ℝ E))),
      Disjoint s t ∧ H = v.coordAddSubgroup s t := by
  obtain ⟨W, hVW⟩ := (H.lineal ℝ).exists_isCompl
  -- The trace of `H` on `W` is closed and contains no line, so it is discrete.
  let L : AddSubgroup E := H ⊓ W.toAddSubgroup
  have hLc : IsClosed (L : Set E) := hH.inter W.isClosed_of_finiteDimensional
  have : DiscreteTopology L.toIntSubmodule :=
    (discreteTopology_iff_forall_smul_mem_imp_eq_zero hLc).2 fun x hx ↦
      Submodule.disjoint_def.1 hVW.disjoint x (mem_lineal.2 fun r ↦ (hx r).1)
        (by simpa using (hx 1).2)
  obtain ⟨k, w, hw, hwL⟩ := L.toIntSubmodule.exists_linearIndependent_span_int_eq
  have hH' : H = (H.lineal ℝ).toAddSubgroup ⊔ L := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le (lineal_le ℝ H) inf_le_left)
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hVW.sup_eq_top ▸ Submodule.mem_top (x := x))
    exact add_mem (mem_sup_left hy)
      (mem_sup_right ⟨by simpa using H.sub_mem hx (lineal_le ℝ H hy), hz⟩)
  -- A basis of the subspace and the `ℤ`-basis of the trace are jointly independent over `ℝ`.
  let u := Module.finBasis ℝ (H.lineal ℝ)
  have hu : span ℝ (Set.range ((H.lineal ℝ).subtype ∘ u)) = H.lineal ℝ := by
    rw [Set.range_comp, Submodule.span_image, u.span_eq,
      Submodule.map_subtype_top]
  have hwW : span ℝ (Set.range w) ≤ W := span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    have : w i ∈ L.toIntSubmodule := hwL ▸ subset_span ⟨i, rfl⟩
    exact this.2
  have hli : LinearIndependent ℝ (Sum.elim ((H.lineal ℝ).subtype ∘ u) w) :=
    (u.linearIndependent.map' _ (Submodule.ker_subtype _)).sum_type hw
      (by rw [hu]; exact hVW.disjoint.mono_right hwW)
  obtain ⟨b, hb, -⟩ := hli.exists_basis_sum_fin_of_span_union_eq_top (S := Set.univ) (by simp)
  obtain ⟨e⟩ : Nonempty (_ ≃ Fin (finrank ℝ E)) :=
    ⟨Finite.equivFinOfCardEq (finrank_eq_nat_card_basis b).symm⟩
  have hs : b.reindex e ∘ e ∘ Sum.inl ∘ Sum.inl = (H.lineal ℝ).subtype ∘ u := by
    ext i
    simp [hb]
  have ht : b.reindex e ∘ e ∘ Sum.inl ∘ Sum.inr = w := by
    ext i
    simp [hb]
  have hst : Disjoint (Set.range (e ∘ Sum.inl ∘ Sum.inl)) (Set.range (e ∘ Sum.inl ∘ Sum.inr)) :=
    Set.disjoint_range_iff.2 fun i j h ↦ by simpa using e.injective h
  refine ⟨b.reindex e, _, _, hst, ?_⟩
  rw [Basis.coordAddSubgroup_eq_sup _ hst, ← Set.range_comp, ← Set.range_comp, hs, ht, hu, hwL]
  exact hH'

/-- **Closed subgroups of `ℝⁿ` and their quotients.** For a closed additive subgroup `H` of a
finite-dimensional real normed space `E`, there are `a`, `b`, `c` with `a + b + c = dim E` such that
`H` is isomorphic to `ℝᵃ × ℤᵇ` and `E ⧸ H` to `ℝᶜ × (ℝ/ℤ)ᵇ`. Here `a` is the dimension of the
largest linear subspace contained in `H`, and `a + b` is the dimension of the span of `H`. -/
theorem exists_continuousAddEquiv_quotient_of_isClosed (H : AddSubgroup E)
    (hH : IsClosed (H : Set E)) :
    ∃ a b c : ℕ, a + b + c = finrank ℝ E ∧ a = finrank ℝ (H.lineal ℝ) ∧
      a + b = finrank ℝ (span ℝ (H : Set E)) ∧
      Nonempty (H ≃ₜ+ (Fin a → ℝ) × (Fin b → ℤ)) ∧
      Nonempty (E ⧸ H ≃ₜ+ (Fin c → ℝ) × (Fin b → UnitAddCircle)) := by
  obtain ⟨v, s, t, hst, rfl⟩ := H.exists_basis_of_isClosed hH
  have hu : (s ∪ t).ncard = s.ncard + t.ncard := Set.ncard_union_eq hst
  let es : s ≃ Fin s.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq s)
  let et : t ≃ Fin t.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq t)
  let ec : ↥(s ∪ t)ᶜ ≃ Fin (s ∪ t)ᶜ.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  refine ⟨s.ncard, t.ncard, (s ∪ t)ᶜ.ncard, ?_, (v.finrank_lineal_coordAddSubgroup hst).symm,
    ?_, ⟨?_⟩, ⟨?_⟩⟩
  · rw [← hu, Set.ncard_add_ncard_compl, Nat.card_fin]
  · rw [v.finrank_span_coordAddSubgroup, hu]
  · exact (v.coordAddSubgroupEquiv hst).trans <| .sumCongr
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) es).toContinuousAddEquiv
      (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) et).toContinuousAddEquiv
  · exact (v.quotientCoordAddSubgroupEquiv s t).trans <| .sumCongr
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) ec).toContinuousAddEquiv
      (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ UnitAddCircle) et).toContinuousAddEquiv

/-- The quotient of a finite-dimensional real normed space by a closed additive subgroup is compact
if and only if the subgroup spans the space. -/
theorem compactSpace_quotient_iff_span_eq_top {H : AddSubgroup E} (hH : IsClosed (H : Set E)) :
    CompactSpace (E ⧸ H) ↔ span ℝ (H : Set E) = ⊤ := by
  refine ⟨fun _ ↦ H.span_eq_top_of_compactSpace_quotient, fun h ↦ ?_⟩
  obtain ⟨a, b, c, habc, -, hab, -, ⟨e⟩⟩ := H.exists_continuousAddEquiv_quotient_of_isClosed hH
  rw [h, finrank_top] at hab
  obtain rfl : c = 0 := by omega
  exact e.symm.toHomeomorph.compactSpace

end AddSubgroup
