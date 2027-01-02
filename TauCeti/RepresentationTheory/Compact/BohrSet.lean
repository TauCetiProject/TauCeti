/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.RepresentationTheory.Continuous.Eigenspace

/-!
# Bohr sets of unitary representations

For a family `π` of finite-dimensional irreducible unitary models of a topological group `G` and
widths `ρ`, the *Bohr set* `TauCeti.unitaryBohrSet π ρ` is the set of `x : G` at which every
`(π i).rep x` lies within `ρ i` of the identity in operator norm:
`‖(π i).rep x - 1‖ ≤ ρ i`. For a character `ψ` this is the chord condition `|ψ x - 1| ≤ ρ`.
Bohr sets are the sets that Bogolyubov-type arguments place inside `A A⁻¹ A A⁻¹`.

The metric input is the behaviour of the displacement `‖π x - 1‖` of a unitary representation:
`‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖`, so the displacement is symmetric, subadditive, and invariant
under conjugation (`ContRepresentation.IsUnitary.norm_map_inv_mul_sub_one` and its companions).
These give the basic properties of Bohr sets: monotonicity in the widths, the kernel description at
width zero, symmetry, the identity element, the sum rule `B(ρ) * B(ρ') ⊆ B(ρ + ρ')`, conjugation
invariance, closedness, and, for finitely many positive widths, that a Bohr set is a neighbourhood
of `1`.

Restricting to irreducible models loses nothing. A finite-dimensional continuous unitary
representation splits orthogonally into irreducible blocks, and its displacement is the supremum of
the displacements of its blocks. Adjoining the trivial model `TauCeti.IrrepModel.trivial`, whose
displacement is zero, does not change this supremum and makes the family nonempty even for the zero
representation, which has no blocks. So the Bohr sets of the representation, of every real width,
are Bohr sets of irreducible models.

For a strongly continuous unitary representation on a Hilbert space, a vector in the range of a
compact self-adjoint intertwiner is a limit of vectors in finite-dimensional subrepresentations. So
it is almost invariant under a Bohr set of irreducible models.

## Main definitions

* `TauCeti.unitaryBohrSet π ρ`: the Bohr set of the family `π` with widths `ρ`.

## Main results

* `TauCeti.unitaryBohrSet_zero`: at width zero, the Bohr set is the intersection of the kernels.
* `TauCeti.inv_unitaryBohrSet`, `TauCeti.conj_mem_unitaryBohrSet_iff`: symmetry and
  conjugation invariance.
* `TauCeti.unitaryBohrSet_mul_subset`: `unitaryBohrSet π ρ * unitaryBohrSet π ρ' ⊆
  unitaryBohrSet π (ρ + ρ')`.
* `TauCeti.isClosed_unitaryBohrSet`, `TauCeti.unitaryBohrSet_mem_nhds_one`: a Bohr set is closed,
  and a neighbourhood of `1` when the family is finite and the widths are positive.
* `ContRepresentation.IsUnitary.exists_norm_sub_one_eq_iSup`,
  `ContRepresentation.IsUnitary.exists_setOf_norm_sub_one_le_eq_unitaryBohrSet`: the reduction
  of a finite-dimensional continuous unitary representation to irreducible models.
* `ContRepresentation.IsUnitary.exists_unitaryBohrSet_forall_norm_map_sub_lt`: vectors in the range
  of a compact self-adjoint intertwiner are almost invariant under a Bohr set.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press 2006, Chapter 4.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012) 627–655.
-/

public section

open scoped InnerProductSpace Pointwise Topology

namespace TauCeti

variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- The **Bohr set** of a family `π` of irreducible unitary models with widths `ρ`: the set of `x`
such that `‖(π i).rep x - 1‖ ≤ ρ i` for every `i`, in operator norm. For a one-dimensional model
with character `ψ` the condition reads `|ψ x - 1| ≤ ρ i` (the chord convention). -/
def unitaryBohrSet (π : ι → IrrepModel 𝕜 G) (ρ : ι → ℝ) : Set G :=
  {x | ∀ i, ‖(π i).rep x - 1‖ ≤ ρ i}

variable {π : ι → IrrepModel 𝕜 G} {ρ ρ' : ι → ℝ} {x y : G}

@[simp]
theorem mem_unitaryBohrSet : x ∈ unitaryBohrSet π ρ ↔ ∀ i, ‖(π i).rep x - 1‖ ≤ ρ i :=
  Iff.rfl

/-- A Bohr set is the intersection of the conditions imposed by its models. -/
theorem unitaryBohrSet_eq_iInter :
    unitaryBohrSet π ρ = ⋂ i, {x | ‖(π i).rep x - 1‖ ≤ ρ i} := by
  ext
  simp

/-- Bohr sets grow with their widths. -/
@[gcongr]
theorem unitaryBohrSet_mono (h : ρ ≤ ρ') : unitaryBohrSet π ρ ⊆ unitaryBohrSet π ρ' :=
  fun _ hx i ↦ (hx i).trans (h i)

/-- Bohr sets grow with their widths, as a monotone map. -/
theorem monotone_unitaryBohrSet : Monotone (unitaryBohrSet π) :=
  fun _ _ ↦ unitaryBohrSet_mono

/-- The Bohr set of the empty family is the whole group. -/
@[simp]
theorem unitaryBohrSet_of_isEmpty [IsEmpty ι] : unitaryBohrSet π ρ = Set.univ := by
  ext
  simp

/-- A Bohr set with a negative width is empty. -/
theorem unitaryBohrSet_eq_empty_of_neg {i : ι} (hi : ρ i < 0) : unitaryBohrSet π ρ = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦ by
    linarith [hx i, norm_nonneg ((π i).rep x - 1)]

/-- The Bohr set of a concatenated family is the intersection of the two Bohr sets. -/
theorem unitaryBohrSet_sumElim {κ : Type*} (π' : κ → IrrepModel 𝕜 G) (ρ' : κ → ℝ) :
    unitaryBohrSet (Sum.elim π π') (Sum.elim ρ ρ') = unitaryBohrSet π ρ ∩ unitaryBohrSet π' ρ' := by
  ext
  rw [Set.mem_inter_iff, mem_unitaryBohrSet, mem_unitaryBohrSet, mem_unitaryBohrSet, Sum.forall]
  exact and_congr (forall_congr' fun i ↦ by rw [Sum.elim_inl, Sum.elim_inl])
    (forall_congr' fun j ↦ by rw [Sum.elim_inr, Sum.elim_inr])

/-- At width zero, the Bohr set is the intersection of the kernels of the models. -/
theorem unitaryBohrSet_zero :
    unitaryBohrSet π 0 = ⋂ i, ((π i).rep.toMonoidHom.ker : Set G) := by
  ext
  simp [MonoidHom.mem_ker, ContRepresentation.toMonoidHom_apply, sub_eq_zero]

/-- The identity lies in a Bohr set exactly when every width is nonnegative. -/
theorem one_mem_unitaryBohrSet_iff : (1 : G) ∈ unitaryBohrSet π ρ ↔ 0 ≤ ρ := by
  simp [Pi.le_def]

/-- The identity lies in every Bohr set with nonnegative widths. -/
theorem one_mem_unitaryBohrSet (hρ : 0 ≤ ρ) : (1 : G) ∈ unitaryBohrSet π ρ :=
  one_mem_unitaryBohrSet_iff.2 hρ

/-- Bohr sets are symmetric. -/
theorem inv_mem_unitaryBohrSet_iff : x⁻¹ ∈ unitaryBohrSet π ρ ↔ x ∈ unitaryBohrSet π ρ :=
  forall_congr' fun i ↦ by rw [(π i).isUnitary.norm_map_inv_sub_one]

/-- Bohr sets are symmetric, as sets. -/
@[simp]
theorem inv_unitaryBohrSet : (unitaryBohrSet π ρ)⁻¹ = unitaryBohrSet π ρ := by
  ext
  simp only [Set.mem_inv, inv_mem_unitaryBohrSet_iff]

/-- Bohr sets are invariant under conjugation. -/
theorem conj_mem_unitaryBohrSet_iff (g : G) :
    g * x * g⁻¹ ∈ unitaryBohrSet π ρ ↔ x ∈ unitaryBohrSet π ρ :=
  forall_congr' fun i ↦ by rw [(π i).isUnitary.norm_map_conj_sub_one]

/-- The product of an element of the Bohr set of width `ρ` and one of width `ρ'` lies in the Bohr
set of width `ρ + ρ'`. -/
theorem mul_mem_unitaryBohrSet (hx : x ∈ unitaryBohrSet π ρ) (hy : y ∈ unitaryBohrSet π ρ') :
    x * y ∈ unitaryBohrSet π (ρ + ρ') :=
  fun i ↦ ((π i).isUnitary.norm_map_mul_sub_one_le x y).trans (add_le_add (hx i) (hy i))

/-- **The sum rule for Bohr sets.** -/
theorem unitaryBohrSet_mul_subset :
    unitaryBohrSet π ρ * unitaryBohrSet π ρ' ⊆ unitaryBohrSet π (ρ + ρ') :=
  Set.mul_subset_iff.2 fun _ hx _ hy ↦ mul_mem_unitaryBohrSet hx hy

/-- Bohr sets are closed. -/
theorem isClosed_unitaryBohrSet : IsClosed (unitaryBohrSet π ρ) := by
  rw [unitaryBohrSet_eq_iInter]
  exact isClosed_iInter fun i ↦
    isClosed_le ((π i).continuous_rep.sub continuous_const).norm continuous_const

/-- A Bohr set of finitely many models with positive widths is a neighbourhood of the identity. -/
theorem unitaryBohrSet_mem_nhds_one [Finite ι] (hρ : ∀ i, 0 < ρ i) :
    unitaryBohrSet π ρ ∈ 𝓝 (1 : G) := by
  rw [unitaryBohrSet_eq_iInter, Filter.iInter_mem]
  intro i
  have h1 : ‖(π i).rep 1 - 1‖ < ρ i := by simpa using hρ i
  exact ((π i).continuous_rep.sub continuous_const).norm.continuousAt.preimage_mem_nhds
    (Iic_mem_nhds h1)

end TauCeti

/-! ### Reduction to irreducible models -/

namespace ContRepresentation.IsUnitary

open TauCeti

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {σ : ContRepresentation 𝕜 G V} [TopologicalSpace G] [FiniteDimensional 𝕜 V]

/-- **The displacement of a unitary representation is a supremum of irreducible displacements.**
For a finite-dimensional continuous unitary representation `σ` there is a nonempty finite family of
irreducible models `π i` such that `‖σ x - 1‖ = ⨆ i, ‖(π i).rep x - 1‖` for every `x`. -/
theorem exists_norm_sub_one_eq_iSup (hu : IsUnitary σ) (hσ : Continuous σ) :
    ∃ (n : ℕ) (π : Fin (n + 1) → IrrepModel 𝕜 G), ∀ x, ‖σ x - 1‖ = ⨆ i, ‖(π i).rep x - 1‖ := by
  obtain ⟨n, U, hirr, horth, hint, -⟩ := hu.exists_orthogonal_irreducible_decomposition
  have hU : ∀ i g, ∀ y ∈ (U i).toSubmodule, σ g y ∈ (U i).toSubmodule :=
    fun i g _ hy ↦ (U i).apply_mem_toSubmodule g hy
  -- The block `i`, carried to a standard model space by an orthonormal basis.
  let e i := (stdOrthonormalBasis 𝕜 (U i).toSubmodule).repr
  let π : Fin n → IrrepModel 𝕜 G := fun i ↦
    { dim := _
      rep := ContinuousLinearEquiv.congr (e i).toContinuousLinearEquiv
        (ContRepresentation.subrepresentation σ _ (hU i))
      continuous_rep := ContinuousLinearEquiv.continuous_congr _
        (ContRepresentation.continuous_subrepresentation hσ)
      isUnitary := (hu.subrepresentation (hU i)).congr (e i)
      isIrreducible := ContinuousLinearEquiv.isIrreducible_congr _ (by
        rw [ContRepresentation.toRepresentation_subrepresentation]
        exact hirr i) }
  -- The trivial model has displacement zero, and keeps the family nonempty when `V` is zero.
  refine ⟨n, Fin.cons (IrrepModel.trivial 𝕜 G) π, fun x ↦ ?_⟩
  -- On the block `i`, the displacement of `σ` acts as that of the model `π i`.
  have hblock : ∀ i, ∀ v ∈ (U i).toSubmodule, ‖(σ x - 1) v‖ ≤ ‖(π i).rep x - 1‖ * ‖v‖ := by
    intro i v hv
    rw [(e i).norm_congr_sub_one]
    simpa using (ContRepresentation.subrepresentation σ _ (hU i) x - 1).le_opNorm ⟨v, hv⟩
  refine le_antisymm ?_ (ciSup_le (Fin.forall_fin_succ.2 ⟨?_, fun i ↦ ?_⟩))
  · refine ContinuousLinearMap.opNorm_le_of_orthogonalFamily horth
      (top_unique (hint.submodule_iSup_eq_top.ge.trans (Submodule.le_topologicalClosure _)))
      (fun i v hv ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun i v hv ↦ ?_
    · simpa using sub_mem (hU i x v hv) hv
    · refine (hblock i v hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact le_ciSup_of_le (Set.finite_range _).bddAbove i.succ (by rw [Fin.cons_succ])
  · rw [Fin.cons_zero, IrrepModel.trivial_rep, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [Fin.cons_succ, (e i).norm_congr_sub_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simpa using (σ x - 1).le_opNorm v

/-- **Bohr sets of unitary representations are Bohr sets of irreducible models.** For a
finite-dimensional continuous unitary representation `σ` there is a nonempty finite family of
irreducible models `π i` such that, for every real width `r`, the set `{x | ‖σ x - 1‖ ≤ r}` is the
Bohr set of the `π i` with constant width `r`. -/
theorem exists_setOf_norm_sub_one_le_eq_unitaryBohrSet (hu : IsUnitary σ) (hσ : Continuous σ) :
    ∃ (n : ℕ) (π : Fin (n + 1) → IrrepModel 𝕜 G),
      ∀ r, {x | ‖σ x - 1‖ ≤ r} = unitaryBohrSet π fun _ ↦ r := by
  obtain ⟨n, π, hπ⟩ := hu.exists_norm_sub_one_eq_iSup hσ
  refine ⟨n, π, fun r ↦ Set.ext fun x ↦ ?_⟩
  rw [Set.mem_ofPred_eq, mem_unitaryBohrSet, hπ, ciSup_le_iff (Set.finite_range _).bddAbove]

end ContRepresentation.IsUnitary

/-! ### Almost invariance of the range of a compact intertwiner -/

namespace ContRepresentation

open TauCeti

/-- Let `T` be a compact self-adjoint operator commuting with a strongly continuous unitary
representation `π`. Then each vector `T v` is almost invariant under a unitary Bohr set: for every
`ε > 0` there is a unitary Bohr set of positive radius on which `‖π x (T v) - T v‖ < ε`. -/
theorem IsUnitary.exists_unitaryBohrSet_forall_norm_map_sub_lt {𝕜 G V : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v) {T : V →L[𝕜] V}
    (hT : IsCompactOperator T) (hT' : (T : V →ₗ[𝕜] V).IsSymmetric)
    (hcomm : ∀ g, Commute T (π g)) (v : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (σ : Fin (n + 1) → IrrepModel 𝕜 G) (r : ℝ), 0 < r ∧
      ∀ x ∈ unitaryBohrSet σ fun _ ↦ r, ‖π x (T v) - T v‖ < ε := by
  obtain ⟨W, hW, hinv, w, hw, hwv⟩ :=
    π.exists_finiteDimensional_invariant_norm_sub_lt hT hT' hcomm v (ε := ε / 3) (by positivity)
  obtain ⟨n, σ, hσ⟩ := (hπ.subrepresentation hinv).exists_setOf_norm_sub_one_le_eq_unitaryBohrSet
    (continuous_subrepresentation_of_finiteDimensional hc)
  refine ⟨n, σ, ε / (3 * (‖w‖ + 1)), by positivity, fun x hx ↦ ?_⟩
  rw [← hσ, Set.mem_ofPred_eq] at hx
  have h₁ : ‖π x w - w‖ < ε / 3 := by
    calc ‖π x w - w‖ = ‖(π.subrepresentation W hinv x - 1) ⟨w, hw⟩‖ := by
          rw [← Submodule.norm_coe]; simp
      _ ≤ ε / (3 * (‖w‖ + 1)) * ‖w‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      _ < ε / 3 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_nonneg w]
  calc ‖π x (T v) - T v‖ = ‖π x (T v - w) + (π x w - w) - (T v - w)‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖T v - w‖ + ‖π x w - w‖ + ‖T v - w‖ := by
        nth_rw 1 [← hπ.norm_map x (T v - w)]
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

end ContRepresentation
