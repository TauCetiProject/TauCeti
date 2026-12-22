/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum

/-!
# Bohr sets of unitary representations

For a family `π` of finite-dimensional irreducible unitary models of a topological group `G` and
widths `ρ`, the *Bohr set* `TauCeti.unitaryBohrSet π ρ` is the set of `x : G` at which every
`(π i).rep x` lies within `ρ i` of the identity in operator norm:
`‖(π i).rep x - 1‖ ≤ ρ i`. For a character `ψ` this is the chord condition `|ψ x - 1| ≤ ρ`.
Bohr sets are the sets that Bogolyubov-type arguments place inside `A A⁻¹ A A⁻¹`.

The metric input is the behaviour of the displacement `‖π x - 1‖` of a unitary representation:
`‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖`, so the displacement is symmetric, subadditive, and invariant
under conjugation. These give the basic properties of Bohr sets: monotonicity in the widths, the
kernel description at width zero, symmetry, the identity element, the sum rule
`B(ρ) * B(ρ') ⊆ B(ρ + ρ')`, conjugation invariance, closedness, and, for finitely many positive
widths, that a Bohr set is a neighbourhood of `1`.

Restricting to irreducible models loses nothing. A finite-dimensional continuous unitary
representation splits orthogonally into irreducible blocks, and its displacement is the largest
displacement of its blocks, so its Bohr sets are Bohr sets of irreducible models.

## Main definitions

* `TauCeti.unitaryBohrSet π ρ`: the Bohr set of the family `π` with widths `ρ`.

## Main results

* `ContRepresentation.IsUnitary.norm_map_inv_mul_sub_one`: `‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖`.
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

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press 2006, Chapter 4.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012) 627–655.
-/

public section

open scoped InnerProductSpace Pointwise Topology

namespace ContRepresentation.IsUnitary

section Displacement

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] {π : ContRepresentation 𝕜 G V}

/-- The displacement of a unitary representation is left invariant:
`‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖`. -/
theorem norm_map_inv_mul_sub_one (hπ : IsUnitary π) (a b : G) :
    ‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖ := by
  have h : π (a⁻¹ * b) - 1 = π a⁻¹ * (π b - π a) := by
    rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
  rw [h, CStarRing.norm_mem_unitary_mul _ (hπ.mem_unitary _)]

/-- The displacement of a unitary representation is symmetric: `‖π x⁻¹ - 1‖ = ‖π x - 1‖`. -/
theorem norm_map_inv_sub_one (hπ : IsUnitary π) (x : G) : ‖π x⁻¹ - 1‖ = ‖π x - 1‖ := by
  simpa [norm_sub_rev] using hπ.norm_map_inv_mul_sub_one x 1

/-- The displacement of a unitary representation is subadditive:
`‖π (x * y) - 1‖ ≤ ‖π x - 1‖ + ‖π y - 1‖`. -/
theorem norm_map_mul_sub_one_le (hπ : IsUnitary π) (x y : G) :
    ‖π (x * y) - 1‖ ≤ ‖π x - 1‖ + ‖π y - 1‖ := by
  calc ‖π (x * y) - 1‖ ≤ ‖π (x * y) - π x‖ + ‖π x - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖π y - 1‖ + ‖π x - 1‖ := by rw [← hπ.norm_map_inv_mul_sub_one, inv_mul_cancel_left]
    _ = ‖π x - 1‖ + ‖π y - 1‖ := add_comm _ _

/-- The displacement of a unitary representation is invariant under conjugation:
`‖π (g * x * g⁻¹) - 1‖ = ‖π x - 1‖`. -/
theorem norm_map_conj_sub_one (hπ : IsUnitary π) (g x : G) :
    ‖π (g * x * g⁻¹) - 1‖ = ‖π x - 1‖ := by
  have h : π (g * x * g⁻¹) - 1 = π g * (π x - 1) * π g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  rw [h, CStarRing.norm_mul_mem_unitary _ (hπ.mem_unitary _),
    CStarRing.norm_mem_unitary_mul _ (hπ.mem_unitary _)]

end Displacement

end ContRepresentation.IsUnitary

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
  exact Sum.forall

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
  {σ : ContRepresentation 𝕜 G V}

/-- Transport along a linear isometry equivalence preserves the displacement. -/
private theorem norm_congr_sub_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (e : V ≃ₗᵢ[𝕜] W) (x : G) :
    ‖ContinuousLinearEquiv.congr e.toContinuousLinearEquiv σ x - 1‖ = ‖σ x - 1‖ := by
  have h : ContinuousLinearEquiv.congr e.toContinuousLinearEquiv σ x - 1 =
      ((e : V →L[𝕜] W).comp (σ x - 1)).comp (e.symm : W →L[𝕜] V) := by
    ext y
    simp
  rw [h, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

variable [TopologicalSpace G] [FiniteDimensional 𝕜 V]

/-- **The displacement of a unitary representation is that of its irreducible blocks.** A
finite-dimensional continuous unitary representation `σ` comes with finitely many irreducible
models `π i`, its irreducible blocks, such that `‖σ x - 1‖ = ⨆ i, ‖(π i).rep x - 1‖` for every
`x`. -/
theorem exists_norm_sub_one_eq_iSup (hu : IsUnitary σ) (hσ : Continuous σ) :
    ∃ (n : ℕ) (π : Fin n → IrrepModel 𝕜 G), ∀ x, ‖σ x - 1‖ = ⨆ i, ‖(π i).rep x - 1‖ := by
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
  refine ⟨n, π, fun x ↦ ?_⟩
  -- On the block `i`, the displacement of `σ` acts as that of the model `π i`.
  have hblock : ∀ i, ∀ v ∈ (U i).toSubmodule, ‖(σ x - 1) v‖ ≤ ‖(π i).rep x - 1‖ * ‖v‖ := by
    intro i v hv
    rw [norm_congr_sub_one]
    simpa using (ContRepresentation.subrepresentation σ _ (hU i) x - 1).le_opNorm ⟨v, hv⟩
  have hbdd : BddAbove (Set.range fun i ↦ ‖(π i).rep x - 1‖) := Set.finite_range _ |>.bddAbove
  refine le_antisymm ?_ (Real.iSup_le (fun i ↦ ?_) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_of_orthogonalFamily horth hint.submodule_iSup_eq_top
      (fun i v hv ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun i v hv ↦ ?_
    · simpa using sub_mem (hU i x v hv) hv
    · exact (hblock i v hv).trans (by gcongr; exact le_ciSup hbdd i)
  · rw [norm_congr_sub_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simpa using (σ x - 1).le_opNorm v

/-- **Bohr sets of unitary representations are Bohr sets of irreducible models.** For a
finite-dimensional continuous unitary representation `σ` there are finitely many irreducible
models `π i` such that, for every width `r ≥ 0`, the set `{x | ‖σ x - 1‖ ≤ r}` is the Bohr set of
the `π i` with constant width `r`. -/
theorem exists_setOf_norm_sub_one_le_eq_unitaryBohrSet (hu : IsUnitary σ) (hσ : Continuous σ) :
    ∃ (n : ℕ) (π : Fin n → IrrepModel 𝕜 G),
      ∀ r, 0 ≤ r → {x | ‖σ x - 1‖ ≤ r} = unitaryBohrSet π fun _ ↦ r := by
  obtain ⟨n, π, hπ⟩ := hu.exists_norm_sub_one_eq_iSup hσ
  refine ⟨n, π, fun r hr ↦ Set.ext fun x ↦ ?_⟩
  rw [Set.mem_ofPred_eq, mem_unitaryBohrSet, hπ]
  exact ⟨fun h i ↦ (le_ciSup (Set.finite_range _).bddAbove i).trans h,
    fun h ↦ Real.iSup_le h hr⟩

end ContRepresentation.IsUnitary
