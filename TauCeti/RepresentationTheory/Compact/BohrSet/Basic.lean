/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Unitary.Displacement
public import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# Bohr sets of unitary representations

For a family `π : ι → IrrepModel ℂ G` of irreducible unitary models of a topological group `G` and
widths `ρ : ι → ℝ`, the *Bohr set* `unitaryBohrSet π ρ` is the set of `x : G` at which every
`(π i).rep x` lies within `ρ i` of the identity in operator norm. For a one-dimensional model with
character `ψ` the condition reads `|ψ x - 1| ≤ ρ i`: this is the chord convention, not a bound on
the argument of `ψ x`.

Bohr sets are the neighbourhoods of the identity that Fourier analysis on a compact group produces:
Bogolyubov's lemma finds one inside `A * A⁻¹ * A * A⁻¹` for every set `A` of positive Haar
measure, and in the abelian case they are the usual Bohr sets of a finite set of characters.

## Main definitions

* `TauCeti.unitaryBohrSet π ρ`: the Bohr set of a family of irreducible unitary models.

## Main results

* `TauCeti.unitaryBohrSet_mono`, `TauCeti.unitaryBohrSet_zero`, `TauCeti.inv_mem_unitaryBohrSet`,
  `TauCeti.one_mem_unitaryBohrSet`, `TauCeti.unitaryBohrSet_mul_subset`,
  `TauCeti.conj_mem_unitaryBohrSet`, `TauCeti.isClosed_unitaryBohrSet` and
  `TauCeti.unitaryBohrSet_mem_nhds_one`: monotonicity in the widths, the Bohr set of width zero is
  the intersection of the kernels, symmetry, the sum rule for widths, invariance under
  conjugation, closedness, and, for finitely many positive widths, being a neighbourhood of `1`.
  Symmetry, the sum rule and conjugation invariance come from the corresponding facts about the
  distance `‖u - 1‖` of a unitary operator from the identity, `TauCeti.norm_star_sub_one`,
  `Unitary.norm_mul_sub_one_le` and `CStarRing.norm_unitary_conj_sub`.
* `ContRepresentation.IsUnitary.exists_norm_sub_one_eq_iSup`: for a finite-dimensional continuous
  unitary representation `σ` there are finitely many irreducible models `π j` with
  `‖σ x - 1‖ = ⨆ j, ‖(π j).rep x - 1‖` for every `x`. Hence
  (`ContRepresentation.IsUnitary.exists_unitaryBohrSet_eq`) the Bohr sets of arbitrary
  finite-dimensional continuous unitary representations are Bohr sets of irreducible models, so
  restricting to irreducible models loses nothing. The proof splits `σ` orthogonally into
  irreducible blocks (`ContRepresentation.IsUnitary.exists_orthogonal_irreducible_decomposition`)
  and uses that an operator preserving an orthogonal decomposition has the largest norm of its
  blocks (`ContinuousLinearMap.opNorm_eq_iSup_restrict_of_orthogonalFamily`).

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Chapter 4, for
  the Bohr sets of characters of an abelian group, of which these are the operator-norm,
  non-abelian form.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] {ι : Type*}

/-- The **Bohr set** of a family `π` of irreducible unitary models with widths `ρ`: the points `x`
at which `‖(π i).rep x - 1‖ ≤ ρ i` for every `i`, in operator norm. -/
def unitaryBohrSet (π : ι → IrrepModel ℂ G) (ρ : ι → ℝ) : Set G :=
  {x | ∀ i, ‖(π i).rep x - 1‖ ≤ ρ i}

variable {π : ι → IrrepModel ℂ G} {ρ ρ' : ι → ℝ} {x y : G}

@[simp]
theorem mem_unitaryBohrSet : x ∈ unitaryBohrSet π ρ ↔ ∀ i, ‖(π i).rep x - 1‖ ≤ ρ i :=
  Iff.rfl

/-- The Bohr set of the empty family is the whole group. -/
@[simp]
theorem unitaryBohrSet_of_isEmpty [IsEmpty ι] : unitaryBohrSet π ρ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ isEmptyElim

/-- A Bohr set is the intersection of the Bohr sets of the single models of its family. -/
theorem unitaryBohrSet_eq_iInter :
    unitaryBohrSet π ρ = ⋂ i, {x | ‖(π i).rep x - 1‖ ≤ ρ i} := by
  ext x
  simp

/-- Bohr sets grow with their widths. -/
theorem unitaryBohrSet_mono (h : ρ ≤ ρ') : unitaryBohrSet π ρ ⊆ unitaryBohrSet π ρ' :=
  fun _ hx i ↦ (hx i).trans (h i)

/-- Bohr sets grow with their widths, as a monotone map. -/
theorem monotone_unitaryBohrSet : Monotone (unitaryBohrSet π) :=
  fun _ _ ↦ unitaryBohrSet_mono

/-- The Bohr set of width zero is the intersection of the kernels of the models. -/
theorem unitaryBohrSet_zero : unitaryBohrSet π 0 = ⋂ i, ((π i).rep.toMonoidHom.ker : Set G) := by
  ext x
  simp [MonoidHom.mem_ker, ContRepresentation.toMonoidHom_apply, sub_eq_zero]

/-- A Bohr set is symmetric. -/
theorem inv_mem_unitaryBohrSet : x⁻¹ ∈ unitaryBohrSet π ρ ↔ x ∈ unitaryBohrSet π ρ :=
  forall_congr' fun i ↦ by rw [← (π i).isUnitary.star_eq_inv, norm_star_sub_one ((π i).rep x)]

/-- A Bohr set is symmetric, as a set. -/
@[simp]
theorem inv_unitaryBohrSet : (unitaryBohrSet π ρ)⁻¹ = unitaryBohrSet π ρ := by
  ext x
  simp only [Set.mem_inv, inv_mem_unitaryBohrSet]

/-- A Bohr set with nonnegative widths contains the identity. -/
theorem one_mem_unitaryBohrSet (hρ : 0 ≤ ρ) : 1 ∈ unitaryBohrSet π ρ :=
  fun i ↦ by simpa using hρ i

/-- The identity lies in a Bohr set exactly when every width is nonnegative. -/
theorem one_mem_unitaryBohrSet_iff : 1 ∈ unitaryBohrSet π ρ ↔ 0 ≤ ρ :=
  ⟨fun h i ↦ by simpa using h i, one_mem_unitaryBohrSet⟩

/-- **The sum rule.** A product of an element of the Bohr set of widths `ρ` and one of widths `ρ'`
lies in the Bohr set of widths `ρ + ρ'`. -/
theorem mul_mem_unitaryBohrSet (hx : x ∈ unitaryBohrSet π ρ) (hy : y ∈ unitaryBohrSet π ρ') :
    x * y ∈ unitaryBohrSet π (ρ + ρ') :=
  fun i ↦ by
    rw [map_mul]
    exact (Unitary.norm_mul_sub_one_le ((π i).isUnitary.mem_unitary x) _).trans
      (add_le_add (hx i) (hy i))

/-- **The sum rule**, for sets: `B(ρ) * B(ρ') ⊆ B(ρ + ρ')`. -/
theorem unitaryBohrSet_mul_subset :
    unitaryBohrSet π ρ * unitaryBohrSet π ρ' ⊆ unitaryBohrSet π (ρ + ρ') := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_mem_unitaryBohrSet hx hy

/-- A Bohr set is invariant under conjugation. -/
theorem conj_mem_unitaryBohrSet (g : G) :
    g * x * g⁻¹ ∈ unitaryBohrSet π ρ ↔ x ∈ unitaryBohrSet π ρ := by
  refine forall_congr' fun i ↦ ?_
  have hu := (π i).isUnitary.mem_unitary g
  have h := CStarRing.norm_unitary_conj_sub ⟨_, hu⟩ ((π i).rep x) 1
  rw [mul_one, Unitary.mul_star_self_of_mem hu] at h
  rw [map_mul, map_mul, ← (π i).isUnitary.star_eq_inv, h]

/-- A Bohr set is closed: each model is continuous in operator norm. -/
theorem isClosed_unitaryBohrSet : IsClosed (unitaryBohrSet π ρ) := by
  rw [unitaryBohrSet_eq_iInter]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_norm.comp ((π i).continuous_rep.sub continuous_const))
      continuous_const

/-- A Bohr set of finitely many models with positive widths is a neighbourhood of the identity. -/
theorem unitaryBohrSet_mem_nhds_one [Finite ι] (hρ : ∀ i, 0 < ρ i) :
    unitaryBohrSet π ρ ∈ nhds (1 : G) := by
  rw [unitaryBohrSet_eq_iInter, Filter.iInter_mem]
  intro i
  have h : Filter.Tendsto (fun x ↦ (π i).rep x - 1) (nhds 1) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.2 (by simpa using (π i).continuous_rep.tendsto (1 : G))
  filter_upwards [h.norm.eventually (Iio_mem_nhds (by simpa using hρ i))] with x hx
  exact (by simpa using hx : ‖(π i).rep x - 1‖ < ρ i).le

end TauCeti

namespace ContRepresentation.IsUnitary

open TauCeti

variable {G V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {σ : ContRepresentation ℂ G V}

/-- **Reduction to irreducible models.** For a finite-dimensional continuous unitary
representation `σ` there are finitely many irreducible unitary models `π j` such that the operator
norm of `σ x - 1` is the largest of the operator norms of the `(π j).rep x - 1`, at every `x`. -/
theorem exists_norm_sub_one_eq_iSup (hσ : σ.IsUnitary) (hc : Continuous σ) :
    ∃ (n : ℕ) (π : Fin n → IrrepModel ℂ G), ∀ x, ‖σ x - 1‖ = ⨆ j, ‖(π j).rep x - 1‖ := by
  -- The models are the irreducible blocks of an orthogonal decomposition of `σ`, transported to
  -- the standard carriers along orthonormal bases. Over the zero space there are no blocks, and
  -- both sides vanish.
  obtain ⟨n, U, hirr, horth, hint, -⟩ := hσ.exists_orthogonal_irreducible_decomposition
  have hinv (j : Fin n) (g : G) (v : V) (hv : v ∈ (U j).toSubmodule) :
      σ g v ∈ (U j).toSubmodule :=
    (U j).contRepresentation_apply_mem_toSubmodule g v hv
  -- The block `U j`, transported to `EuclideanSpace ℂ (Fin (dim U j))`.
  let π (j : Fin n) : IrrepModel ℂ G :=
    { dim := Module.finrank ℂ (U j).toSubmodule
      rep := ContinuousLinearEquiv.congr
        (stdOrthonormalBasis ℂ (U j).toSubmodule).repr.toContinuousLinearEquiv
        (ContRepresentation.subrepresentation σ _ (hinv j))
      continuous_rep := ContinuousLinearEquiv.continuous_congr _
        (ContRepresentation.continuous_subrepresentation hc)
      isUnitary := (hσ.subrepresentation (hinv j)).congr _
      isIrreducible := ContinuousLinearEquiv.isIrreducible_congr _
        ((U j).toRepresentation_subrepresentation_toSubmodule ▸ hirr j) }
  have hπ (j : Fin n) : (π j).rep = ContinuousLinearEquiv.congr
      (stdOrthonormalBasis ℂ (U j).toSubmodule).repr.toContinuousLinearEquiv
      (ContRepresentation.subrepresentation σ _ (hinv j)) := rfl
  refine ⟨n, π, fun x ↦ ?_⟩
  have hx (j : Fin n) : ∀ v ∈ (U j).toSubmodule, (σ x - 1) v ∈ (U j).toSubmodule :=
    fun v hv ↦ Submodule.sub_mem _ (hinv j x v hv) hv
  rw [ContinuousLinearMap.opNorm_eq_iSup_restrict_of_orthogonalFamily (σ x - 1) horth
    hint.submodule_iSup_eq_top hx]
  refine iSup_congr fun j ↦ ?_
  -- `congr e τ x` is the conjugate of `τ x` by `e`, and conjugation fixes `1`.
  simp only [hπ, ContinuousLinearEquiv.coe_congr]
  set e := (stdOrthonormalBasis ℂ (U j).toSubmodule).repr
  rw [← map_one e.toContinuousLinearEquiv.conjContinuousAlgEquiv, ← map_sub,
    e.norm_conjContinuousAlgEquiv_apply]
  congr 1
  ext v
  simp

/-- **Bohr sets of unitary representations are Bohr sets of irreducible models.** For a
finite-dimensional continuous unitary representation `σ` there are finitely many irreducible
unitary models `π j` such that, for every width `r`, the set of `x` with `‖σ x - 1‖ ≤ r` is the
Bohr set of the `π j` with constant width `r`. -/
theorem exists_unitaryBohrSet_eq (hσ : σ.IsUnitary) (hc : Continuous σ) :
    ∃ (n : ℕ) (π : Fin n → IrrepModel ℂ G), ∀ r,
      {x | ‖σ x - 1‖ ≤ r} = unitaryBohrSet π fun _ ↦ r := by
  obtain ⟨n, π, h⟩ := hσ.exists_norm_sub_one_eq_iSup hc
  have htriv (g : G) : ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1)) g = 1 :=
    ContinuousLinearMap.ext fun v ↦ ContRepresentation.trivial_apply g v
  -- The trivial model adds the condition `0 ≤ r`, which `‖σ x - 1‖ ≤ r` implies even when the
  -- carrier of `σ` is zero and `n = 0`.
  let triv : IrrepModel ℂ G :=
    { dim := 1
      rep := ContRepresentation.trivial ℂ G _
      continuous_rep := continuous_const.congr fun g ↦ (htriv g).symm
      isUnitary := ContRepresentation.isUnitary_trivial
      isIrreducible := Representation.isIrreducible_of_finrank_eq_one _ (by simp) }
  have h0 (x : G) : ‖triv.rep x - 1‖ = 0 := by simp [triv, htriv]
  refine ⟨n + 1, Fin.cons triv π, fun r ↦ Set.ext fun x ↦ ?_⟩
  rw [Set.mem_ofPred_eq, mem_unitaryBohrSet, Fin.forall_fin_succ, h x]
  -- `Fin.cons triv π` is `triv` at `0` and `π j` at `j.succ` by definition. `simp` cannot rewrite
  -- under `IrrepModel.rep`, whose type depends on the model, so the terms are passed as they are.
  refine ⟨fun hle ↦ ⟨(h0 x).trans_le ((Real.iSup_nonneg fun _ ↦ norm_nonneg _).trans hle),
    fun j ↦ (le_ciSup (Finite.bddAbove_range _) j).trans hle⟩, fun hle ↦ ?_⟩
  exact Real.iSup_le hle.2 ((h0 x).symm.trans_le hle.1)

end ContRepresentation.IsUnitary
