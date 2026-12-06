/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.UnitaryAntiunitary
public import TauCeti.Topology.MetricSpace.Isometry.Group
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The strong operator topology on the unitary–antiunitary group

This file gives the unitary–antiunitary group `UA(H)` of a complex normed space
(`TauCeti.unitaryAntiunitary H`) the **strong operator topology**, the topology of pointwise
convergence: `g_i → g` iff `g_i x → g x` for every `x`. It is induced from the topology of
pointwise convergence on the isometry group `H ≃ᵢ H` (`IsometryEquiv.instTopologicalSpace`); since
the latter is a topological group, so is `UA(H)`. The topology is defined intrinsically, without
choosing a conjugation of `H`: for a complex Hilbert space it restricts on the even part to the
strong topology of the unitary group `U(H)_s` (see
`TauCeti.unitaryAntiunitary.isOpenEmbedding_ofStrongUnitary`), and every element of `UA(H)`, in
particular every conjugation, acts on it by homeomorphisms.

The even part, the kernel of the grade `ε : UA(H) → ℤ/2`, is clopen: complex linearity and
conjugate linearity are both closed conditions under pointwise convergence, and on a nonzero space
each element satisfies exactly one of them. Hence `ε` is continuous for the discrete topology on
`ℤ/2`. The scalar circle `𝕋 · Id` is the continuous image of the compact group `𝕋`, hence a closed
normal subgroup, so the projective unitary–antiunitary group `PUA(H) = UA(H) ⧸ 𝕋` is a regular
Hausdorff topological group with continuous grade.

Consequently a continuous homomorphism from a connected topological group into `UA(H)` or `PUA(H)`
takes only even values; into `PUA(H)` this means it lands in the image `PU(H)` of the unitary
group (`TauCeti.ProjectiveUnitaryAntiunitary.ker_grade`).

## Main definitions

* `TauCeti.unitaryAntiunitary.toIsometryEquiv`: the inclusion `UA(H) →* (H ≃ᵢ H)`.
* The instance `TopologicalSpace (TauCeti.unitaryAntiunitary H)`: the strong operator topology.

## Main statements

* `TauCeti.unitaryAntiunitary.tendsto_nhds_iff`, `TauCeti.unitaryAntiunitary.continuous_iff`:
  the topology is that of pointwise convergence.
* The instances `IsTopologicalGroup (TauCeti.unitaryAntiunitary H)` and
  `IsTopologicalGroup (TauCeti.ProjectiveUnitaryAntiunitary H)`, with `T2Space` and `T3Space`.
* `TauCeti.unitaryAntiunitary.isClopen_ker_grade`, `TauCeti.unitaryAntiunitary.continuous_grade`,
  `TauCeti.ProjectiveUnitaryAntiunitary.continuous_grade`: the even part is clopen and the grade
  is continuous.
* `TauCeti.unitaryAntiunitary.isClosed_range_scalar`: the scalar circle is closed.
* `TauCeti.ProjectiveUnitaryAntiunitary.exists_eq_mk_ofLinearIsometryEquiv_of_continuous`: a
  continuous homomorphism from a connected group into `PUA(H)` lands in `PU(H)`.

## References

* D. S. Freed, *On Wigner's theorem*, Geometry & Topology Monographs 18 (2012), 83–89.
* V. Bargmann, *On unitary ray representations of continuous groups*, Ann. of Math. 59 (1954),
  1–46.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace TauCeti

namespace unitaryAntiunitary

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-! ### The strong operator topology -/

section Topology

variable (H) in
/-- The inclusion of the unitary–antiunitary group `UA(H)` into the isometry group of `H`. -/
def toIsometryEquiv : unitaryAntiunitary H →* (H ≃ᵢ H) where
  toFun g := (g : H ≃ₗᵢ[ℝ] H).toIsometryEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_toIsometryEquiv (g : unitaryAntiunitary H) :
    ⇑(toIsometryEquiv H g) = (g : H ≃ₗᵢ[ℝ] H) :=
  (rfl)

theorem toIsometryEquiv_injective : Function.Injective (toIsometryEquiv H) := fun _ _ h ↦
  Subtype.ext <| LinearIsometryEquiv.ext fun x ↦ congr($h x)

/-- The **strong operator topology** on `UA(H)`, the topology of pointwise convergence, induced
from the isometry group `H ≃ᵢ H`. -/
instance : TopologicalSpace (unitaryAntiunitary H) :=
  .induced (toIsometryEquiv H) inferInstance

/-- `UA(H)` is a topological subspace of the isometry group of `H`. -/
theorem isEmbedding_toIsometryEquiv : IsEmbedding (toIsometryEquiv H) :=
  ⟨⟨rfl⟩, toIsometryEquiv_injective⟩

/-- Forgetting to `H → H` with the product topology is a topological embedding. -/
theorem isEmbedding_coe : IsEmbedding fun g : unitaryAntiunitary H ↦ ⇑(g : H ≃ₗᵢ[ℝ] H) :=
  IsometryEquiv.isEmbedding_coe.comp isEmbedding_toIsometryEquiv

/-- Elements of `UA(H)` converge exactly when they converge pointwise. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {g : ι → unitaryAntiunitary H}
    {g₀ : unitaryAntiunitary H} :
    Tendsto g l (𝓝 g₀) ↔
      ∀ x, Tendsto (fun i ↦ (g i : H ≃ₗᵢ[ℝ] H) x) l (𝓝 ((g₀ : H ≃ₗᵢ[ℝ] H) x)) := by
  simp only [isEmbedding_coe.isInducing.tendsto_nhds_iff, tendsto_pi_nhds, Function.comp_apply]

/-- A map into `UA(H)` is continuous exactly when each of its evaluations is. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → unitaryAntiunitary H} :
    Continuous f ↔ ∀ x, Continuous fun y ↦ (f y : H ≃ₗᵢ[ℝ] H) x := by
  simp only [isEmbedding_coe.isInducing.continuous_iff, continuous_pi_iff, Function.comp_apply]

/-- Evaluation `(g, x) ↦ g x` is jointly continuous on `UA(H) × H`. -/
@[fun_prop]
theorem continuous_eval :
    Continuous fun p : unitaryAntiunitary H × H ↦ (p.1 : H ≃ₗᵢ[ℝ] H) p.2 :=
  ContinuousEval.continuous_eval.comp (isEmbedding_toIsometryEquiv.continuous.prodMap continuous_id)

instance : IsTopologicalGroup (unitaryAntiunitary H) :=
  isEmbedding_toIsometryEquiv.isInducing.isTopologicalGroup (toIsometryEquiv H)

instance : T2Space (unitaryAntiunitary H) :=
  isEmbedding_toIsometryEquiv.t2Space

end Topology

/-! ### The grade and the scalar circle -/

section Grade

/-- The elements `g` of `UA(H)` with `g (c • x) = σ c • g x` for all `c` and `x` form a closed
set. -/
private theorem isClosed_setOf_map_smul (σ : ℂ → ℂ) :
    IsClosed {g : unitaryAntiunitary H |
      ∀ (c : ℂ) (x : H), (g : H ≃ₗᵢ[ℝ] H) (c • x) = σ c • (g : H ≃ₗᵢ[ℝ] H) x} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦ isClosed_eq
    (continuous_iff.1 continuous_id _) ((continuous_iff.1 continuous_id x).const_smul (σ c))

/-- The even part of `UA(H)`, the group of complex-linear elements, is clopen. -/
theorem isClopen_ker_grade : IsClopen ((grade H).ker : Set (unitaryAntiunitary H)) := by
  have hker : ((grade H).ker : Set (unitaryAntiunitary H)) = {g : unitaryAntiunitary H |
      ∀ (c : ℂ) (x : H), (g : H ≃ₗᵢ[ℝ] H) (c • x) = c • (g : H ≃ₗᵢ[ℝ] H) x} :=
    Set.ext grade_eq_one_iff
  refine ⟨hker ▸ isClosed_setOf_map_smul id, isClosed_compl_iff.1 ?_⟩
  rcases subsingleton_or_nontrivial H with hH | hH
  · -- On the zero space every element is even.
    rw [hker, Set.eq_univ_of_forall (s := {g : unitaryAntiunitary H | _})
      fun _ _ _ ↦ Subsingleton.elim _ _, Set.compl_univ]
    exact isClosed_empty
  · -- On a nonzero space the odd elements are the conjugate-linear ones.
    have hodd : ((grade H).ker : Set (unitaryAntiunitary H))ᶜ = {g : unitaryAntiunitary H |
        ∀ (c : ℂ) (x : H), (g : H ≃ₗᵢ[ℝ] H) (c • x) = conj c • (g : H ≃ₗᵢ[ℝ] H) x} := by
      ext g
      rw [Set.mem_compl_iff, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq,
        ← grade_eq_ofAdd_one_iff]
      generalize grade H g = a
      revert a
      rw [Multiplicative.forall]
      decide
    exact hodd ▸ isClosed_setOf_map_smul conj

/-- The grade `UA(H) → ℤ/2` is continuous. -/
@[fun_prop]
theorem continuous_grade : Continuous (grade H) :=
  continuous_of_continuousAt_one _ <| by
    rw [ContinuousAt, map_one, nhds_discrete (Multiplicative (ZMod 2)), tendsto_pure]
    exact isClopen_ker_grade.isOpen.mem_nhds (one_mem _)

/-- The scalar circle `𝕋 → UA(H)` is continuous. -/
@[fun_prop]
theorem continuous_scalar : Continuous (scalar H) :=
  continuous_iff.2 fun x ↦ by
    simp only [scalar_apply]
    exact (continuous_subtypeVal : Continuous ((↑) : Circle → ℂ)).smul continuous_const

/-- The scalar circle `𝕋 · Id` is closed in `UA(H)`, as the continuous image of a compact group. -/
instance isClosed_range_scalar : IsClosed ((scalar H).range : Set (unitaryAntiunitary H)) := by
  rw [MonoidHom.coe_range]
  exact (isCompact_range continuous_scalar).isClosed

/-- A continuous homomorphism into `UA(H)` out of a preconnected space, for instance a connected
topological group, takes only even values. -/
theorem grade_apply_eq_one_of_continuous {G : Type*} [MulOneClass G] [TopologicalSpace G]
    [PreconnectedSpace G] (φ : G →* unitaryAntiunitary H) (hφ : Continuous φ) (g : G) :
    grade H (φ g) = 1 := by
  simpa using (continuous_grade.comp hφ).isConst_of_preconnectedSpace.eq g 1

end Grade

end unitaryAntiunitary

/-! ### The projective unitary–antiunitary group -/

namespace ProjectiveUnitaryAntiunitary

open unitaryAntiunitary

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The grade `PUA(H) → ℤ/2` is continuous. -/
@[fun_prop]
theorem continuous_grade : Continuous (grade H) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 <| by
    simpa only [Function.comp_def, grade_mk] using unitaryAntiunitary.continuous_grade

/-- A continuous homomorphism into `PUA(H)` out of a preconnected space, for instance a connected
topological group, takes only even values. -/
theorem grade_apply_eq_one_of_continuous {G : Type*} [MulOneClass G] [TopologicalSpace G]
    [PreconnectedSpace G] (φ : G →* ProjectiveUnitaryAntiunitary H) (hφ : Continuous φ) (g : G) :
    grade H (φ g) = 1 := by
  simpa using (continuous_grade.comp hφ).isConst_of_preconnectedSpace.eq g 1

/-- A continuous homomorphism into `PUA(H)` out of a preconnected space, for instance a connected
topological group, lands in `PU(H)`: each of its values is the class of a complex-linear isometric
equivalence. -/
theorem exists_eq_mk_ofLinearIsometryEquiv_of_continuous {G : Type*} [MulOneClass G]
    [TopologicalSpace G] [PreconnectedSpace G] (φ : G →* ProjectiveUnitaryAntiunitary H)
    (hφ : Continuous φ) (g : G) :
    ∃ U : H ≃ₗᵢ[ℂ] H, φ g = (ofLinearIsometryEquiv H U : ProjectiveUnitaryAntiunitary H) := by
  have := grade_apply_eq_one_of_continuous φ hφ g
  rw [← MonoidHom.mem_ker, ker_grade] at this
  obtain ⟨U, hU⟩ := this
  exact ⟨U, hU.symm⟩

end ProjectiveUnitaryAntiunitary

end TauCeti
