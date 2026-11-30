/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.Topology.Algebra.Module.Orthogonal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.RCLike.Basic

/-!
# Continuous annihilators and closure

For the continuous dual pairing `B = topDualPairing 𝕜 E`, Mathlib's
`S.orthogonalBilin B.flip` is the continuous annihilator of a subspace `S ≤ E`, and
`G.orthogonalBilin B` is the preannihilator of a subspace `G ≤ StrongDual 𝕜 E`.
Their order reversal, Galois connection and sum formulas are supplied by the general
`Submodule.orthogonalBilin` API.

In seminormed spaces these subspaces are closed, and passing to closure does not change
an annihilator. In polynormable spaces over an `IsRCLikeNormedField`, the preannihilator of
the annihilator is precisely the closure of the original subspace. Consequently continuous
annihilators distinguish norm closures, and a subspace is dense exactly when its annihilator
is zero. No completeness or closedness hypothesis is needed. In particular, a closed subspace whose
annihilator is finite-dimensional has finite codimension
(`Submodule.finiteDimensional_quotient_of_finiteDimensional_orthogonalBilin`). Dually, a
finite-dimensional subspace of the strong dual is the continuous annihilator of its
preannihilator. As an
application, `ContinuousLinearMap.surjective_smul_add_apply_iff` decides when the map
`(τ, ξ) ↦ τ • w + H ξ` onto the dual of a finite-dimensional space is onto, for a symmetric `H`.
Over the real or complex field, a weak sum of a subfamily lies in the closed linear span of the
family (`TauCeti.mem_topologicalClosure_span_range_of_forall_hasSum_indicator`).

The double-annihilator identity
`Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure`
uses `RCLike.geometric_hahn_banach_closed_point` and the boundedness criterion
`Submodule.le_ker_of_re_le`. The distance formula `Submodule.exists_dual_eq_infDist`
uses `exists_dual_vector''` on the seminormed quotient.

## References

* Megginson, *An Introduction to Banach Space Theory*, §2.6.
-/

public section

namespace Submodule

open Set Metric

/-- The preannihilator of a submodule of the continuous dual is closed in the original space. -/
theorem isClosed_orthogonalBilin_topDualPairing
    {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [T1Space 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    (G : Submodule 𝕜 (StrongDual 𝕜 E)) :
    IsClosed (G.orthogonalBilin (topDualPairing 𝕜 E) : Set E) :=
  G.isClosed_orthogonalBilin _ fun f _ ↦
    f.continuous.congr fun x ↦ (topDualPairing_apply f x).symm

/-- Passing to topological closure does not change the continuous annihilator. -/
@[simp]
theorem orthogonalBilin_topologicalClosure_topDualPairing_flip
    {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [T1Space 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousConstSMul 𝕜 E] (S : Submodule 𝕜 E) :
    S.topologicalClosure.orthogonalBilin (topDualPairing 𝕜 E).flip =
      S.orthogonalBilin (topDualPairing 𝕜 E).flip := by
  apply le_antisymm (Submodule.orthogonalBilin_le S.le_topologicalClosure)
  intro f hf
  simp only [mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply] at hf ⊢
  intro x hx
  have hker : S ≤ LinearMap.ker (f : E →ₗ[𝕜] 𝕜) := fun y hy => by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hf y hy
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
    S.topologicalClosure_minimal hker f.isClosed_ker hx

/-- **Double-annihilator theorem.** In a polynormable space over an `IsRCLikeNormedField`,
the preannihilator of the continuous annihilator of a subspace is its closure. -/
@[simp]
theorem orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure
    {𝕜 E : Type*} [NormedField 𝕜] [IsRCLikeNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousAdd E] [PolynormableSpace 𝕜 E] (S : Submodule 𝕜 E) :
    (S.orthogonalBilin (topDualPairing 𝕜 E).flip).orthogonalBilin (topDualPairing 𝕜 E) =
      S.topologicalClosure := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : Module ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  let : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  apply le_antisymm
  · intro x hx
    by_contra hn
    obtain ⟨f, u, hfu, hux⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (S.topologicalClosure.restrictScalars ℝ).convex S.isClosed_topologicalClosure hn
    have hker := S.le_ker_of_re_le (topDualPairing 𝕜 E f) fun y hy ↦ by
      simpa only [topDualPairing_apply] using (hfu y (S.le_topologicalClosure hy)).le
    have hf : f ∈ S.orthogonalBilin (topDualPairing 𝕜 E).flip :=
      mem_orthogonalBilin_iff_le_ker_flip.mpr (by simpa only [LinearMap.flip_flip] using hker)
    have hfx : f x = 0 := by
      simpa only [topDualPairing_apply] using mem_orthogonalBilin.mp hx f hf
    exact (lt_irrefl (0 : ℝ)) (by
      simpa only [hfx, map_zero] using (hfu 0 S.topologicalClosure.zero_mem).trans hux)
  · exact S.topologicalClosure_minimal (by
      simpa only [LinearMap.flip_flip] using
        S.le_orthogonalBilin_flip_orthogonalBilin (B := (topDualPairing 𝕜 E).flip))
      (isClosed_orthogonalBilin_topDualPairing _)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A continuous annihilator is norm closed in the strong dual. -/
theorem isClosed_orthogonalBilin_topDualPairing_flip (S : Submodule 𝕜 E) :
    IsClosed (S.orthogonalBilin (topDualPairing 𝕜 E).flip : Set (StrongDual 𝕜 E)) :=
  S.isClosed_orthogonalBilin _ fun x _ ↦ (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous

/-- A finite-dimensional subspace of the strong dual is the continuous annihilator of its
preannihilator: the continuous form of `Subspace.dualCoannihilator_dualAnnihilator_eq`. -/
@[simp]
theorem orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional
    (G : Submodule 𝕜 (StrongDual 𝕜 E)) [FiniteDimensional 𝕜 G] :
    (G.orthogonalBilin (topDualPairing 𝕜 E)).orthogonalBilin (topDualPairing 𝕜 E).flip = G := by
  refine le_antisymm (fun ψ hψ ↦ ?_) le_orthogonalBilin_flip_orthogonalBilin
  let W : Submodule 𝕜 (Module.Dual 𝕜 E) := G.map (ContinuousLinearMap.coeLM 𝕜)
  have hW : (ψ : Module.Dual 𝕜 E) ∈ W.dualCoannihilator.dualAnnihilator := by
    simp only [mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply] at hψ
    simp only [mem_dualAnnihilator, mem_dualCoannihilator]
    intro e he
    exact hψ e fun g hg ↦ he g (mem_map_of_mem hg)
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hW
  obtain ⟨g, hg, hgψ⟩ := hW
  rwa [← ContinuousLinearMap.coe_injective hgψ]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A functional of norm at most one annihilating a subspace can attain the distance to
that subspace at any prescribed vector, even when the subspace is not closed. -/
theorem exists_dual_eq_infDist (S : Submodule 𝕜 E) (x : E) :
    ∃ f : StrongDual 𝕜 E, (∀ y ∈ S, f y = 0) ∧ ‖f‖ ≤ 1 ∧
      f x = (infDist x (S : Set E) : 𝕜) := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 (Submodule.Quotient.mk x : E ⧸ S)
  refine ⟨g.comp S.mkQL, ?_, ?_, ?_⟩
  · intro y hy
    simp [(Submodule.Quotient.mk_eq_zero S).mpr hy]
  · refine (g.comp S.mkQL).opNorm_le_bound zero_le_one fun y => ?_
    calc
      ‖g (S.mkQL y)‖ ≤ ‖g‖ * ‖S.mkQL y‖ := g.le_opNorm _
      _ ≤ 1 * ‖y‖ := mul_le_mul hg (Submodule.Quotient.norm_mk_le S y)
        (norm_nonneg _) zero_le_one
  · -- The submodule quotient carries the norm of the quotient by its additive subgroup.
    have hnorm : ‖(Submodule.Quotient.mk x : E ⧸ S)‖ = infDist x (S : Set E) :=
      QuotientAddGroup.norm_mk (S := S.toAddSubgroup) x
    simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_mkQL,
      Submodule.mkQ_apply, hnorm] using hgx

/-- Continuous functionals characterize membership in a subspace's norm closure. -/
theorem mem_topologicalClosure_iff_forall_dual_eq_zero (S : Submodule 𝕜 E) (x : E) :
    x ∈ S.topologicalClosure ↔
      ∀ f : StrongDual 𝕜 E, (∀ y ∈ S, f y = 0) → f x = 0 := by
  rw [← orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure S]
  simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply]

/-- Two subspaces have the same continuous annihilator exactly when their norm closures agree. -/
theorem orthogonalBilin_topDualPairing_flip_eq_iff_topologicalClosure_eq
    (S T : Submodule 𝕜 E) :
    S.orthogonalBilin (topDualPairing 𝕜 E).flip =
      T.orthogonalBilin (topDualPairing 𝕜 E).flip ↔
        S.topologicalClosure = T.topologicalClosure := by
  constructor
  · intro h
    rw [← orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure S,
      ← orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure T, h]
  · intro h
    rw [← orthogonalBilin_topologicalClosure_topDualPairing_flip S,
      ← orthogonalBilin_topologicalClosure_topDualPairing_flip T, h]

/-- A subspace is norm dense exactly when its continuous annihilator is zero. -/
theorem dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot (S : Submodule 𝕜 E) :
    Dense (S : Set E) ↔ S.orthogonalBilin (topDualPairing 𝕜 E).flip = ⊥ := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  constructor
  · intro h
    rw [← orthogonalBilin_topologicalClosure_topDualPairing_flip S, h]
    ext f
    simp only [Submodule.mem_bot, Submodule.mem_orthogonalBilin, LinearMap.flip_apply,
      topDualPairing_apply]
    constructor
    · intro hf
      apply ContinuousLinearMap.ext
      intro x
      simpa only [zero_apply] using hf x (Submodule.mem_top)
    · rintro rfl
      simp
  · intro h
    rw [← orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure S, h,
      Submodule.orthogonalBilin_bot]

/-- **Finite codimension from a finite-dimensional annihilator.** A closed subspace whose
continuous annihilator is finite-dimensional has finite codimension: by the double-annihilator
theorem it is the common kernel of the evaluations on the annihilator, so the quotient embeds in
the dual of the annihilator. -/
theorem finiteDimensional_quotient_of_finiteDimensional_orthogonalBilin (S : Submodule 𝕜 E)
    (hS : IsClosed (S : Set E))
    [FiniteDimensional 𝕜 (S.orthogonalBilin (topDualPairing 𝕜 E).flip)] :
    FiniteDimensional 𝕜 (E ⧸ S) := by
  set G := S.orthogonalBilin (topDualPairing 𝕜 E).flip
  -- Evaluation on the annihilator.
  let L : E →ₗ[𝕜] Module.Dual 𝕜 G := (topDualPairing 𝕜 E).flip.compl₂ G.subtype
  have hker : S = LinearMap.ker L := by
    rw [← hS.submodule_topologicalClosure_eq,
      ← orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure S]
    ext x
    simp only [mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply, LinearMap.mem_ker,
      LinearMap.ext_iff, LinearMap.compl₂_apply, Submodule.subtype_apply, LinearMap.zero_apply,
      Subtype.forall, L, G]
  -- `Module.Dual 𝕜 G` is elaborated with the additive monoid structure of the submodule `G`, not
  -- that of an additive group, so instance search does not find this instance.
  have : FiniteDimensional 𝕜 (Module.Dual 𝕜 G) :=
    Subspace.instModuleDualFiniteDimensional (K := 𝕜) (V := G)
  exact .equiv ((Submodule.quotEquivOfEq _ _ hker).trans L.quotKerEquivRange).symm

end RCLike

end Submodule

namespace TauCeti

variable {𝕜 ι E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A weak sum of a subfamily lies in the norm closure of the linear span of the family: if
`∑_{i ∈ A} f (u i)` sums to `f y` for every continuous functional `f`, then `y` lies in the closed
linear span of the `u i`. -/
theorem mem_topologicalClosure_span_range_of_forall_hasSum_indicator {u : ι → E} {A : Set ι}
    {y : E} (hy : ∀ f : StrongDual 𝕜 E, HasSum (fun i ↦ f (A.indicator u i)) (f y)) :
    y ∈ (Submodule.span 𝕜 (Set.range u)).topologicalClosure := by
  rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro f hf
  refine (hy f).unique ?_
  convert hasSum_zero with i
  by_cases hi : i ∈ A
  · simp [hi, hf _ (Submodule.subset_span (Set.mem_range_self _))]
  · simp [hi]

end TauCeti

/-! ### Maps onto the dual of a finite-dimensional space -/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- For a symmetric map `H : E → E*` and a functional `w` on a finite-dimensional space, the map
`(τ, ξ) ↦ τ • w + H ξ` from `𝕜 × E` to the dual of `E` is onto exactly when no nonzero vector lies
in the kernels of both `H` and `w`. By symmetry the vectors annihilating the range of this map are
those killed by both `H` and `w`, and a subspace of the dual with no nonzero annihilating vector is
the whole dual. For `H` the Hessian of a function and `w` the parameter derivative of the
differential, this is the transversality condition of a one-parameter family of functions. -/
theorem surjective_smul_add_apply_iff {H : E →L[𝕜] StrongDual 𝕜 E} (hH : ∀ u v, H u v = H v u)
    (w : StrongDual 𝕜 E) :
    Function.Surjective (fun p : 𝕜 × E ↦ p.1 • w + H p.2) ↔ ∀ v, H v = 0 → w v = 0 → v = 0 := by
  constructor
  · intro hs v hHv hwv
    by_contra hv
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual 𝕜 E, φ v ≠ 0 := by
      by_contra! h
      exact hv ((Module.forall_dual_apply_eq_zero_iff 𝕜 v).1 h)
    obtain ⟨p, hp⟩ := hs (LinearMap.toContinuousLinearMap φ)
    have h := congrArg (fun ψ : StrongDual 𝕜 E ↦ ψ v) hp
    simp only [add_apply, smul_apply, hwv, smul_zero, hH p.2 v, hHv, zero_apply, zero_add,
      LinearMap.coe_toContinuousLinearMap'] at h
    exact hφ h.symm
  · intro hker
    let L : 𝕜 × E →ₗ[𝕜] StrongDual 𝕜 E :=
      (LinearMap.fst 𝕜 𝕜 E).smulRight w + (H : E →ₗ[𝕜] StrongDual 𝕜 E) ∘ₗ LinearMap.snd 𝕜 𝕜 E
    have hL : ⇑L = fun p : 𝕜 × E ↦ p.1 • w + H p.2 := by
      ext p : 1
      simp [L]
    rw [← hL, ← LinearMap.range_eq_top]
    have hpre : (LinearMap.range L).orthogonalBilin (topDualPairing 𝕜 E) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv ↦ hker v ?_ ?_
      · ext u
        have := Submodule.mem_orthogonalBilin.1 hv (H u) ⟨((0 : 𝕜), u), by simp [L]⟩
        simpa [hH u v] using this
      · have := Submodule.mem_orthogonalBilin.1 hv w ⟨((1 : 𝕜), (0 : E)), by simp [L]⟩
        simpa using this
    rw [← Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional
      (LinearMap.range L), hpre, Submodule.orthogonalBilin_bot]

end ContinuousLinearMap
