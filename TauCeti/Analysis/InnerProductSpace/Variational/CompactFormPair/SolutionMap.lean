/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Solution maps of a compact form pair on closed subspaces

Let `P` be a real compact form pair: an inclusion `j : V → H` and a bounded symmetric form `a` on
`V`. For a subspace `L` of `V`, a continuous linear map `S : H → V` is a **solution map of `P` on
`L`** (`TauCeti.CompactFormPair.IsSolutionMap`) when `S f ∈ L` and `a(S f, v) = ⟪f, j v⟫` for
every `v ∈ L`: it solves the variational problem with right-hand side `f`, posed on `L`. With
`L = V` this is the continuous solution map, with `L` a finite element space `V_h` the discrete
(Galerkin) one, and `j ∘ S` is the solution operator `T`, respectively `T_h`, on `H`.

When `a` is coercive on a closed subspace `L` of the Hilbert space `V`, the solution map on `L`
exists and is unique (`TauCeti.CompactFormPair.existsUnique_isSolutionMap`). If solution maps
`S₀` on `V` and `S` on `L` are given, they satisfy **Galerkin orthogonality**
`a(S₀ f - S f, v) = 0` for `v ∈ L`
(`TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`): the error `S₀ f - S f` is
`a`-orthogonal to `L`.

Over `ℝ` the conjugation `starRingEnd ℝ` is definitionally `RingHom.id ℝ`, so the form
`P.form : V →L⋆[ℝ] V →L[ℝ] ℝ` is also a real bilinear form `V →L[ℝ] V →L[ℝ] ℝ`; this is how it is
passed to `IsCoercive` and `IsCoercive.formSolutionMap` below.

## Main definitions

* `TauCeti.CompactFormPair.IsSolutionMap P L S`: `S` is the solution map of `P` on `L`, with
  constructor `TauCeti.CompactFormPair.IsSolutionMap.intro` and elimination lemmas
  `TauCeti.CompactFormPair.IsSolutionMap.apply_mem` and
  `TauCeti.CompactFormPair.IsSolutionMap.form_apply`.

## Main results

* `TauCeti.CompactFormPair.existsUnique_isSolutionMap`: on a closed subspace of a Hilbert space
  `V` on which the energy is coercive, the solution map exists and is unique.
* `TauCeti.CompactFormPair.IsSolutionMap.unique`: coercivity on `L` gives uniqueness of solution
  maps without completeness or closedness assumptions.
* `TauCeti.CompactFormPair.isSolutionMap_top_formSolutionMap`: for complete `V` and coercive
  `P.form`, the Lax–Milgram map `IsCoercive.formSolutionMap` along `P.inclusion` satisfies
  `P.IsSolutionMap ⊤`.
* `TauCeti.CompactFormPair.isSolutionMap_bot_iff`: on `L = ⊥` the solution map is `0`.
* `TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`: Galerkin orthogonality.
* `TauCeti.CompactFormPair.IsSolutionMap.inner_inclusion_apply` and
  `TauCeti.CompactFormPair.IsSolutionMap.form_sub_apply_sub_apply`: `⟪f, j (S g)⟫ = a(S f, S g)`
  and `a(S₀ f - S f, S₀ g - S g) = ⟪f, j (S₀ g - S g)⟫`.
* `TauCeti.CompactFormPair.energy_solutionMap_sub_eq_inner`: the energy of the error
  `S₀ f - S f` is `⟪f, j (S₀ f - S f)⟫`.
* `TauCeti.CompactFormPair.IsSolutionMap.apply_smul_inclusion_of_mem_formEigenspace`: for a
  coercive pair, the solution map on `V` sends `λ j u` back to `u` for every variational
  eigenvector `u` of eigenvalue `λ`.
* `InnerProductSpace.isCompactOperator_formSolutionMap`: the Lax--Milgram solution map
  `B♯⁻¹ ∘ j†` along a compact operator `j` between Hilbert spaces is compact.
* `TauCeti.CompactFormPair.IsSolutionMap.isUnit_continuousLinearMapOfBilin`: if there is a solution
  map on the Hilbert space `V`, then the Fréchet--Riesz operator of the form is invertible.
* `TauCeti.CompactFormPair.IsSolutionMap.eq_formSolutionMap`: when the form is invertible, the
  solution map on `V` is the Lax--Milgram map `InnerProductSpace.formSolutionMap`; hence it has
  dense range (`TauCeti.CompactFormPair.IsSolutionMap.denseRange`), and it is compact when `H` is
  complete (`TauCeti.CompactFormPair.IsSolutionMap.isCompactOperator`).

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, (7.1)–(7.4), pp. 46–47, and p. 50.
-/

public section

open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Lax--Milgram solution map `h ↦ u`, `B u v = ⟪h, j v⟫` for all `v`, along a compact
operator `j` between Hilbert spaces is compact, since it factors as `B♯⁻¹ ∘ j†`. -/
theorem isCompactOperator_formSolutionMap (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {j : V →L[𝕜] H} (hj : IsCompactOperator j) :
    IsCompactOperator (formSolutionMap B hB j) := by
  rw [formSolutionMap_eq_comp_adjoint, ContinuousLinearMap.coe_comp]
  exact hj.adjoint.clm_comp _

end InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- `S` is the **solution map** of the pair `P` on the subspace `L`: `S f ∈ L` and
`a(S f, v) = ⟪f, j v⟫` for every `v ∈ L`. With `L = ⊤` this is the continuous solution map; with
`L = V_h` the discrete one, and `j ∘ S` is the solution operator `T` or `T_h` on `H`. -/
def IsSolutionMap (P : CompactFormPair ℝ V H) (L : Submodule ℝ V) (S : H →L[ℝ] V) : Prop :=
  ∀ f, S f ∈ L ∧ ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ

/-- Unfolding `TauCeti.CompactFormPair.IsSolutionMap`. -/
theorem isSolutionMap_def (P : CompactFormPair ℝ V H) (L : Submodule ℝ V) (S : H →L[ℝ] V) :
    P.IsSolutionMap L S ↔ ∀ f, S f ∈ L ∧ ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ :=
  Iff.rfl

/-- A map with values in `L` satisfying the variational equation on `L` is a solution map. -/
theorem IsSolutionMap.intro {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (hmem : ∀ f, S f ∈ L)
    (hform : ∀ f, ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ) :
    P.IsSolutionMap L S :=
  fun f ↦ ⟨hmem f, hform f⟩

/-- A solution map on `L` takes values in `L`. -/
theorem IsSolutionMap.apply_mem {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f : H) : S f ∈ L :=
  (h f).1

grind_pattern IsSolutionMap.apply_mem => P.IsSolutionMap L S, S f

/-- A solution map on `L` solves the variational equation `a(S f, v) = ⟪f, j v⟫` for `v ∈ L`. -/
theorem IsSolutionMap.form_apply {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f : H) {v : V} (hv : v ∈ L) :
    P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ :=
  (h f).2 v hv

grind_pattern IsSolutionMap.form_apply => P.IsSolutionMap L S, P.form (S f) v

/-- Coercivity on `L` makes two solution maps on `L` equal, without requiring completeness of
`V` or closedness of `L`. -/
theorem IsSolutionMap.unique {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S₁ S₂ : H →L[ℝ] V} (h₁ : P.IsSolutionMap L S₁) (h₂ : P.IsSolutionMap L S₂)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u) : S₁ = S₂ := by
  ext f
  apply ContinuousLinearMap.eq_of_forall_apply_eq_of_coercive (a := P.form)
    (ℓ := (innerSL ℝ f).comp P.inclusion) hα
    (by simpa only [energy_def] using hcoer)
  · intro v hv
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h₂.form_apply f hv
  · intro v hv
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h₁.form_apply f hv
  · exact L.sub_mem (h₁.apply_mem f) (h₂.apply_mem f)

/-- On the zero subspace, the only solution map is `0`. -/
@[simp]
theorem isSolutionMap_bot_iff (P : CompactFormPair ℝ V H) (S : H →L[ℝ] V) :
    P.IsSolutionMap ⊥ S ↔ S = 0 := by
  simp [isSolutionMap_def, ContinuousLinearMap.ext_iff]

/-- **Galerkin orthogonality**: if `S₀` is the solution map on `V` and `S` the solution map on
`L`, then `a(S₀ f - S f, v) = 0` for every `v ∈ L`: the error `S₀ f - S f` is `a`-orthogonal to
`L`. -/
theorem form_solutionMap_sub_eq_zero (P : CompactFormPair ℝ V H) {L : Submodule ℝ V}
    {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) {v : V}
    (hv : v ∈ L) : P.form (S₀ f - S f) v = 0 := by
  simp [map_sub, sub_apply, h₀.form_apply f Submodule.mem_top, h.form_apply f hv]

/-- For a solution map `S` on any subspace, `⟪f, j (S g)⟫ = a(S f, S g)`. -/
theorem IsSolutionMap.inner_inclusion_apply {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f g : H) :
    ⟪f, P.inclusion (S g)⟫_ℝ = P.form (S f) (S g) :=
  (h.form_apply f (h.apply_mem g)).symm

/-- For the solution maps `S₀` on `V` and `S` on a subspace, the form of the errors is the
inner product `a(S₀ f - S f, S₀ g - S g) = ⟪f, j (S₀ g - S g)⟫`. -/
theorem IsSolutionMap.form_sub_apply_sub_apply {P : CompactFormPair ℝ V H}
    {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (h : P.IsSolutionMap L S) (f g : H) :
    P.form ((S₀ - S) f) ((S₀ - S) g) = ⟪f, P.inclusion ((S₀ - S) g)⟫_ℝ := by
  -- Galerkin orthogonality, with the arguments of the symmetric form swapped.
  have horth : P.form (S f) (S₀ g - S g) = 0 := by
    rw [P.hermitian, P.form_solutionMap_sub_eq_zero h₀ h g (h.apply_mem f), star_zero]
  simp only [sub_apply, map_sub P.form, horth, sub_zero]
  exact h₀.form_apply f Submodule.mem_top

/-- **The energy of the Galerkin error**: if `S₀` is the solution map on `V` and `S` the solution
map on `L`, then `a(S₀ f - S f, S₀ f - S f) = ⟪f, j (S₀ f - S f)⟫`. In terms of the solution
operators `T = j ∘ S₀` and `T_L = j ∘ S` this is `q(S₀ f - S f) = ⟪f, (T - T_L) f⟫`. -/
theorem energy_solutionMap_sub_eq_inner (P : CompactFormPair ℝ V H) {L : Submodule ℝ V}
    {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) :
    P.energy (S₀ f - S f) = ⟪f, P.inclusion (S₀ f - S f)⟫_ℝ := by
  simpa [energy_def, sub_apply] using h₀.form_sub_apply_sub_apply h f f

/-- **The solution map reproduces eigenvectors.** For a coercive pair, `α ‖u‖² ≤ a(u, u)` with
`α > 0`, the solution map `S₀` on `V` sends `λ j e` to `e` for every variational eigenvector `e` of
eigenvalue `λ`, `a(e, v) = λ ⟪j e, j v⟫` for every `v`. -/
theorem IsSolutionMap.apply_smul_inclusion_of_mem_formEigenspace {P : CompactFormPair ℝ V H}
    {S₀ : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {lam : ℝ} {e : V} (he : e ∈ P.formEigenspace lam) :
    S₀ (lam • P.inclusion e) = e :=
  ContinuousLinearMap.eq_of_forall_apply_eq_of_coercive (a := P.form)
    (ℓ := (innerSL ℝ (lam • P.inclusion e)).comp P.inclusion) (W := ⊤) hα
    (fun u _ ↦ by simpa only [energy_def] using hcoer u)
    (fun v _ ↦ by simp [mem_formEigenspace.1 he])
    (fun v _ ↦ by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        h₀.form_apply _ Submodule.mem_top)
    Submodule.mem_top

variable [CompleteSpace V]

/-- For complete `V` and coercive `P.form`, the Lax–Milgram map `IsCoercive.formSolutionMap` along
`P.inclusion` is a solution map on `L = ⊤`. Over `ℝ`, `P.form` is a real bilinear form
(`starRingEnd ℝ` is definitionally `RingHom.id ℝ`), so it is a valid argument of `IsCoercive`. -/
@[simp]
theorem isSolutionMap_top_formSolutionMap (P : CompactFormPair ℝ V H) (hB : IsCoercive P.form) :
    P.IsSolutionMap ⊤ (hB.formSolutionMap P.inclusion) := fun f ↦
  ⟨Submodule.mem_top, fun v _ ↦ hB.apply_formSolutionMap P.inclusion f v⟩

/-- **Solution maps exist and are unique** (Boffi, (7.1)–(7.4)). If the energy of the pair is
coercive on a closed subspace `L` of a Hilbert space `V`, `α ‖u‖² ≤ a(u, u)` for `u ∈ L` with
`α > 0`, then there is exactly one continuous linear `S : H → V` with `S f ∈ L` and
`a(S f, v) = ⟪f, j v⟫` for all `v ∈ L`. -/
theorem existsUnique_isSolutionMap (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    {L : Submodule ℝ V} (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u)
    (hL : IsClosed (L : Set V)) : ∃! S : H →L[ℝ] V, P.IsSolutionMap L S := by
  have : CompleteSpace L := hL.completeSpace_coe
  -- Over `ℝ`, `starRingEnd ℝ` is definitionally `RingHom.id ℝ`, so the conjugate-linear
  -- `P.form` is a real bilinear form.
  let B : V →L[ℝ] V →L[ℝ] ℝ := P.form
  have hB : IsCoercive (B.bilinearComp L.subtypeL L.subtypeL) := ⟨α, hα, fun u ↦ by
    simpa [B, pow_two, mul_assoc, energy_def] using hcoer u u.property⟩
  let J := P.inclusion.comp L.subtypeL
  have hsol : P.IsSolutionMap L (L.subtypeL.comp (hB.formSolutionMap J)) := by
    apply IsSolutionMap.intro
    · intro f
      simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using
        (hB.formSolutionMap J f).property
    · intro f v hv
      simpa [B, J] using hB.apply_formSolutionMap J f ⟨v, hv⟩
  exact ⟨_, hsol, fun S hS ↦ hS.unique hsol hα hcoer⟩

/-- If a compact form pair has a solution map on the whole Hilbert space `V`, then the
Fréchet--Riesz operator of its form is invertible. -/
theorem IsSolutionMap.isUnit_continuousLinearMapOfBilin {P : CompactFormPair ℝ V H}
    {S₀ : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form) := by
  obtain ⟨c, hc, ω, hcoer⟩ := P.exists_shifted_coercive
  have hunit := ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm P.inclusion hc
    le_rfl hcoer
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ P.injective ?_, fun y ↦ ?_⟩
  · -- If `a(u, ·) = 0`, then `⟪j u, j u⟫ = a(S₀ (j u), u) = a(u, S₀ (j u)) = 0`.
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← h₀.form_apply _ Submodule.mem_top,
      P.hermitian, ← InnerProductSpace.continuousLinearMapOfBilin_apply, hu, inner_zero_left,
      star_zero]
  · -- Solve the coercive shifted equation `a(u, v) + ω ⟪j u, j v⟫ = ⟪y, v⟫` and correct `u` by
    -- `S₀ (ω j u)`.
    let u := (InnerProductSpace.continuousLinearEquivOfBilin _ hunit).symm y
    refine ⟨u + S₀ (ω • P.inclusion u), ext_inner_right ℝ fun v ↦ ?_⟩
    have h : ContinuousLinearMap.shiftedForm P.inclusion P.form ω u v = ⟪y, v⟫_ℝ :=
      InnerProductSpace.apply_continuousLinearEquivOfBilin_symm _ hunit y v
    rw [ContinuousLinearMap.shiftedForm_apply] at h
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply, map_add, add_apply,
      h₀.form_apply _ Submodule.mem_top, real_inner_smul_left, ← h, RCLike.ofReal_real_eq_id, id]

/-- When the Fréchet--Riesz operator of the form is invertible, a solution map on `V` is the
Lax--Milgram solution map `InnerProductSpace.formSolutionMap` of the form along the inclusion. -/
theorem IsSolutionMap.eq_formSolutionMap {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    S₀ = InnerProductSpace.formSolutionMap P.form hB P.inclusion :=
  ContinuousLinearMap.ext fun f ↦ InnerProductSpace.eq_formSolutionMap P.form hB P.inclusion
    fun _ ↦ h₀.form_apply f Submodule.mem_top

/-- When the Fréchet--Riesz operator of the form is invertible, for instance when the form is
coercive, the solution map on `V` is a compact operator `H → V`: it factors as `B♯⁻¹ ∘ j†` with
`j† : H → V` compact. -/
theorem IsSolutionMap.isCompactOperator [CompleteSpace H] {P : CompactFormPair ℝ V H}
    {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    IsCompactOperator S₀ := by
  rw [h₀.eq_formSolutionMap hB]
  exact InnerProductSpace.isCompactOperator_formSolutionMap P.form hB P.isCompactOperator

/-- A solution map on the whole Hilbert space `V` has dense range in `V`. -/
theorem IsSolutionMap.denseRange {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) : DenseRange S₀ := by
  rw [h₀.eq_formSolutionMap h₀.isUnit_continuousLinearMapOfBilin]
  exact InnerProductSpace.denseRange_formSolutionMap P.form _ P.injective

end CompactFormPair

end TauCeti
