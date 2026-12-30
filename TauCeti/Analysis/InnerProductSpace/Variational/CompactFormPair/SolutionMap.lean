/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Spectrum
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
* `TauCeti.CompactFormPair.IsSolutionMap.unique`: solution maps on `L` are unique.
* `TauCeti.CompactFormPair.isSolutionMap_top_formSolutionMap`: for complete `V` and coercive
  `P.form`, the Lax–Milgram map `IsCoercive.formSolutionMap` along `P.inclusion` satisfies
  `P.IsSolutionMap ⊤`.
* `TauCeti.CompactFormPair.isSolutionMap_bot_iff`: on `L = ⊥` the solution map is `0`.
* `TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`: Galerkin orthogonality.
* `TauCeti.CompactFormPair.IsSolutionMap.inner_inclusion_apply` and
  `TauCeti.CompactFormPair.IsSolutionMap.form_sub_apply_sub_apply`: `⟪f, j (S g)⟫ = a(S f, S g)`
  and `a(S₀ f - S f, S₀ g - S g) = ⟪f, j (S₀ g - S g)⟫`.
* `TauCeti.CompactFormPair.IsSolutionMap.eq_apply_of_mem`: the solution map agrees with any
  solution of the tested variational equation in the trial subspace.
* `TauCeti.CompactFormPair.energy_solutionMap_sub_eq_inner`: the energy of the error
  `S₀ f - S f` is `⟪f, j (S₀ f - S f)⟫`.
* `TauCeti.CompactFormPair.IsSolutionMap.apply_smul_inclusion_of_mem_formEigenspace`: a solution
  map on `V` sends `λ j u` back to `u` for every variational eigenvector `u` of eigenvalue `λ`.
* `TauCeti.CompactFormPair.IsSolutionMap.inner_inclusion_apply_inclusion_of_mem_formEigenspace`:
  `⟪j u, j (S₀ (j u))⟫ = ‖j u‖² / λ` for such an eigenvector.
* `InnerProductSpace.isCompactOperator_formSolutionMap`: the Lax--Milgram solution map
  `B♯⁻¹ ∘ j†` along a compact operator `j` between Hilbert spaces is compact.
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

/-- A vector in the trial subspace that satisfies the variational equation is the value of
the solution map at its forcing. -/
theorem IsSolutionMap.eq_apply_of_mem {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) {u : V} (hu : u ∈ L) {f : H}
    (heq : ∀ v ∈ L, P.form u v = ⟪f, P.inclusion v⟫_ℝ) : u = S f := by
  apply P.injective
  apply ext_inner_left ℝ
  intro g
  calc
    ⟪g, P.inclusion u⟫_ℝ = P.form (S g) u := (h.form_apply g hu).symm
    _ = star (P.form u (S g)) := P.hermitian _ _
    _ = star (P.form (S f) (S g)) := by rw [heq _ (h.apply_mem g), h.form_apply f (h.apply_mem g)]
    _ = P.form (S g) (S f) := (P.hermitian _ _).symm
    _ = ⟪g, P.inclusion (S f)⟫_ℝ := h.form_apply g (h.apply_mem f)

/-- A compact form pair has at most one solution map on each trial subspace. -/
theorem IsSolutionMap.unique {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S₁ S₂ : H →L[ℝ] V} (h₁ : P.IsSolutionMap L S₁) (h₂ : P.IsSolutionMap L S₂) : S₁ = S₂ := by
  ext f
  exact h₂.eq_apply_of_mem (h₁.apply_mem f) (fun _ hv ↦ h₁.form_apply f hv)

grind_pattern IsSolutionMap.unique => P.IsSolutionMap L S₁, P.IsSolutionMap L S₂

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

/-- The inverse formulation of the tested evolution equation on the trial subspace.
If the pivot velocity is `z` and the forcing is `f`, then `Tₕ z + j u = Tₕ f`. -/
theorem IsSolutionMap.inclusion_comp_add_eq_of_equation {P : CompactFormPair ℝ V H}
    {S : Submodule ℝ V} {U : H →L[ℝ] V} (hU : P.IsSolutionMap S U) {u : V} (hu : u ∈ S) {z f : H}
    (heq : ∀ v ∈ S, ⟪z, P.inclusion v⟫_ℝ + P.form u v = ⟪f, P.inclusion v⟫_ℝ) :
    P.inclusion.comp U z + P.inclusion u = P.inclusion.comp U f := by
  have h := hU.eq_apply_of_mem hu (f := f - z) fun v hv ↦ by
    rw [inner_sub_left]
    linarith only [heq v hv]
  simp only [ContinuousLinearMap.comp_apply, h, map_sub]
  abel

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

/-- **The solution map reproduces eigenvectors.** A solution map `S₀` on `V` sends `λ j e` to `e`
for every variational eigenvector `e` of eigenvalue `λ`, `a(e, v) = λ ⟪j e, j v⟫` for every `v`. No
coercivity is needed: the existence of `S₀` makes the solutions of the variational problem
unique. -/
theorem IsSolutionMap.apply_smul_inclusion_of_mem_formEigenspace {P : CompactFormPair ℝ V H}
    {S₀ : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) {lam : ℝ} {e : V}
    (he : e ∈ P.formEigenspace lam) : S₀ (lam • P.inclusion e) = e := by
  -- The difference `d` satisfies `a(d, v) = 0` for every `v`, so `⟪f, j d⟫ = a(S₀ f, d) = 0` for
  -- every `f`, that is `j d = 0`.
  have hd (v : V) : P.form (S₀ (lam • P.inclusion e) - e) v = 0 := by
    simp [map_sub, sub_apply, h₀.form_apply _ Submodule.mem_top, mem_formEigenspace.1 he]
  refine sub_eq_zero.1 (P.injective (ext_inner_left ℝ fun f ↦ ?_))
  rw [← h₀.form_apply f Submodule.mem_top, P.hermitian, hd, star_zero, map_zero, inner_zero_right]

/-- **The solution operator on an eigenvector.** If `S₀` is the solution map on `V` and `u` is a
variational eigenvector of eigenvalue `λ`, then `⟪j u, j (S₀ (j u))⟫ = ‖j u‖² / λ`. If `λ = 0`, then
`j u = 0` and the value `0 / 0 = 0` is correct. -/
theorem IsSolutionMap.inner_inclusion_apply_inclusion_of_mem_formEigenspace
    {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) {lam : ℝ} {u : V}
    (hu : u ∈ P.formEigenspace lam) :
    ⟪P.inclusion u, P.inclusion (S₀ (P.inclusion u))⟫_ℝ = ‖P.inclusion u‖ ^ 2 / lam := by
  have h := inner_inclusion_eq_mul_inner_of_forall_form_apply_eq hu
    fun v ↦ h₀.form_apply (P.inclusion u) (Submodule.mem_top (x := v))
  rw [real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id_eq] at h
  rcases eq_or_ne lam 0 with rfl | hlam
  · have hu0 : P.inclusion u = 0 := by simpa using h
    simp [hu0]
  · rw [h, mul_div_cancel_left₀ _ hlam]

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
  exact ⟨_, hsol, fun S hS ↦ hS.unique hsol⟩

/-- When the Fréchet--Riesz operator of the form is invertible, a solution map on `V` is the
Lax--Milgram solution map `InnerProductSpace.formSolutionMap` of the form along the inclusion. -/
theorem IsSolutionMap.eq_formSolutionMap {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    S₀ = InnerProductSpace.formSolutionMap P.form hB P.inclusion :=
  ContinuousLinearMap.ext fun f ↦ InnerProductSpace.eq_formSolutionMap P.form hB P.inclusion
    fun _ ↦ h₀.form_apply f Submodule.mem_top

/-- When the Fréchet--Riesz operator of the form is invertible, for instance when the form is
coercive, and `H` is complete, the solution map on `V` is a compact operator `H → V`: it factors
as `B♯⁻¹ ∘ j†` with `j† : H → V` compact. -/
theorem IsSolutionMap.isCompactOperator [CompleteSpace H] {P : CompactFormPair ℝ V H}
    {S₀ : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    IsCompactOperator S₀ := by
  rw [h₀.eq_formSolutionMap hB]
  exact InnerProductSpace.isCompactOperator_formSolutionMap P.form hB P.isCompactOperator

/-- When the Fréchet--Riesz operator of the form is invertible, for instance when the form is
coercive, the solution map on `V` has dense range in `V`. -/
theorem IsSolutionMap.denseRange {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    DenseRange S₀ := by
  rw [h₀.eq_formSolutionMap hB]
  exact InnerProductSpace.denseRange_formSolutionMap P.form hB P.injective

end CompactFormPair

end TauCeti
