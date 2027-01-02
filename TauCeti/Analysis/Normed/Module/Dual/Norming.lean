/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Semicontinuity.Lindelof
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Operator.Norming

/-!
# Norming subsets of the continuous dual

On a separable subset of a seminormed space, any prescribed family of continuous linear
functionals recovering the norm has a countable subfamily with the same property.
The family need not be norm separable, and the space need not be complete.
The extraction uses Mathlib's `exists_countable_lowerSemicontinuous_isLUB`.
This is useful for reducing scalar measurability tests to countably many functions.
Applied to the differences of points of a separable set in a real or complex normed space, it
gives a sequence of functionals of norm at most one separating the points of that set
(`TopologicalSpace.IsSeparable.exists_seq_dual_injOn`).

On a compact set, finitely many functionals detect all vectors outside a given norm ball
(`IsCompact.exists_finset_dual_detect_norm`). This allows scalar convergence tests to control
norm tails when the laws are uniformly tight.

A finite-dimensional subspace of a real or complex normed space has a finite norming set of
functionals in the dual unit ball, with any prescribed loss `A > 1`
(`Submodule.exists_finset_strongDual_norming`). This is the dual form of the operator statement
`Submodule.exists_finset_norming`, applied in the bidual.

A norming subspace of the dual also admits, for each `t < 1`, a choice of norm-one-bounded
functionals almost attaining the norm at every point (`TauCeti.exists_norming_selection`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §1.1, especially Corollary 1.1.10.
-/

public section

open Set TopologicalSpace

section Extraction

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A family of dual tests recovering the norm on a separable set contains a countable
subfamily recovering the norm on that same set. In particular, a prescribed 1-norming
subset of the dual unit ball admits countable norming tests. -/
theorem TopologicalSpace.IsSeparable.exists_countable_dual_norming_subset
    {s : Set E} (hs : IsSeparable s) {D : Set (StrongDual 𝕜 E)}
    (hD : ∀ x ∈ s, IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' D) ‖x‖) :
    ∃ D' ⊆ D, D'.Countable ∧
      ∀ x ∈ s, IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' D') ‖x‖ := by
  classical
  have := hs.secondCountableTopology
  let F : StrongDual 𝕜 E → s → ℝ := fun φ x ↦ ‖φ x‖
  have hF : IsLUB (F '' D) (fun x : s ↦ ‖(x : E)‖) := by
    rw [isLUB_pi]
    intro x
    simpa only [← image_comp, Function.comp_def, F] using hD x x.property
  obtain ⟨G, hGD, hGc, hG⟩ := exists_countable_lowerSemicontinuous_isLUB
    (𝓕 := F '' D) (by
      rintro _ ⟨φ, -, rfl⟩
      exact (φ.continuous.comp continuous_subtypeVal).norm.lowerSemicontinuous) hF
  choose φ hφD hφ using fun g : G ↦ hGD g.property
  have : Countable G := hGc.to_subtype
  have himage : F '' range φ = G := by
    ext g
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hφ u ▸ u.property
    · intro hg
      exact ⟨φ ⟨g, hg⟩, mem_range_self _, hφ ⟨g, hg⟩⟩
  refine ⟨range φ, range_subset_iff.mpr hφD, countable_range _, ?_⟩
  intro x hx
  have := (isLUB_pi.mp hG) (⟨x, hx⟩ : s)
  rw [← himage] at this
  simpa only [← image_comp, Function.comp_def, F] using this

end Extraction

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The dual unit ball contains countably many tests recovering the norm on any separable
set in a real or complex seminormed space. No completeness assumption is needed. -/
theorem TopologicalSpace.IsSeparable.exists_countable_dual_norming
    {s : Set E} (hs : IsSeparable s) :
    ∃ D : Set (StrongDual 𝕜 E), D.Countable ∧ (∀ φ ∈ D, ‖φ‖ ≤ 1) ∧
      ∀ x ∈ s, IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' D) ‖x‖ := by
  have hnorm (x : E) :
      IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' {φ | ‖φ‖ ≤ 1}) ‖x‖ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      simpa using φ.le_of_opNorm_le hφ x
    · intro r hr
      obtain ⟨φ, hφ, hx⟩ := exists_dual_vector'' 𝕜 x
      have := hr (mem_image_of_mem (fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) hφ)
      simpa [hx] using this
  obtain ⟨D, hD, hDc, hDn⟩ := hs.exists_countable_dual_norming_subset (fun x _ ↦ hnorm x)
  exact ⟨D, hDc, hD, hDn⟩

variable (𝕜) in
/-- Countably many continuous linear functionals of norm at most one separate the points of a
norm-separable set in a real or complex normed space. -/
theorem TopologicalSpace.IsSeparable.exists_seq_dual_injOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {s : Set F} (hs : IsSeparable s) :
    ∃ f : ℕ → StrongDual 𝕜 F, (∀ n, ‖f n‖ ≤ 1) ∧ InjOn (fun x n ↦ f n x) s := by
  -- Functionals norming the separable set of differences `x - y` separate the points of `s`.
  obtain ⟨D, hDc, hD, hDn⟩ :=
    ((hs.prod hs).image (continuous_fst.sub continuous_snd)).exists_countable_dual_norming (𝕜 := 𝕜)
  obtain ⟨f, hf⟩ := (hDc.insert 0).exists_eq_range (insert_nonempty 0 D)
  have hf1 : ∀ φ ∈ range f, ‖φ‖ ≤ 1 := hf ▸ forall_mem_insert.2 ⟨by simp, hD⟩
  refine ⟨f, forall_mem_range.1 hf1, fun x hx y hy hxy ↦ ?_⟩
  have hxy0 : ‖x - y‖ ≤ 0 := (hDn _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).2 <| by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨n, rfl⟩ : φ ∈ range f := hf ▸ mem_insert_of_mem 0 hφ
    simp [congrFun hxy n]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hxy0)

variable (𝕜) in
/-- On a compact set, finitely many functionals from the dual unit ball detect every vector
whose norm is at least `ε`, with any threshold `c < ε`. -/
theorem IsCompact.exists_finset_dual_detect_norm {K : Set E} (hK : IsCompact K)
    {c ε : ℝ} (hc : c < ε) :
    ∃ s : Finset (StrongDual 𝕜 E), (∀ φ ∈ s, ‖φ‖ ≤ 1) ∧
      ∀ x ∈ K, ε ≤ ‖x‖ → ∃ φ ∈ s, c < ‖φ x‖ := by
  classical
  let D := {φ : StrongDual 𝕜 E // ‖φ‖ ≤ 1}
  obtain ⟨s, hs⟩ :=
    (hK.inter_right (isClosed_le continuous_const continuous_norm)).elim_finite_subcover
    (fun φ : D ↦ {x | c < ‖φ.val x‖})
    (fun φ ↦ isOpen_lt continuous_const φ.val.continuous.norm) (by
      rintro x ⟨_, hxε⟩
      obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' 𝕜 x
      refine mem_iUnion.2 ⟨⟨φ, hφ⟩, ?_⟩
      simpa only [mem_ofPred_eq, hφx, RCLike.norm_ofReal, Real.norm_eq_abs,
        abs_norm] using hc.trans_le hxε)
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hφ
    exact ψ.property
  · intro x hxK hxε
    have hx := hs ⟨hxK, hxε⟩
    simp only [mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨φ, hφ, hxφ⟩ := hx
    exact ⟨φ.val, Finset.mem_image_of_mem _ hφ, hxφ⟩

end RCLike

section Finite

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A finite-dimensional subspace of a normed space has a finite norming set of functionals in
the dual unit ball, with any loss `A > 1`. This also covers the zero subspace. -/
theorem Submodule.exists_finset_strongDual_norming (F : Submodule 𝕜 E) [FiniteDimensional 𝕜 F]
    {A : ℝ} (hA : 1 < A) :
    ∃ t : Finset (StrongDual 𝕜 E), (∀ g ∈ t, ‖g‖ ≤ 1) ∧ ∀ x ∈ F, ∃ g ∈ t, ‖x‖ ≤ A * ‖g x‖ := by
  -- Apply the operator statement to the image of `F` under the isometric bidual inclusion.
  let J := NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜
  -- `J x` evaluates functionals at `x`; this holds by definition of the bidual inclusion.
  have hJ (x : E) (g : StrongDual 𝕜 E) : J x g = g x := rfl
  obtain ⟨t, ht, hnorm⟩ := (F.map J.toLinearMap).exists_finset_norming hA
  refine ⟨t, ht, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, hxg⟩ := hnorm (J x) (Submodule.mem_map_of_mem hx)
  exact ⟨g, hg, by rwa [J.norm_map, hJ] at hxg⟩

end Finite

/-- For a contractive pairing `J`, evaluation embeds `X` isometrically in the dual of `Y`
exactly when testing against the unit ball of `Y` recovers the norm of every `x : X`. -/
theorem ContinuousLinearMap.isometry_flip_iff_norming {𝕜 X Y : Type*} [DenselyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (J : Y →L[𝕜] StrongDual 𝕜 X) (hJ : ‖J‖ ≤ 1) :
    Isometry J.flip ↔ ∀ x : X, ∀ r < ‖x‖, ∃ y : Y, ‖y‖ ≤ 1 ∧ r < ‖J y x‖ := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  constructor
  · intro h x r hr
    obtain ⟨y, hy, hry⟩ := (J.flip x).exists_lt_apply_of_lt_opNorm (hr.trans_eq (h x).symm)
    exact ⟨y, hy.le, hry⟩
  intro h x
  refine le_antisymm ?_ (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  · simpa only [one_mul] using J.flip.le_of_opNorm_le (J.opNorm_flip.trans_le hJ) x
  obtain ⟨y, hy, hry⟩ := h x r hr
  exact hry.le.trans ((J.flip x).unit_le_opNorm y hy)

section Selection

namespace TauCeti

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Submodule 𝕜 (StrongDual 𝕜 X)}

/-- A norming subspace `Y` admits, for each `t < 1`, a choice of functionals `ψ c ∈ Y` of norm
at most one with `t ‖c‖ ≤ ‖ψ c c‖`, and `ψ 0 = 0`. -/
theorem exists_norming_selection
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {t : ℝ} (ht : t < 1) :
    ∃ ψ : X → StrongDual 𝕜 X, ψ 0 = 0 ∧ ∀ c, ψ c ∈ Y ∧ ‖ψ c‖ ≤ 1 ∧ t * ‖c‖ ≤ ‖ψ c c‖ := by
  classical
  -- Where `‖c‖ = 0` the zero functional works; elsewhere `t ‖c‖ < ‖c‖`.
  have H (c : X) (hc : ‖c‖ ≠ 0) : ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ t * ‖c‖ ≤ ‖y c‖ := by
    obtain ⟨y, hy, hy1, hlt⟩ :=
      hY c (t * ‖c‖) (by nlinarith [(norm_nonneg c).lt_of_ne' hc])
    exact ⟨y, hy, hy1, hlt.le⟩
  choose ψ hψY hψ1 hψ using H
  refine ⟨fun c ↦ if hc : ‖c‖ = 0 then 0 else ψ c hc, by simp, fun c ↦ ?_⟩
  by_cases hc : ‖c‖ = 0
  · simp [hc]
  · simpa [hc] using ⟨hψY c hc, hψ1 c hc, hψ c hc⟩

end TauCeti

end Selection
