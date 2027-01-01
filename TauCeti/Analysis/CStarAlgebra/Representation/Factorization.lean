/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.EssentialSubspace
import TauCeti.Analysis.CStarAlgebra.CohenFactorization
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Cohen–Hewitt factorization for Hilbert-space representations

Applies `TauCeti.Analysis.CStarAlgebra.CohenFactorization` to a Hilbert-space representation
`π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`: `π.essentialSubspace` already equals `⋃ a, Set.range (π a)`
(`coe_essentialSubspace_eq_iUnion_range`), so `π` is nondegenerate iff `H = π(A)H`
(`isNondegenerate_iff_iUnion_range_eq_univ`), and every vector factors as `ξ = π a η` with `‖a‖ ≤ 1`
and `η` arbitrarily close to `ξ` (`IsNondegenerate.exists_apply_eq_of_pos`).

The essential projection for a closed subalgebra `B` commutes with `π d` whenever
`d * b - σ b * d ∈ B` for every `b : B` and a map `σ : B → B` with dense range
(`NonUnitalStarSubalgebra.commute_starProjection_essentialSubspace_of_denseRange`)
and is the strong limit of
a represented left approximate unit
(`NonUnitalStarAlgHom.tendsto_apply_starProjection_essentialSubspace`).

## References

* E. C. Lance, *Hilbert C\*-Modules*, London Math. Soc. Lecture Note Series 210, Proposition 1.8.
* Iain Raeburn and Dana Williams, *Morita Equivalence and Continuous-Trace C\*-Algebras*,
  Proposition 2.31.
-/

public section
noncomputable section

namespace NonUnitalStarAlgHom

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def repActionCLM (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : A →L[ℂ] H →L[ℂ] H :=
  LinearMap.mkContinuous ⟨⟨⇑π, map_add π⟩, map_smul π⟩ 1 fun a => by simpa using norm_apply_le π a

private lemma essentialSubmodule_repActionCLM (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (repActionCLM π).essentialSubmodule = π.essentialSubspace := by
  rw [ContinuousLinearMap.essentialSubmodule_eq_topologicalClosure_span,
    π.essentialSubspace_eq_topologicalClosure_span]
  congr 2
  ext z
  simp [repActionCLM, Prod.exists]

/-- **Cohen–Hewitt factorization for nondegenerate representations.** Every `ξ : H` factors as
`ξ = π a η` with `‖a‖ ≤ 1` and `η` arbitrarily close to `ξ`. -/
theorem IsNondegenerate.exists_apply_eq_of_pos {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : π.IsNondegenerate) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a η, ‖a‖ ≤ 1 ∧ ‖η - ξ‖ < ε ∧ π a η = ξ := by
  have hx : ξ ∈ (repActionCLM π).essentialSubmodule := by
    rw [essentialSubmodule_repActionCLM, π.isNondegenerate_iff_essentialSubspace_eq_top.mp hπ]
    exact Submodule.mem_top
  obtain ⟨a, η, ha, -, hη, hfac⟩ :=
    (repActionCLM π).exists_norm_le_one_apply_eq_of_mem_essentialSubmodule
      (fun a b v => by simp [repActionCLM, mul_apply_eq_comp]) hx hε
  exact ⟨a, η, ha, hη, hfac⟩

/-- Every `ξ : H` factors as `ξ = π a η` when `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)` is nondegenerate. -/
theorem IsNondegenerate.exists_apply_eq {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : π.IsNondegenerate) (ξ : H) : ∃ a η, π a η = ξ :=
  let ⟨a, η, _, _, h⟩ := hπ.exists_apply_eq_of_pos ξ one_pos; ⟨a, η, h⟩

/-- By Cohen–Hewitt factorization, `π.essentialSubspace` already equals `⋃ a, Set.range (π a)` as a
set, without taking linear spans or closures. -/
theorem coe_essentialSubspace_eq_iUnion_range (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (π.essentialSubspace : Set H) = ⋃ a, Set.range (π a) := by
  rw [← essentialSubmodule_repActionCLM]
  exact (repActionCLM π).coe_essentialSubmodule_eq_iUnion_range fun a b v => by
    simp [repActionCLM, mul_apply_eq_comp]

/-- A Hilbert-space representation `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)` is nondegenerate if and only if
every vector in `H` lies in the range of some `π a` (`H = π(A)H`). -/
theorem isNondegenerate_iff_iUnion_range_eq_univ {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} :
    π.IsNondegenerate ↔ (⋃ a, Set.range (π a)) = Set.univ := by
  rw [π.isNondegenerate_iff_essentialSubspace_eq_top, ← SetLike.coe_set_eq,
    π.coe_essentialSubspace_eq_iUnion_range, Submodule.top_coe]

open Filter Topology

/-- A left approximate unit acts in a representation by operators converging strongly to
the orthogonal projection onto its essential subspace. -/
theorem tendsto_apply_starProjection_essentialSubspace {H C ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NonUnitalCStarAlgebra C] (π : C →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {l : Filter ι} {e : ι → C}
    (he : ∀ x : C, Tendsto (fun i => e i * x) l (𝓝 x)) (v : H) :
    Tendsto (fun i => π (e i) v) l (𝓝 (π.essentialSubspace.starProjection v)) := by
  have hv : π.essentialSubspace.starProjection v ∈ (π.essentialSubspace : Set H) :=
    π.essentialSubspace.starProjection_apply_mem v
  rw [π.coe_essentialSubspace_eq_iUnion_range, Set.mem_iUnion] at hv
  obtain ⟨k, w, hkw⟩ := hv
  have h : ∀ i, π (e i) v = π (e i * k) w := fun i => by
    rw [map_mul, mul_apply_eq_comp, hkw, π.apply_starProjection_essentialSubspace]
  rw [← hkw]
  simp only [h]
  exact (((ContinuousLinearMap.apply ℂ H w).continuous.comp (repActionCLM π).continuous).tendsto
    k).comp (he k)

end NonUnitalStarAlgHom

namespace NonUnitalStarSubalgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] (B : NonUnitalStarSubalgebra ℂ A)
  [IsClosed (B : Set A)]

/-- If the twisted commutators with `d` lie in the closed star subalgebra `B` and the twist
has dense range, then the essential projection for the restricted representation commutes with
the action of `d`. -/
theorem commute_starProjection_essentialSubspace_of_denseRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {d : A}
    {σ : B → B} (hσ : DenseRange σ) (hd : ∀ b : B, d * b - σ b * d ∈ B) :
    Commute (π.comp (NonUnitalStarSubalgebraClass.subtype B)).essentialSubspace.starProjection
      (π d) := by
  set πB := π.comp (NonUnitalStarSubalgebraClass.subtype B) with hπBdef
  set K := πB.essentialSubspace
  have hπB (b : B) : πB b = π b := by
    rw [hπBdef, NonUnitalStarAlgHom.comp_apply,
      NonUnitalStarSubalgebraClass.coe_subtype]
  have htw : ∀ (b : B) (w : H), π d (πB b w) = πB ⟨_, hd b⟩ w + πB (σ b) (π d w) := fun b w => by
    simp only [hπB, ← mul_apply_eq_comp, ← add_apply, ← map_mul, ← map_add, sub_add_cancel]
  have hK : ∀ w ∈ K, π d w ∈ K := by
    intro w hw
    rw [← SetLike.mem_coe] at hw
    rw [πB.coe_essentialSubspace_eq_iUnion_range, Set.mem_iUnion] at hw
    obtain ⟨b, x, rfl⟩ := hw
    rw [htw]
    exact K.add_mem (πB.apply_mem_essentialSubspace _ _) (πB.apply_mem_essentialSubspace _ _)
  have hK' : ∀ w ∈ Kᗮ, π d w ∈ Kᗮ := by
    intro w hw
    rw [πB.mem_orthogonal_essentialSubspace_iff] at hw ⊢
    intro c
    refine hσ.induction_on c (p := fun b ↦ πB b (π d w) = 0)
      (isClosed_eq ((ContinuousLinearMap.apply ℂ H (π d w)).continuous.comp
        (NonUnitalStarAlgHom.repActionCLM πB).continuous)
        continuous_const) fun b ↦ ?_
    have h := htw b w
    have h₀ : πB ⟨_, hd b⟩ w = 0 := hw _
    rw [hw b, map_zero, h₀, zero_add] at h
    exact h.symm
  apply Submodule.isReducing_coe_iff_commute_starProjection.mp
  exact (Submodule.isReducing_iff _ _).mpr
    ⟨(Module.End.mem_invtSubmodule _).mpr fun w hw => hK w hw,
      (Module.End.mem_invtSubmodule _).mpr fun w hw => hK' w hw⟩

end NonUnitalStarSubalgebra
