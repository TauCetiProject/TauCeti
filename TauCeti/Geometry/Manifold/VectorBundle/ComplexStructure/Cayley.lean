/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Endomorphism
public import TauCeti.Topology.VectorBundle.Complex.Cayley
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Symplectic.Cayley.Bundle.Smooth

/-!
# Regularity of Cayley paths of complex structures on symplectic vector bundles

For a field `σ` of symplectic forms on the fibres of a real vector bundle `V → B` of finite rank,
a complex structure `J₀` compatible with `σ` and a complex structure `J₁` tamed by `σ`, the Cayley
path `J_t = TauCeti.Bundle.ContinuousComplexStructure.cayleyPath h₀ h₁ t` of
`TauCeti.Topology.VectorBundle.Complex.Cayley` joins `J₀` to `J₁` through tame structures. This
file shows that over a manifold `B`, for `C^n` structures `J₀` and `J₁`, the path is jointly `C^n`
in the time and the base point, and that it is a continuous path in the space of `C^n` sections
of the endomorphism bundle `End(V)`, jointly in the time and in the two endpoints.

At `b`, the value of `J_t` is the rational expression `TauCeti.cayleyPathFormula` in `J₀ b` and
`J₁ b`, whose two denominators are invertible because `J₀ b` is compatible and `J₁ b` is tame.
This expression is `C^n` as a section of the endomorphism bundle along any `C^n` base map wherever
its two denominators are invertible (`ContMDiffAt.cayleyPathFormula_hom_bundle`, in
`TauCeti.Geometry.Symplectic.Cayley.Bundle.Smooth`), which gives the regularity of the path.

The space of `C^n` sections of `End(V)` carries the compact derivative topology
`ContMDiffSection.frameTopology`, the topology of uniform convergence of the derivatives of order
at most `n` on compact sets, for every `n` including `∞`. The Cayley path expression is smooth in
the time and the two endpoints where its denominators are invertible, and it commutes with
conjugation by linear isomorphisms, so it is a Nemytskii operator on sections
(`ContMDiffSection.continuous_frameTopology_of_apply_eq_hom_param`). Hence for continuous families
`K₀ p` and `K₁ p` of `C^n` endpoints and a continuous time `τ p`, the `C^n` sections
`J_(τ p)` from `K₀ p` to `K₁ p` depend continuously on `p` in this topology
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_family_frameTopology`). In
particular `t ↦ J_t` is a continuous path of `C^n` sections, on each compact set uniformly in
every derivative of order at most `n`
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_frameTopology`). The base `B`
need not be compact.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath`,
  `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath_family`: joint `C^n`
  regularity in the time and the base point.
* `TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_frameTopology`,
  `TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_family_frameTopology`:
  continuity of the Cayley paths in the compact derivative topology of `C^n` sections, jointly in
  the time and the endpoints.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (contractibility of the spaces of compatible and tame
  complex structures on a symplectic vector bundle).
-/

public section

noncomputable section

open Bundle Real
open scoped Manifold Topology ContDiff

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {σ : ∀ b, SymplecticForm (V b)} {J₀ J₁ : ContinuousComplexStructure F V}
  (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
  (h₁ : ∀ b, (σ b).Tames (J₁.almostComplexStructureAt b))

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ∞}

/-- **Smooth families of Cayley paths.** For families `K₀ p` of complex structures compatible with
`σ` and `K₁ p` of complex structures tamed by `σ`, depending `C^n` on a parameter `p` in a
manifold `P` in the sense that `(p, b) ↦ K₀ p b` and `(p, b) ↦ K₁ p b` are `C^n` sections of the
endomorphism bundle along the projection `P × B → B`, and a `C^n` time `τ p`, the Cayley paths
`(p, b) ↦ cayleyPath (K₀ p) (K₁ p) (τ p) b` form a `C^n` section along the same projection. -/
theorem contMDiff_cayleyPath_family {K₀ K₁ : P → ContinuousComplexStructure F V}
    (hc₀ : ∀ p b, (σ b).Compatible ((K₀ p).almostComplexStructureAt b))
    (hc₁ : ∀ p b, (σ b).Tames ((K₁ p).almostComplexStructureAt b))
    (hs₀ : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (K₀ q.1 q.2)))
    (hs₁ : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (K₁ q.1 q.2)))
    {τ : P → ℝ} (hτ : ContMDiff IP 𝓘(ℝ) n τ) :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (cayleyPath (hc₀ q.1) (hc₁ q.1) (τ q.1) q.2)) := by
  simp only [cayleyPath_apply]
  exact fun q₀ ↦ ContMDiffAt.cayleyPathFormula_hom_bundle contMDiffAt_snd
    (smoothTransition.contDiff.contMDiff.comp (hτ.comp contMDiff_fst)).contMDiffAt
    (hs₀ q₀) (hs₁ q₀)
    (isUnit_one_sub_mul_of_tames (hc₀ q₀.1 q₀.2).tames (hc₁ q₀.1 q₀.2))
    (isUnit_one_sub_smul_cayleyFormula (hc₀ q₀.1 q₀.2) (hc₁ q₀.1 q₀.2)
      (smoothTransition.abs_le_one (τ q₀.1)))

/-- **The Cayley path is jointly smooth.** For `C^n` structures `J₀` and `J₁`, `(t, b) ↦ J_t b` is
a `C^n` section of the endomorphism bundle of `V` along the projection `ℝ × B → B`. -/
theorem contMDiff_cayleyPath
    (hJ₀ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₀ b)))
    (hJ₁ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₁ b))) :
    ContMDiff (𝓘(ℝ).prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun p : ℝ × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) p.2
        (cayleyPath h₀ h₁ p.1 p.2)) :=
  -- This is the case of constant endpoint families, with the time as parameter.
  contMDiff_cayleyPath_family (K₀ := fun _ : ℝ ↦ J₀) (K₁ := fun _ : ℝ ↦ J₁) (fun _ ↦ h₀)
    (fun _ ↦ h₁) (hJ₀.comp contMDiff_snd) (hJ₁.comp contMDiff_snd) contMDiff_id

/-- For `C^n` structures `J₀` and `J₁`, the Cayley path at each time is a `C^n` section of the
endomorphism bundle of `V`. -/
theorem contMDiff_cayleyPath_apply
    (hJ₀ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₀ b)))
    (hJ₁ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₁ b)))
    (t : ℝ) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b
        (cayleyPath h₀ h₁ t b)) :=
  (contMDiff_cayleyPath h₀ h₁ hJ₀ hJ₁).comp (contMDiff_const.prodMk contMDiff_id)

/-! ### Continuity in the compact derivative topology -/

section Topology

variable [IsManifold IB ∞ B] [LocallyCompactSpace EB] [ContMDiffVectorBundle ∞ F V IB]
  {n : ℕ∞} {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun b : B ↦ V b →L[ℝ] V b)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → TopologicalSpace.Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)

/-- **Cayley paths depend continuously on the time and the endpoints in the `C^n` topology.** For
families `K₀ p` of complex structures compatible with `σ` and `K₁ p` of complex structures tamed by
`σ`, whose `C^n` sections `S₀ p` and `S₁ p` of the endomorphism bundle depend continuously on `p`
for the compact derivative topology of a covering frame system, and a continuous time `τ p`, the
`C^n` sections `S p` given by the Cayley paths `cayleyPath (K₀ p) (K₁ p) (τ p)` depend
continuously on `p`, for every order `n` including `∞`. -/
theorem continuous_cayleyPath_family_frameTopology (hcover : ∀ b, ∃ i, b ∈ U i)
    {X : Type*} [TopologicalSpace X] {K₀ K₁ : X → ContinuousComplexStructure F V}
    (hc₀ : ∀ p b, (σ b).Compatible ((K₀ p).almostComplexStructureAt b))
    (hc₁ : ∀ p b, (σ b).Tames ((K₁ p).almostComplexStructureAt b)) {τ : X → ℝ}
    {S₀ S₁ S : X → ContMDiffSection IB (F →L[ℝ] F) n (fun b ↦ V b →L[ℝ] V b)}
    (hS₀ : ∀ p b, S₀ p b = K₀ p b) (hS₁ : ∀ p b, S₁ p b = K₁ p b)
    (hS : ∀ p b, S p b = cayleyPath (hc₀ p) (hc₁ p) (τ p) b) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    Continuous τ → Continuous S₀ → Continuous S₁ → Continuous S := by
  intro _ hτ hS₀c hS₁c
  -- The open set of operator triples `(c, A, C)` where both denominators of the Cayley path
  -- expression `cayleyPathFormula c A C` are invertible.
  let O₁ : Set (ℝ × (F →L[ℝ] F) × (F →L[ℝ] F)) := {q | IsUnit (1 - q.2.1 * q.2.2)}
  have hO₁ : IsOpen O₁ := Units.isOpen.preimage
    (continuous_const.sub ((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd)))
  have hden : ContinuousOn (fun q : ℝ × (F →L[ℝ] F) × (F →L[ℝ] F) ↦
      1 - q.1 • cayleyFormula q.2.1 q.2.2) O₁ := fun q hq ↦ by
    have hAC : ContDiffAt ℝ 1 (fun q : ℝ × (F →L[ℝ] F) × (F →L[ℝ] F) ↦ q.2.1 * q.2.2) q :=
      (contDiffAt_fst.comp _ contDiffAt_snd).mul (contDiffAt_snd.comp _ contDiffAt_snd)
    have hC : ContDiffAt ℝ 1 (fun q : ℝ × (F →L[ℝ] F) × (F →L[ℝ] F) ↦
        cayleyFormula q.2.1 q.2.2) q := by
      simp only [cayleyFormula_def]
      exact ((contDiffAt_const.add hAC).mul ((contDiffAt_const.sub hAC).inverse hq)).neg
    exact (contDiffAt_const.sub (contDiffAt_fst.smul hC)).continuousAt.continuousWithinAt
  refine ContMDiffSection.continuous_frameTopology_of_apply_eq_hom_param e U hU hcover
    (g := fun q ↦ cayleyPathFormula q.1 q.2.1 q.2.2)
    (O := O₁ ∩ (fun q ↦ 1 - q.1 • cayleyFormula q.2.1 q.2.2) ⁻¹' {u | IsUnit u})
    (hden.isOpen_inter_preimage hO₁ Units.isOpen)
    (fun q hq ↦ (contDiffAt_cayleyPathFormula hq.1 hq.2).contDiffWithinAt)
    (smoothTransition.continuous.comp hτ) hS₀c hS₁c (fun p b L ↦ ?_) fun p b L ↦ ?_
  · -- Both denominators are invertible in the fibre, hence after conjugation.
    rw [hS₀ p b, hS₁ p b]
    exact ⟨(isUnit_one_sub_map_mul_map_iff L.conjContinuousAlgEquiv).2
        (isUnit_one_sub_mul_of_tames (hc₀ p b).tames (hc₁ p b)),
      (isUnit_one_sub_smul_cayleyFormula_map_iff L.conjContinuousAlgEquiv).2
        (isUnit_one_sub_smul_cayleyFormula (hc₀ p b) (hc₁ p b)
          (smoothTransition.abs_le_one (τ p)))⟩
  · rw [hS p b, hS₀ p b, hS₁ p b, cayleyPath_apply, map_cayleyPathFormula, Function.comp_apply]

/-- **The Cayley path is a continuous path of `C^n` sections.** For a complex structure `J₀`
compatible with `σ` and a complex structure `J₁` tamed by `σ`, given by `C^n` sections of the
endomorphism bundle, the `C^n` sections `S t` given by the Cayley path `cayleyPath h₀ h₁ t` depend
continuously on the time `t` for the compact derivative topology of a covering frame system, for
every order `n` including `∞`. -/
theorem continuous_cayleyPath_frameTopology (hcover : ∀ b, ∃ i, b ∈ U i)
    {S₀ S₁ : ContMDiffSection IB (F →L[ℝ] F) n (fun b ↦ V b →L[ℝ] V b)}
    (hS₀ : ∀ b, S₀ b = J₀ b) (hS₁ : ∀ b, S₁ b = J₁ b)
    {S : ℝ → ContMDiffSection IB (F →L[ℝ] F) n (fun b ↦ V b →L[ℝ] V b)}
    (hS : ∀ t b, S t b = cayleyPath h₀ h₁ t b) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    Continuous S := by
  intro _
  -- This is the case of constant endpoint families, with the time as parameter.
  exact continuous_cayleyPath_family_frameTopology e U hU hcover (K₀ := fun _ : ℝ ↦ J₀)
    (K₁ := fun _ : ℝ ↦ J₁) (fun _ ↦ h₀) (fun _ ↦ h₁) (S₀ := fun _ ↦ S₀) (S₁ := fun _ ↦ S₁)
    (fun _ ↦ hS₀) (fun _ ↦ hS₁) hS continuous_id continuous_const continuous_const

end Topology

end TauCeti.Bundle.ContinuousComplexStructure
