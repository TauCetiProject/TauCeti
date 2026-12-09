/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Fibre scaling on the associated bundle `G ×_K V`

Let `K` be a closed subgroup of a finite-dimensional real Lie group `G`, acting smoothly and
linearly on a finite-dimensional real vector space `V`. The balanced product `G ×_K V`
(`TauCeti.BalancedProduct.rightTranslationChartedSpace`) is the vector bundle over `G ⧸ K`
associated to `V`, and its fibres can be scaled: for a real `t`, the map

`[g, v] ↦ [g, t • v]` (`TauCeti.BalancedProduct.fiberScaling`)

is well defined because the action of `K` commutes with real scalars, as an action by continuous
additive maps does (`ContinuousConstSMul.smulCommClass_real`). It commutes with the action of `G`
(`TauCeti.BalancedProduct.fiberScaling_smul`), it is the identity for `t = 1`
(`TauCeti.BalancedProduct.fiberScaling_one`), scaling by `s` after `t` is scaling by `s * t`
(`TauCeti.BalancedProduct.fiberScaling_fiberScaling`), it fixes the zero section `[g, 0]`
(`TauCeti.BalancedProduct.fiberScaling_mk_zero`), and for `t = 0` it retracts `G ×_K V` onto the
zero section, the orbit of `[1, 0]` (`TauCeti.BalancedProduct.exists_fiberScaling_zero_eq_smul`).
It is jointly smooth in the point and in `t`
(`TauCeti.BalancedProduct.contMDiff_fiberScaling_prod`), since it lifts along local sections of
the submersion `G × V → G ×_K V` to `(g, v) ↦ (g, t • v)`.

So `t ↦ fiberScaling t`, `t ∈ [0, 1]`, is a smooth `G`-equivariant homotopy from the retraction onto
the zero section to the identity, which fixes the zero section at all times. Its homotopy operator
turns closed forms vanishing along the zero section into primitives, as in the relative Poincaré
lemma, and since the homotopy is equivariant these primitives are invariant under `G`, even when
`G` is not compact and no averaging is available.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §6.2 (the relative Poincaré lemma by fibre scaling).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, §2.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.BalancedProduct

variable {G : Type*} [Group G] {K : Subgroup G} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MulAction K V] [SMulCommClass K ℝ V]

variable (K) in
/-- **Fibre scaling** of the associated bundle `G ×_K V`: the map `[g, v] ↦ [g, t • v]`, well
defined because the action of `K` on `V` commutes with real scalars. -/
def fiberScaling (t : ℝ) : BalancedProduct K K.RightTranslation V →
    BalancedProduct K K.RightTranslation V :=
  mapRight (fun v : V ↦ t • v) fun k v ↦ (smul_comm k t v).symm

/-- Fibre scaling sends `[g, v]` to `[g, t • v]`. -/
@[simp]
theorem fiberScaling_mk (t : ℝ) (g : K.RightTranslation) (v : V) :
    fiberScaling K t (mk K g v) = mk K g (t • v) :=
  mapRight_mk _ _ g v

/-- Fibre scaling by `1` is the identity. -/
@[simp]
theorem fiberScaling_one : fiberScaling K 1 = (id : BalancedProduct K K.RightTranslation V → _) :=
  funext fun y ↦ y.induction_on_toRightTranslation fun g v ↦ by simp

/-- Fibre scaling commutes with the action of `G` by left multiplication. -/
@[simp]
theorem fiberScaling_smul (t : ℝ) (k : G) (y : BalancedProduct K K.RightTranslation V) :
    fiberScaling K t (k • y) = k • fiberScaling K t y :=
  y.induction_on_toRightTranslation fun g v ↦ by simp

/-- Fibre scaling by `s` after fibre scaling by `t` is fibre scaling by `s * t`. -/
@[simp]
theorem fiberScaling_fiberScaling (s t : ℝ) (y : BalancedProduct K K.RightTranslation V) :
    fiberScaling K s (fiberScaling K t y) = fiberScaling K (s * t) y :=
  y.induction_on_toRightTranslation fun g v ↦ by simp [mul_smul]

/-- Fibre scaling fixes the zero section: `[g, 0]` is sent to itself. -/
theorem fiberScaling_mk_zero (t : ℝ) (g : K.RightTranslation) :
    fiberScaling K t (mk K g (0 : V)) = mk K g 0 := by
  simp

/-- **Fibre scaling by `0` is a retraction onto the zero section**: it sends every point of
`G ×_K V` into the orbit of `[1, 0]` under `G`. -/
theorem exists_fiberScaling_zero_eq_smul (y : BalancedProduct K K.RightTranslation V) :
    ∃ g : G, fiberScaling K 0 y = g • mk K (K.toRightTranslation 1) (0 : V) :=
  y.induction_on_toRightTranslation fun g v ↦ ⟨g, by simp⟩

/-- **Neighbourhoods of `[1, 0]` stable under fibre scaling.** Every neighbourhood `U` of
`[1, 0]` in `G ×_K V` contains an open neighbourhood of `[1, 0]` that is mapped into itself by
fibre scaling by every `t ∈ [0, 1]`: the image of `O × B` for a neighbourhood `O` of `1` in `G`
and a ball `B` about `0` in `V`. -/
theorem exists_isOpen_subset_fiberScaling_mem [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousConstSMul K V]
    {U : Set (BalancedProduct K K.RightTranslation V)}
    (hU : U ∈ nhds (mk K (K.toRightTranslation 1) (0 : V))) :
    ∃ W₀ : Set (BalancedProduct K K.RightTranslation V), IsOpen W₀ ∧
      mk K (K.toRightTranslation 1) (0 : V) ∈ W₀ ∧ W₀ ⊆ U ∧
      ∀ y ∈ W₀, ∀ t ∈ Icc (0 : ℝ) 1, fiberScaling K t y ∈ W₀ := by
  have hq : Continuous (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × V))) :=
    continuous_quotient_mk'
  obtain ⟨O, hO, B, hB, hOB⟩ := mem_nhds_prod_iff.1 (hq.continuousAt.preimage_mem_nhds hU)
  obtain ⟨O', hO'O, hO', h1O'⟩ := mem_nhds_iff.1 hO
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨Quotient.mk _ '' (O' ×ˢ Metric.ball 0 r),
    isOpenMap_quotient_mk'_mul _ (hO'.prod Metric.isOpen_ball),
    ⟨(K.toRightTranslation 1, 0), ⟨h1O', Metric.mem_ball_self hr⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hOB ⟨hO'O hx.1, hrB hx.2⟩
  · rintro _ ⟨x, hx, rfl⟩ t ht
    refine ⟨(x.1, t • x.2), ⟨hx.1, ?_⟩, (fiberScaling_mk t x.1 x.2).symm⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hx.2)

section Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [IsClosed (K : Set G)] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]

/-- **Fibre scaling is jointly smooth** in the point of `G ×_K V` and the scale `t`. Through a
local section `s` of the submersion `G × V → G ×_K V` it reads `y ↦ [(s y).1, t • (s y).2]`. -/
theorem contMDiff_fiberScaling_prod :
    letI := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    ContMDiff (𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) ∞
      (fun p : BalancedProduct K K.RightTranslation V × ℝ ↦ fiberScaling K p.2 p.1) := by
  let _ := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  have hq := isSubmersion_quotientMk_rightTranslation (K := K) (Z := V) (I := I)
    (IZ := 𝓘(ℝ, V)) (F := F)
  intro p
  obtain ⟨U, hU, hpU, s, hs, hqs⟩ := hq.exists_contMDiffOn_section_of_surjective
    Quotient.mk_surjective p.1
  -- Over `U`, fibre scaling is the projection of `(y, t) ↦ ((s y).1, t • (s y).2)`.
  have hlift : ContMDiffOn (𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) ∞
      (fun q : BalancedProduct K K.RightTranslation V × ℝ ↦
        Quotient.mk (MulAction.orbitRel K (K.RightTranslation × V))
          ((s q.1).1, q.2 • (s q.1).2)) (U ×ˢ univ) := by
    have hs₁ : ContMDiffOn (𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)).prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, V)) ∞ (fun q : BalancedProduct K K.RightTranslation V × ℝ ↦ s q.1)
        (U ×ˢ univ) :=
      hs.comp contMDiff_fst.contMDiffOn fun q hq ↦ hq.1
    refine hq.contMDiff.comp_contMDiffOn ?_
    exact (contMDiff_fst.comp_contMDiffOn hs₁).prodMk
      (contMDiffOn_snd.smul (contMDiff_snd.comp_contMDiffOn hs₁))
  have hEq :
      (fun q : BalancedProduct K K.RightTranslation V × ℝ ↦ fiberScaling K q.2 q.1) =ᶠ[nhds p]
      fun q ↦ Quotient.mk (MulAction.orbitRel K (K.RightTranslation × V))
        ((s q.1).1, q.2 • (s q.1).2) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hpU, mem_univ p.2⟩] with q hq
    conv_lhs => rw [← hqs q.1 hq.1]
    exact fiberScaling_mk q.2 (s q.1).1 (s q.1).2
  exact ((hlift p ⟨hpU, mem_univ _⟩).contMDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hpU, mem_univ _⟩)).congr_of_eventuallyEq hEq

end Manifold

end TauCeti.BalancedProduct
