/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Group
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Piecewise

/-!
# Holonomy along piecewise `C¹` loops

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` and let `x₀` be a point of the
total space. The holonomy group `TauCeti.PrincipalBundle.holonomyGroup A x₀` is defined by the `C¹`
loops `ℝ → B` at the base point of `x₀`. Kobayashi and Nomizu use piecewise `C¹` loops: an element
`g` of `G` is a holonomy when the horizontal lift through `x₀` of such a loop on `[a, b]` ends at
`x₀ · g`, that is when `x₀` and `x₀ · g` are joined by a piecewise `C¹` horizontal curve
(`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift`).

A null-homotopic loop on `[a, b]` is one whose extension to `ℝ` by its value at the ends has trivial
class `TauCeti.FundamentalGroup.ofCurve` between `a` and `b`.

The holonomy of a piecewise `C¹` loop is always the holonomy of a `C¹` loop
(`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.mem_holonomySet`,
`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.mem_restrictedHolonomySet`). Conversely, every
holonomy of a `C¹` loop is the holonomy of a `C¹` loop whose horizontal lift exists
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_rest_of_mem_holonomySet`). So both classes of
loops have the same holonomies, also when `G` is not modelled on a complete space
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_holonomySet_iff_exists_isPiecewiseHorizontalLift`),
and they define the same holonomy group
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_holonomyGroup_iff_exists_isPiecewiseHorizontalLift`)
with the same centralizer
(`TauCeti.PrincipalBundle.IsConnectionForm.`
`mem_centralizer_holonomyGroup_iff_forall_isPiecewiseHorizontalLift`). The same holds for
null-homotopic loops and the restricted holonomy group
(`TauCeti.PrincipalBundle.IsConnectionForm.`
`mem_restrictedHolonomyGroup_iff_exists_isPiecewiseHorizontalLift`).

A piecewise `C¹` loop `γ` becomes a `C¹` loop `γ ∘ θ` after a change of time `θ` which stops at the
corners. This changes neither the end of the horizontal lift
(`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.exists_horizontalLift_comp_eq`) nor the loop
class.

## Main results

* `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.mem_holonomySet`: the holonomy of a piecewise
  `C¹` loop is the holonomy of a `C¹` loop.
* `TauCeti.PrincipalBundle.IsConnectionForm.mem_holonomyGroup_iff_exists_isPiecewiseHorizontalLift`:
  the holonomy group through piecewise `C¹` loops.
* `TauCeti.PrincipalBundle.IsConnectionForm.`
  `mem_centralizer_holonomyGroup_iff_forall_isPiecewiseHorizontalLift`: its centralizer.
* `TauCeti.PrincipalBundle.IsConnectionForm.`
  `mem_restrictedHolonomyGroup_iff_exists_isPiecewiseHorizontalLift`: the restricted holonomy group
  through null-homotopic piecewise `C¹` loops.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §4 (the holonomy groups, defined by piecewise `C¹` loops).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}

namespace IsPiecewiseHorizontalLift

variable {γ : ℝ → B} {a b : ℝ} {p : ℝ → ManifoldTotalSpace G P} {g : G}

/-- **The holonomy of a piecewise `C¹` loop is the holonomy of a `C¹` loop.** If a horizontal lift
of `γ` on `[a, b]` ends at the right translate by `g` of its initial point, then `g` is the holonomy
of a `C¹` loop based at the initial point. -/
theorem mem_holonomySet (hA : IsConnectionForm A) (h : IsPiecewiseHorizontalLift A γ a b p)
    (hg : p b = op g • p a) : g ∈ holonomySet A (p a) := by
  obtain ⟨θ, -, -, h0, h1, hγθ, hlift⟩ := h.exists_horizontalLift_comp_eq hA
  have hγa : γ a = proj G P (p a) := (h.proj_eq a (left_mem_Icc.2 h.lt.le)).symm
  have hγb : γ b = proj G P (p a) := by
    rw [← h.proj_eq b (right_mem_Icc.2 h.lt.le), hg, ManifoldTotalSpace.proj_smul]
  refine PrincipalBundle.mem_holonomySet.2 ⟨γ ∘ θ, 0, 1, hγθ, ?_, ?_,
    holonomy_eq_of_horizontalLift_eq ?_⟩
  · rw [comp_apply, h0 0 le_rfl, hγa]
  · rw [comp_apply, comp_apply, h0 0 le_rfl, h1 1 le_rfl, hγa, hγb]
  · rw [hlift, comp_apply, h1 1 le_rfl, hg]

/-- **The holonomy of a null-homotopic piecewise `C¹` loop is the holonomy of a null-homotopic `C¹`
loop.** The loop `γ` on `[a, b]` need not be continuous outside `[a, b]`: null-homotopy refers to
its extension by its values at the ends. -/
theorem mem_restrictedHolonomySet (hA : IsConnectionForm A)
    (h : IsPiecewiseHorizontalLift A γ a b p) (hg : p b = op g • p a)
    (ha : IccExtend h.lt.le ((Icc a b).domRestrict γ) a = proj G P (p a))
    (hb : IccExtend h.lt.le ((Icc a b).domRestrict γ) b = proj G P (p a))
    (hcl : FundamentalGroup.ofCurve h.continuous_IccExtend ha hb = 1) :
    g ∈ restrictedHolonomySet A (p a) := by
  -- Replace `γ` by its continuous extension `δ`.
  set δ := IccExtend h.lt.le ((Icc a b).domRestrict γ)
  have hδ : Continuous δ := h.continuous_IccExtend
  obtain ⟨θ, hθ, -, h0, h1, hγθ, hlift⟩ := (h.congr (γ' := δ)
    (fun t ht ↦ IccExtend_of_mem h.lt.le ((Icc a b).domRestrict γ) ht)
    (eqOn_refl p _)).exists_horizontalLift_comp_eq hA
  have ha' : δ (θ 0) = proj G P (p a) := by rw [h0 0 le_rfl, ha]
  have hb' : δ (θ 1) = proj G P (p a) := by rw [h1 1 le_rfl, hb]
  refine PrincipalBundle.mem_restrictedHolonomySet.2 ⟨δ ∘ θ, 0, 1, hγθ, ha', hb', ?_,
    holonomy_eq_of_horizontalLift_eq ?_⟩
  · refine (FundamentalGroup.ofCurve_comp hδ hθ.continuous ha' hb').trans (Eq.trans ?_ hcl)
    congr 1
    exacts [h0 0 le_rfl, h1 1 le_rfl]
  · rw [hlift, comp_apply, h1 1 le_rfl, hg]

end IsPiecewiseHorizontalLift

namespace IsConnectionForm

/-- **`C¹` loops and piecewise `C¹` loops have the same holonomies.** For a principal connection,
an element `g` of `G` is the holonomy of a `C¹` loop based at `x₀`
exactly when some piecewise `C¹` horizontal curve runs from `x₀` to `x₀ · g`. -/
theorem mem_holonomySet_iff_exists_isPiecewiseHorizontalLift (hA : IsConnectionForm A) {g : G} :
    g ∈ holonomySet A x₀ ↔ ∃ (γ : ℝ → B) (a b : ℝ) (p : ℝ → ManifoldTotalSpace G P),
      IsPiecewiseHorizontalLift A γ a b p ∧ p a = x₀ ∧ p b = op g • x₀ := by
  constructor
  · intro hg
    obtain ⟨σ, hσ, h₀, h₁, hπ, rfl⟩ := hA.exists_rest_of_mem_holonomySet hg
    exact ⟨σ, 0, 1, _, hA.isPiecewiseHorizontalLift_horizontalLift zero_lt_one hσ
      fun u _ ↦ hπ u, horizontalLift_self _ _ _ _,
      horizontalLift_eq_op_holonomy_smul ((h₁ 1 le_rfl).trans (h₀ 0 le_rfl).symm)⟩
  · rintro ⟨γ, a, b, p, hp, rfl, hg⟩
    exact hp.mem_holonomySet hA hg

/-- **The holonomy group through piecewise `C¹` loops.** For a principal connection, an element `g`
of `G` lies in the holonomy group at `x₀` exactly when some piecewise `C¹` horizontal curve runs
from `x₀` to `x₀ · g`. -/
theorem mem_holonomyGroup_iff_exists_isPiecewiseHorizontalLift (hA : IsConnectionForm A) {g : G} :
    g ∈ holonomyGroup A x₀ ↔ ∃ (γ : ℝ → B) (a b : ℝ) (p : ℝ → ManifoldTotalSpace G P),
      IsPiecewiseHorizontalLift A γ a b p ∧ p a = x₀ ∧ p b = op g • x₀ :=
  hA.mem_holonomyGroup.trans hA.mem_holonomySet_iff_exists_isPiecewiseHorizontalLift

/-- **The centralizer of the holonomy group through piecewise `C¹` loops.** For a principal
connection, an element `g` of `G` centralizes the holonomy group at `x₀`
exactly when it commutes with the holonomies of all piecewise `C¹` loops based at `x₀`. -/
theorem mem_centralizer_holonomyGroup_iff_forall_isPiecewiseHorizontalLift
    (hA : IsConnectionForm A) {g : G} :
    g ∈ Subgroup.centralizer (holonomyGroup A x₀ : Set G) ↔
      ∀ (γ : ℝ → B) (a b : ℝ) (p : ℝ → ManifoldTotalSpace G P) (k : G),
        IsPiecewiseHorizontalLift A γ a b p → p a = x₀ → p b = op k • x₀ → Commute g k := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hg γ a b p k hp hpa hpb
    exact (commute_iff_eq g k).2 (hg k
      (hA.mem_holonomyGroup_iff_exists_isPiecewiseHorizontalLift.2 ⟨γ, a, b, p, hp, hpa, hpb⟩)).symm
  · intro hg k hk
    obtain ⟨γ, a, b, p, hp, hpa, hpb⟩ :=
      hA.mem_holonomyGroup_iff_exists_isPiecewiseHorizontalLift.1 hk
    exact (hg γ a b p k hp hpa hpb).eq.symm

/-- **`C¹` loops and piecewise `C¹` loops give the same restricted holonomy group.** For a
principal connection, an element `g` of `G` lies in the restricted
holonomy group at `x₀` exactly when the horizontal lift through `x₀` of some null-homotopic
piecewise `C¹` loop `γ` on `[a, b]` ends at `x₀ · g`. Null-homotopy refers to the extension of `γ`
to `ℝ` by its values at the ends. -/
theorem mem_restrictedHolonomyGroup_iff_exists_isPiecewiseHorizontalLift (hA : IsConnectionForm A)
    {g : G} :
    g ∈ restrictedHolonomyGroup A x₀ ↔ ∃ (γ : ℝ → B) (a b : ℝ) (p : ℝ → ManifoldTotalSpace G P)
      (h : IsPiecewiseHorizontalLift A γ a b p)
      (ha : IccExtend h.lt.le ((Icc a b).domRestrict γ) a = proj G P x₀)
      (hb : IccExtend h.lt.le ((Icc a b).domRestrict γ) b = proj G P x₀),
      FundamentalGroup.ofCurve h.continuous_IccExtend ha hb = 1 ∧ p a = x₀ ∧ p b = op g • x₀ := by
  rw [hA.mem_restrictedHolonomyGroup]
  constructor
  · intro hg
    obtain ⟨σ, hσ, h₀, h₁, hπ, hcl, rfl⟩ := hA.exists_rest_of_mem_restrictedHolonomySet hg
    have h := hA.isPiecewiseHorizontalLift_horizontalLift zero_lt_one hσ fun u _ ↦ hπ u
    -- The extension of `σ` by its values at `0` and `1` agrees with `σ` on `[0, 1]`.
    have heq : EqOn σ (IccExtend h.lt.le ((Icc 0 1).domRestrict σ)) (uIcc 0 1) := fun t ht ↦
      (IccExtend_of_mem h.lt.le ((Icc 0 1).domRestrict σ) (uIcc_of_le (zero_le_one' ℝ) ▸ ht)).symm
    exact ⟨σ, 0, 1, _, h, (heq left_mem_uIcc).symm.trans (h₀ 0 le_rfl),
      (heq right_mem_uIcc).symm.trans (h₁ 1 le_rfl),
      (FundamentalGroup.ofCurve_congr hσ.continuous h.continuous_IccExtend _ _ heq).symm.trans hcl,
      horizontalLift_self _ _ _ _,
      horizontalLift_eq_op_holonomy_smul ((h₁ 1 le_rfl).trans (h₀ 0 le_rfl).symm)⟩
  · rintro ⟨γ, a, b, p, h, ha, hb, hcl, rfl, hg⟩
    exact h.mem_restrictedHolonomySet hA hg ha hb hcl

end IsConnectionForm

end PrincipalBundle

end TauCeti
