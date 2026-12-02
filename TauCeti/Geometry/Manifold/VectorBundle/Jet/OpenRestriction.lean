/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Restriction of higher jets to open subsets

For an open subset `U` of a manifold `M` with a boundaryless model, the jets over `x ∈ U`
of a vector bundle `V` are canonically identified with the jets of its restriction `V|_U`.
`Opens.restrictJetEquiv` keeps the derivative tuple in the inherited chart and
trivialization. This identifies the jets of a section and its restriction
(`TopologicalSpace.Opens.restrictJetEquiv_jet`) and commutes with jet truncation
(`TopologicalSpace.Opens.truncate_restrictJetEquiv`).
`TopologicalSpace.Opens.coordChange_restrictJet_of_target_mem_nhds` identifies the coordinate
changes whenever the inherited chart target is a neighborhood, even for models with boundary.
`TopologicalSpace.Opens.coordChange_restrictJet` specializes this to boundaryless models, and
`TopologicalSpace.Opens.trivializationAt_restrictJetEquiv_snd` identifies the fiber coordinates
in inherited charts, including charts centered away from the base point. Using the coordinate
formulas of `TauCeti.JetBundle`, these comparisons let one restrict fiberwise jet factorizations
of differential operators to open subsets without changing their inherited coordinate formulas.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.2–12.5 and 12.16–12.17, for jets of local sections.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TopologicalSpace.Opens

open TauCeti TauCeti.JetBundle

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {r : ℕ}

/-- If the target of the inherited extended chart at `j` is a neighborhood of the coordinate
of `y`, the restricted jet coordinate change equals the ambient one. -/
theorem coordChange_restrictJet_of_target_mem_nhds (U : Opens M) {i j y : U}
    (htarget : (extChartAt I j).target ∈ 𝓝 (extChartAt I j y)) :
    coordChange I F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) r i j y =
      coordChange I F V r (i : M) (j : M) (y : M) := by
  rw [coordChange_def, coordChange_def, ← U.extChartAt_apply j y]
  apply symmetricJetCoordChange_congr
  · filter_upwards [htarget] with z hz
    simp only [Function.comp_apply, U.extChartAt_apply, U.coe_extChartAt_symm_apply j hz]
  · filter_upwards [htarget] with z hz
    let f : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hpull (x : U) : trivializationAt F (f *ᵖ V) x =
        (trivializationAt F V (x : M)).pullback f :=
      FiberBundle.pullback_trivializationAt' (F := F) (E := V) f x
    have hinv : f ((extChartAt I j).symm z) = (extChartAt I (j : M)).symm z :=
      U.coe_extChartAt_symm_apply j hz
    simp only [FirstJetBundle.fiberCoordChange_apply, hpull, Trivialization.coordChangeL_pullback,
      hinv]

variable [I.Boundaryless]

/-- In the source of the inherited extended chart at `j` in a boundaryless model, the restricted
jet coordinate change equals the ambient one. -/
theorem coordChange_restrictJet (U : Opens M) {i j y : U}
    (hy : y ∈ (extChartAt I j).source) :
    coordChange I F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) r i j y =
      coordChange I F V r (i : M) (j : M) (y : M) :=
  U.coordChange_restrictJet_of_target_mem_nhds
    (extChartAt_target_mem_nhds' ((extChartAt I j).map_source hy))

variable [IsManifold I r M] [ContMDiffVectorBundle r F V I]

variable (I F V r) in
/-- Over a manifold with a boundaryless model, the `r`-jet of a vector bundle at `x ∈ U` is
identified with the `r`-jet of its restriction to `U` by keeping the same derivative tuple. -/
def restrictJetEquiv (U : Opens M) (x : U) :
    JetBundle I F V r (x : M) ≃L[𝕜]
      JetBundle I F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) r x :=
  ContinuousLinearEquiv.refl 𝕜 (SymmetricJet 𝕜 E F r)

-- Use pre-simplification so the rules match before simp rewrites the dependent pullback types.
/-- Restricting a jet preserves its derivative tuple in the inherited chart. -/
@[simp↓]
theorem toJets_restrictJetEquiv (U : Opens M) (x : U) (a : JetBundle I F V r (x : M)) :
    SymmetricJet.toJets 𝕜 E F r (restrictJetEquiv I F V r U x a) =
      SymmetricJet.toJets 𝕜 E F r a :=
  (rfl)

/-- Restriction preserves the fiber coordinate in an inherited preferred jet trivialization
when the base point lies in the inherited extended chart source. -/
theorem trivializationAt_restrictJetEquiv_snd (U : Opens M) {i x : U}
    (hx : x ∈ (extChartAt I i).source) (a : JetBundle I F V r (x : M)) :
    (trivializationAt (SymmetricJet 𝕜 E F r)
      (JetBundle I F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) r)
      i ⟨x, restrictJetEquiv I F V r U x a⟩).2 =
    (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) (i : M) ⟨(x : M), a⟩).2 := by
  rw [trivializationAt_apply_snd, trivializationAt_apply_snd, U.coordChange_restrictJet hx]
  exact congrArg _ (SymmetricJet.toJets_injective (U.toJets_restrictJetEquiv x a))

/-- Restricting the jet of a section gives the jet of its restriction to the open subset. -/
@[simp↓]
theorem restrictJetEquiv_jet (U : Opens M) (x : U) (s : ∀ y, V y) :
    restrictJetEquiv I F V r U x (jet I F r s (x : M)) =
      jet (V := ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V)) I F r
        (fun y : U ↦ s (y : M)) x := by
  let t : ∀ y : U, ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) y :=
    fun y ↦ s (y : M)
  have hrep : FirstJetBundle.localRep (M := U) I F t x =ᶠ[𝓝 (extChartAt I x x)]
      FirstJetBundle.localRep I F s (x : M) := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target (I := I) x)] with z hz
    exact U.localRep_restrict_eq_of_mem_extChartAt_target s x hz
  have hrestricted := jet_eq_symmetrizeJets_of_eventuallyEq (r := r) hrep
  have hambient := jet_eq_symmetrizeJets_of_eventuallyEq (I := I) (F := F) (r := r)
    (s := s) (x := (x : M)) Filter.EventuallyEq.rfl
  rw [U.extChartAt_apply] at hrestricted
  apply SymmetricJet.toJets_injective
  rw [toJets_restrictJetEquiv, hrestricted, hambient]

/-- Restriction of jets commutes with truncation to any lower order. -/
@[simp↓]
theorem truncate_restrictJetEquiv {r' : ℕ}
    (U : Opens M) (hr : r' ≤ r) (x : U) (a : JetBundle I F V r (x : M)) :
    haveI : IsManifold I r' M := .of_le (n := r) (by exact_mod_cast hr)
    haveI : ContMDiffVectorBundle r' F V I := .of_le (n := r) (by exact_mod_cast hr)
    truncate hr x (restrictJetEquiv I F V r U x a) =
      restrictJetEquiv I F V r' U x (truncate hr (x : M) a) := by
  apply SymmetricJet.toJets_injective
  simp only [toJets_truncate, toJets_restrictJetEquiv]

/-- The inverse restriction equivalence preserves the derivative tuple. -/
@[simp↓]
theorem toJets_restrictJetEquiv_symm (U : Opens M) (x : U)
    (a : JetBundle I F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) r x) :
    SymmetricJet.toJets 𝕜 E F r ((restrictJetEquiv I F V r U x).symm a) =
      SymmetricJet.toJets 𝕜 E F r a :=
  (rfl)

/-- Restricting a jet preserves its value in the original bundle fiber. -/
@[simp↓]
theorem value_restrictJetEquiv (U : Opens M) (x : U) (a : JetBundle I F V r (x : M)) :
    @Eq (V (x : M)) (value x (restrictJetEquiv I F V r U x a)) (value (x : M) a) := by
  let f : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hpull : trivializationAt F (f *ᵖ V) x = (trivializationAt F V (x : M)).pullback f :=
    FiberBundle.pullback_trivializationAt' (F := F) (E := V) f x
  rw [value_apply, value_apply, toJets_restrictJetEquiv, hpull]
  -- The pullback fiber at `x` is the ambient fiber at `f x` by definition.
  exact (trivializationAt F V (x : M)).symm_pullback f (mem_baseSet_trivializationAt F V (x : M)) _

end TopologicalSpace.Opens
