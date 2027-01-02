/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.SignChern
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic

/-!
# Actual path-lift controls for the marked sign class

Use the original antipodal quotient and actual lifted antipodal paths, and compare with
covers admitting a global continuous section. These are controls on the marked monodromy;
they do not presume a nonzero Chern class or replace the Čech–singular pairing calculation.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Metric
open scoped ContDiff Manifold

namespace TauCeti.SignLine

/-- An actual antipodal path in `S²` lifts its projected loop from `v` to `-v`; its marked
mod-two monodromy is one for the original quotient covering map `S² → RP²`. -/
theorem monodromyBitHom_antipodalLoop
    {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (γ : Path v (-v)) :
    (monodromyBitHom (RealProjectiveSpace.isQuotientCoveringMap_mk 2) ⟨v, rfl⟩
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (RealProjectiveSpace.antipodalLoop 2 γ)))).toAdd = 1 := by
  apply monodromyBitHom_sheetSwitch
  have h := (RealProjectiveSpace.isCoveringMap_mk 2).monodromy_eq_apply_one
    (γ := RealProjectiveSpace.antipodalLoop 2 γ) (e := ⟨v, rfl⟩)
    (Γ := γ.toContinuousMap)
    (funext fun t ↦ (RealProjectiveSpace.antipodalLoop_apply 2 γ t).symm) γ.source
  simpa only [Sphere.neg_one_smul] using h.trans γ.target

/-- A genuine sheet-switching loop exists for every chosen point of the antipodal `S²` cover. -/
theorem exists_antipodalLoop_monodromyBitHom_one
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ γ : Path v (-v),
      (monodromyBitHom (RealProjectiveSpace.isQuotientCoveringMap_mk 2) ⟨v, rfl⟩
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (RealProjectiveSpace.antipodalLoop 2 γ)))).toAdd = 1 := by
  let γ := PathConnectedSpace.somePath v (-v)
  exact ⟨γ, monodromyBitHom_antipodalLoop γ⟩

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)

/-- A global continuous section supplies the actual lift of every loop, which returns to
its initial sheet. Hence the marked monodromy of such a loop is zero. -/
theorem monodromyBitHom_eq_zero_of_section (s : C(M, E)) (hs : ∀ x, q (s x) = x)
    {x : M} (γ : Path x x) :
    (monodromyBitHom hq ⟨s x, hs x⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd = 0 := by
  have h := hq.isCoveringMap.monodromy_eq_apply_one (γ := γ) (e := ⟨s x, hs x⟩)
    (Γ := s.comp γ.toContinuousMap) (funext fun t ↦ hs (γ t))
    (congrArg s γ.source)
  have hm : hq.fundamentalGroupToMulOpposite ⟨s x, hs x⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = MulOpposite.op (1 : ℤˣ) :=
    hq.fundamentalGroupToMulOpposite_apply_eq_iff.mpr
      (by
        change (1 : ℤˣ) • s x = _
        rw [one_smul]
        exact (congrArg s γ.target).symm.trans h.symm)
  change additiveIntUnitsAddEquiv
    (Additive.ofMul (hq.fundamentalGroupToMulOpposite ⟨s x, hs x⟩ _).unop) = 0
  rw [hm]
  simp

end TauCeti.SignLine
