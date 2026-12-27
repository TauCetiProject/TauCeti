/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Monodromy

/-!
# The same marked class on the actual antipodal projective-plane cover

The original quotient `S² → RP²` and an actual antipodal path in its sphere produce a
sheet-switching loop. The class constructed from any supplied smooth good cover and its
actual marked sections evaluates to one on that original loop.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Metric

namespace TauCeti.SignLine

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  [ChartedSpace HM (RealProjectiveSpace 2)]
  (C : SmoothGoodCover IM (M := RealProjectiveSpace 2))
  (f : C.Index → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  (hf : ∀ i, (C.openSet i : Set (RealProjectiveSpace 2)) ⊆
    ((RealProjectiveSpace.isQuotientCoveringMap_mk 2).isLocalHomeomorph.localInverseAt
      (f i)).source)

/-- The original marked singular class of the actual antipodal `S² → RP²` cover
has value one on the original sheet-switching antipodal loop. -/
theorem goodCoverDeckClass_antipodalLoop_eval
    {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (γ : Path v (-v)) :
    (_root_.TopCat.of (RealProjectiveSpace 2)).singularKronecker ℤ 1
      (goodCoverDeckClass IM (RealProjectiveSpace.isQuotientCoveringMap_mk 2) C f hf)
      (((TauCeti.singularChains ℤ).obj (_root_.TopCat.of (RealProjectiveSpace 2))).homologyπ 1
        (TopCat.OpenCoverLoopSubdivision.loopCycle
          (RealProjectiveSpace.antipodalLoop 2 γ))) = 1 := by
  rw [goodCoverDeckClass_kronecker_loop
    (hq := RealProjectiveSpace.isQuotientCoveringMap_mk 2) (IM := IM) (C := C)
    (f := f) (hf := hf) (γ := RealProjectiveSpace.antipodalLoop 2 γ) (a := ⟨v, rfl⟩),
    monodromyBitHom_antipodalLoop]
  rfl

/-- For every point of the actual covering sphere, an original loop witnesses value one
of that same marked singular class. -/
theorem exists_antipodalLoop_goodCoverDeckClass_eval_one
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ γ : Path v (-v),
      (_root_.TopCat.of (RealProjectiveSpace 2)).singularKronecker ℤ 1
        (goodCoverDeckClass IM (RealProjectiveSpace.isQuotientCoveringMap_mk 2) C f hf)
        (((TauCeti.singularChains ℤ).obj (_root_.TopCat.of (RealProjectiveSpace 2))).homologyπ 1
          (TopCat.OpenCoverLoopSubdivision.loopCycle
          (RealProjectiveSpace.antipodalLoop 2 γ))) = 1 :=
  ⟨PathConnectedSpace.somePath v (-v), goodCoverDeckClass_antipodalLoop_eval IM C f hf _⟩

end TauCeti.SignLine
