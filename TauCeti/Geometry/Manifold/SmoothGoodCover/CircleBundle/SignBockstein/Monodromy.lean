/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Loop.Lift

/-!
# The original marked singular class is the actual monodromy class

For every original loop, use an actual finite subdivision in the given good cover and an
actual covering-path lift. The original marked Čech class, transported through the native
total-complex comparisons, evaluates to that lift's ordered deck product and monodromy bit.
-/

public noncomputable section

open CategoryTheory TopologicalSpace

namespace TauCeti.SignLine

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M]
  (C : SmoothGoodCover IM (M := M)) (f : C.Index → E)
  (hf : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (f i)).source)

/-- On every original loop, the original marked singular class has its actual monodromy bit. -/
theorem goodCoverDeckClass_kronecker_loop {x : M} (γ : Path x x) (a : q ⁻¹' {x}) :
    (_root_.TopCat.of M).singularKronecker ℤ 1 (goodCoverDeckClass IM hq C f hf)
      (((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1
        (TopCat.OpenCoverLoopSubdivision.loopCycle γ)) =
      ULift.up ((monodromyBitHom hq a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) := by
  obtain ⟨s⟩ := TopCat.nonempty_openCoverLoopSubdivision C.openSet C.iUnion_openSet γ
  rw [goodCoverDeckClass_kronecker_loop_bits (hq := hq) (IM := IM) (C := C)
    (f := f) (hf := hf) (γ := γ) (s := s)]
  calc
    _ = ULift.up (∑ i : Fin s.n,
        deckBit hq (f (s.index i.castSucc)) (f (s.index i.succ)) (γ (s.t i.succ))) :=
      (map_sum (ULift.ringEquiv.symm : ZMod 2 ≃+* ULift.{0} (ZMod 2)) _ _).symm
    _ = _ := congrArg ULift.up
      (sum_deckBit_actualCyclicLoop hq f hf s a)

/-- The same original marked class reads the actual finite ordered deck-change product
of an actual lifted subdivision, with the native opposite action retained. -/
theorem goodCoverDeckClass_kronecker_deckProduct {x : M} (γ : Path x x)
    (s : TopCat.OpenCoverLoopSubdivision C.openSet γ) :
    (_root_.TopCat.of M).singularKronecker ℤ 1 (goodCoverDeckClass IM hq C f hf)
      (((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1
        (TopCat.OpenCoverLoopSubdivision.loopCycle γ)) =
      ULift.up (additiveIntUnitsAddEquiv (Additive.ofMul
        (∏ i : Fin s.n, hq.deckChange (f (s.index i.castSucc)) (f (s.index i.succ))
          (γ (s.t i.succ))))) := by
  obtain ⟨y, hy⟩ := hq.surjective x
  let a : q ⁻¹' {x} := ⟨y, hy⟩
  rw [goodCoverDeckClass_kronecker_loop (hq := hq) (IM := IM) (C := C)
    (f := f) (hf := hf) (γ := γ) (a := a),
    prod_deckChange_actualCyclicLoop hq f hf s a]
  rfl

end TauCeti.SignLine
