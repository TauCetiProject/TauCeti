/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Controls
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.GlobalSection

/-!
# The actual trivial double cover

The covering space is the product with the discrete two-element group `ℤˣ`, with left
multiplication on the second factor. Its global section is `(x, 1)`. No connectedness of
the covering space is assumed.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.SignLine

/-- The actual product covering space, with the action restricted to its discrete sheet factor. -/
abbrev TrivialDoubleCover (M : Type) := M × ℤˣ

variable (M : Type) [TopologicalSpace M]

instance : TopologicalSpace (TrivialDoubleCover M) := inferInstanceAs (TopologicalSpace (M × ℤˣ))

instance : MulAction ℤˣ (TrivialDoubleCover M) where
  smul g e := (e.1, g * e.2)
  one_smul e := congrArg (fun a : ℤˣ ↦ (e.1, a)) (one_mul e.2)
  mul_smul g h e := congrArg (fun a : ℤˣ ↦ (e.1, a)) (mul_assoc g h e.2)

/-- The projection of the actual trivial two-sheeted cover. -/
@[expose] def trivialDoubleCoverProjection : TrivialDoubleCover M → M := Prod.fst

/-- The projection with its actual sheet action satisfies the quotient-covering conditions. -/
theorem trivialDoubleCoverQuotient :
    IsQuotientCoveringMap (trivialDoubleCoverProjection M) ℤˣ where
  toIsQuotientMap := isOpenMap_fst.isQuotientMap continuous_fst (fun x ↦ ⟨(x, 1), rfl⟩)
  continuous_const_smul g := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  apply_eq_iff_mem_orbit := by
    intro a b
    constructor
    · intro h
      refine ⟨a.2 * b.2⁻¹, ?_⟩
      apply Prod.ext
      · exact h.symm
      · change (a.2 * b.2⁻¹) * b.2 = a.2
        simp only [inv_mul_cancel_right]
    · rintro ⟨g, hg⟩
      exact (congrArg Prod.fst hg).symm
  disjoint e := by
    refine ⟨Set.univ ×ˢ {e.2}, (isOpen_univ.prod (isOpen_discrete _)).mem_nhds
      ⟨Set.mem_univ _, rfl⟩, ?_⟩
    intro g
    rintro ⟨z, ⟨w, hw, rfl⟩, hz⟩
    have hw' : w.2 = e.2 := hw.2
    have hz' : g * w.2 = e.2 := hz.2
    rw [hw'] at hz'
    exact mul_right_cancel (hz'.trans (one_mul _).symm)

/-- The actual trivial cover has the global continuous sheet `1`. -/
def trivialDoubleCoverSection : C(M, TrivialDoubleCover M) :=
  ⟨fun x ↦ (x, 1), continuous_id.prodMk continuous_const⟩

/-- Every actual loop lifts in the constant sheet of the trivial cover,
hence has marked value zero. -/
theorem monodromyBitHom_trivialDoubleCover {x : M} (γ : Path x x) :
    (monodromyBitHom (trivialDoubleCoverQuotient M) ⟨(x, 1), rfl⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd = 0 :=
  monodromyBitHom_eq_zero_of_section (trivialDoubleCoverQuotient M)
    (trivialDoubleCoverSection M) (fun _ ↦ rfl) γ

/-- Over a nonempty base, the actual trivial double-cover total space is not preconnected. -/
theorem not_preconnectedSpace_trivialDoubleCover [Nonempty M] :
    ¬ PreconnectedSpace (TrivialDoubleCover M) := by
  intro h
  let := h
  let f : LocallyConstant (TrivialDoubleCover M) ℤˣ :=
    ⟨Prod.snd, (IsLocallyConstant.iff_continuous _).mpr continuous_snd⟩
  let x : M := Classical.arbitrary M
  have he : (1 : ℤˣ) = -1 := f.apply_eq_of_preconnectedSpace (x, 1) (x, -1)
  exact (by decide : (1 : ℤˣ) ≠ -1) he

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M]
  (C : SmoothGoodCover IM (M := M)) (e : C.Index → TrivialDoubleCover M)
  (he : ∀ i, (C.openSet i : Set M) ⊆
    ((trivialDoubleCoverQuotient M).isLocalHomeomorph.localInverseAt (e i)).source)

/-- The same marked singular class is zero for the actual trivial double cover. -/
theorem goodCoverDeckClass_trivialDoubleCover :
    goodCoverDeckClass IM (trivialDoubleCoverQuotient M) C e he = 0 :=
  goodCoverDeckClass_eq_zero_of_section (trivialDoubleCoverQuotient M) IM C e he
    (trivialDoubleCoverSection M) (fun _ ↦ rfl)

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [CompactSpace M]

/-- The native integral first Chern class of the sign line of the actual trivial cover is zero. -/
theorem lineFirstChernClass_trivialDoubleCover
    (C : SmoothGoodCover IM (M := M)) (e : C.Index → TrivialDoubleCover M)
    (he : ∀ i, (C.openSet i : Set M) ⊆
      ((trivialDoubleCoverQuotient M).isLocalHomeomorph.localInverseAt (e i)).source) :
    lineFirstChernClass ℂ ((trivialDoubleCoverQuotient M).characterCore signCharacter).Fiber
        (Module.finrank_self ℂ) = 0 :=
  lineFirstChernClass_signCharacter_eq_zero_of_section (trivialDoubleCoverQuotient M) IM C e he
    (trivialDoubleCoverSection M) (fun _ ↦ rfl)

end TauCeti.SignLine
