/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Prod

/-!
# Product stops of Liouville completions

Let `M` and `N` be completions of Liouville domains `W` and `V` with Liouville fields `X` and `Y`,
and let `M × N` be the completion of a Liouville domain `U` with Liouville field `(X, Y)`. For
factor stops `S ⊆ ∂W` and `T ⊆ ∂V`, here not assumed closed, the *product stop* is
`(relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U`, which represents
the ideal boundary of the product of the two relative skeleta. It is empty when both stops are
empty. If `M` and `N` are nonempty, the converse holds, and the product stop is closed exactly when
both stops are closed. Nonemptiness is needed since an empty factor makes every product stop empty.

The domain `U` is arbitrary. For the product form and primitive one exists by
`TauCeti.IsLiouvilleCompletion.exists_prod`. The unit-sphere model of the product stop for
dilations of normed spaces is `TauCeti.Radial.productStop`.

## Main results

* `TauCeti.IsLiouvilleCompletion.relativeLiouvilleSkeleton_empty_prod_inter_frontier_eq_empty`:
  two empty stops give an empty product stop.
* `TauCeti.IsLiouvilleCompletion.relativeLiouvilleSkeleton_prod_inter_frontier_eq_iff`:
  the product stop determines both factor stops.
* `TauCeti.IsLiouvilleCompletion.relativeLiouvilleSkeleton_prod_inter_frontier_eq_empty_iff`:
  the product stop is empty exactly when both stops are.
* `TauCeti.IsLiouvilleCompletion.isClosed_relativeLiouvilleSkeleton_prod_inter_frontier_iff`:
  the product stop is closed exactly when both stops are.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), 499–635, §1.2, (1.5) (product stops).
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {X : (x : M) → TangentSpace I x} {Y : (y : N) → TangentSpace J y}

variable [IsManifold I (⊤ : ℕ∞) M] [IsManifold J (⊤ : ℕ∞) N]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {τ : SmoothTwoForm J N}
  {β : SmoothForm J N ℝ 1}

namespace IsLiouvilleCompletion

variable [T2Space M] [I.Boundaryless] [T2Space N] [J.Boundaryless] {W : Set M} {V : Set N}

variable {Ω : SmoothTwoForm (I.prod J) (M × N)} {Λ : SmoothForm (I.prod J) (M × N) ℝ 1}
  {U : Set (M × N)} {S : Set M} {T : Set N}
  (h : IsLiouvilleCompletion Ω Λ U)
  (hXY : RoughForm.interior (Manifold.prodVectorField X Y) Ω.val = Λ.val)

include h hXY

/-- Two empty stops give an empty product stop. Only the product `M × N` has to be a
Liouville completion, not its factors. -/
theorem relativeLiouvilleSkeleton_empty_prod_inter_frontier_eq_empty :
    (relativeLiouvilleSkeleton X ∅ ×ˢ relativeLiouvilleSkeleton Y ∅) ∩ frontier U = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, hU⟩ ↦
    h.notMem_liouvilleSkeleton_of_mem_frontier hXY hU ?_
  have : Nonempty M := ⟨p.1⟩
  have : Nonempty N := ⟨p.2⟩
  have : FiniteDimensional ℝ (E × F) := h.finiteDimensional p
  have : CompleteSpace (E × F) := FiniteDimensional.completeSpace ℝ _
  have : CompleteSpace E := .fst_of_prod (X := F)
  have : CompleteSpace F := .snd_of_prod (α := E)
  obtain ⟨hX, hY⟩ :=
    Manifold.contMDiff_prodVectorField_iff.1 (h.contMDiff_of_interior_eq hXY)
  rwa [liouvilleSkeleton_prodVectorField (hX.of_le (by simp)) (hY.of_le (by simp)),
    ← relativeLiouvilleSkeleton_empty (Z := X), ← relativeLiouvilleSkeleton_empty (Z := Y)]

variable (hM : IsLiouvilleCompletion ω α W) (hX : RoughForm.interior X ω.val = α.val)
  (hN : IsLiouvilleCompletion τ β V) (hY : RoughForm.interior Y τ.val = β.val)
  (hS : S ⊆ frontier W) (hT : T ⊆ frontier V)

include hM hX hN hY hS hT

/-- For nonempty completions the product stop determines both factor stops. -/
theorem relativeLiouvilleSkeleton_prod_inter_frontier_eq_iff [Nonempty M] [Nonempty N]
    {S' : Set M} {T' : Set N} (hS' : S' ⊆ frontier W) (hT' : T' ⊆ frontier V) :
    (relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U =
      (relativeLiouvilleSkeleton X S' ×ˢ relativeLiouvilleSkeleton Y T') ∩ frontier U ↔
      S = S' ∧ T = T' := by
  refine ⟨fun he ↦ ?_, fun ⟨hs, ht⟩ ↦ by rw [hs, ht]⟩
  have hp := congrArg (relativeLiouvilleSkeleton (Manifold.prodVectorField X Y)) he
  rw [h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    prod_eq_prod_iff_of_nonempty ((hM.relativeLiouvilleSkeleton_nonempty hX S).prod
      (hN.relativeLiouvilleSkeleton_nonempty hY T))] at hp
  rw [← hM.relativeLiouvilleSkeleton_inter_frontier hX hS,
    ← hN.relativeLiouvilleSkeleton_inter_frontier hY hT, hp.1, hp.2,
    hM.relativeLiouvilleSkeleton_inter_frontier hX hS',
    hN.relativeLiouvilleSkeleton_inter_frontier hY hT']
  exact ⟨rfl, rfl⟩

/-- For nonempty completions the product stop is empty exactly when both stops are empty. -/
theorem relativeLiouvilleSkeleton_prod_inter_frontier_eq_empty_iff [Nonempty M] [Nonempty N] :
    (relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U = ∅ ↔
      S = ∅ ∧ T = ∅ := by
  rw [← h.relativeLiouvilleSkeleton_empty_prod_inter_frontier_eq_empty hXY]
  exact h.relativeLiouvilleSkeleton_prod_inter_frontier_eq_iff hXY hM hX hN hY hS hT
    (empty_subset _) (empty_subset _)

/-- For nonempty completions the product stop is closed exactly when both stops are closed. -/
theorem isClosed_relativeLiouvilleSkeleton_prod_inter_frontier_iff [Nonempty M] [Nonempty N] :
    IsClosed ((relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U) ↔
      IsClosed S ∧ IsClosed T := by
  rw [← h.isClosed_relativeLiouvilleSkeleton_iff hXY inter_subset_right,
    h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    ← hM.isClosed_relativeLiouvilleSkeleton_iff hX hS,
    ← hN.isClosed_relativeLiouvilleSkeleton_iff hY hT]
  rw [← closure_eq_iff_isClosed, closure_prod_eq,
    prod_eq_prod_iff_of_nonempty (((hM.relativeLiouvilleSkeleton_nonempty hX S).mono
      subset_closure).prod ((hN.relativeLiouvilleSkeleton_nonempty hY T).mono subset_closure)),
    closure_eq_iff_isClosed, closure_eq_iff_isClosed]

end IsLiouvilleCompletion

end TauCeti
