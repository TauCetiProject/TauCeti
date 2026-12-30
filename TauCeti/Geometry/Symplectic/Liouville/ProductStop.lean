/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Prod

/-!
# Product stops of Liouville completions

On the frontier of a rounded product domain the product stop detects closedness and
emptiness of the two factor stops. For the converse implications each factor must be
nonempty so that its skeleton makes both factors recoverable from the product.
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
  (hM : IsLiouvilleCompletion ω α W) (hX : RoughForm.interior X ω.val = α.val)
  (hN : IsLiouvilleCompletion τ β V) (hY : RoughForm.interior Y τ.val = β.val)
  (hS : S ⊆ frontier W) (hT : T ⊆ frontier V)

include hM hX in
/-- The relative skeleton contains the nonempty skeleton of the completion. -/
theorem relativeLiouvilleSkeleton_nonempty [Nonempty M] (S : Set M) :
    (relativeLiouvilleSkeleton X S).Nonempty :=
  (hM.liouvilleSkeleton_nonempty hX).mono liouvilleSkeleton_subset_relativeLiouvilleSkeleton

include h hXY hM hX hN hY

/-- Two empty stops give an empty product stop, even if a completion is empty. -/
theorem productStop_empty :
    (relativeLiouvilleSkeleton X ∅ ×ˢ relativeLiouvilleSkeleton Y ∅) ∩ frontier U = ∅ := by
  rw [← h.isCompact_relativeLiouvilleSkeleton_iff hXY inter_subset_right,
    h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    relativeLiouvilleSkeleton_empty, relativeLiouvilleSkeleton_empty]
  exact (hM.isCompact_liouvilleSkeleton hX).prod (hN.isCompact_liouvilleSkeleton hY)

include hS hT

/-- For nonempty completions the product stop is empty exactly when both stops are empty. -/
theorem productStop_eq_empty_iff [Nonempty M] [Nonempty N] :
    (relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U = ∅ ↔
      S = ∅ ∧ T = ∅ := by
  have h₀ := h.productStop_empty hXY hM hX hN hY
  refine ⟨fun he ↦ ?_, fun ⟨hs, ht⟩ ↦ by rwa [hs, ht]⟩
  have hp :=
    congrArg (relativeLiouvilleSkeleton (Manifold.prodVectorField X Y)) (he.trans h₀.symm)
  rw [h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    prod_eq_prod_iff_of_nonempty ((hM.relativeLiouvilleSkeleton_nonempty hX S).prod
      (hN.relativeLiouvilleSkeleton_nonempty hY T))] at hp
  rw [← hM.relativeLiouvilleSkeleton_inter_frontier hX hS,
    ← hN.relativeLiouvilleSkeleton_inter_frontier hY hT, hp.1, hp.2,
    hM.relativeLiouvilleSkeleton_inter_frontier hX (empty_subset _),
    hN.relativeLiouvilleSkeleton_inter_frontier hY (empty_subset _)]
  exact ⟨rfl, rfl⟩

/-- For nonempty completions the product stop is closed exactly when both stops are closed. -/
theorem isClosed_productStop_iff [Nonempty M] [Nonempty N] :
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
