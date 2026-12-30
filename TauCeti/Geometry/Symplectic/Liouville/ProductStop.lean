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
nonempty so that its skeleton supplies a point for slicing the product.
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

include h hXY hM hX hN hY hS hT

/-- For nonempty completions the product stop is empty exactly when both stops are empty. -/
theorem productStop_eq_empty_iff [Nonempty M] [Nonempty N] :
    (relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U = ∅ ↔
      S = ∅ ∧ T = ∅ := by
  rw [← h.isCompact_relativeLiouvilleSkeleton_iff hXY inter_subset_right,
    h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    ← hM.isCompact_relativeLiouvilleSkeleton_iff hX hS,
    ← hN.isCompact_relativeLiouvilleSkeleton_iff hY hT]
  refine ⟨fun hc ↦ ?_, fun ⟨hs, ht⟩ ↦ hs.prod ht⟩
  have hx := (hM.liouvilleSkeleton_nonempty hX).mono
    (liouvilleSkeleton_subset_relativeLiouvilleSkeleton (F := S))
  have hy := (hN.liouvilleSkeleton_nonempty hY).mono
    (liouvilleSkeleton_subset_relativeLiouvilleSkeleton (F := T))
  exact ⟨by simpa only [fst_image_prod _ hy] using hc.image continuous_fst,
    by simpa only [snd_image_prod hx] using hc.image continuous_snd⟩

/-- For nonempty completions the product stop is closed exactly when both stops are closed. -/
theorem isClosed_productStop_iff [Nonempty M] [Nonempty N] :
    IsClosed ((relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U) ↔
      IsClosed S ∧ IsClosed T := by
  rw [← h.isClosed_relativeLiouvilleSkeleton_iff hXY inter_subset_right,
    h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    ← hM.isClosed_relativeLiouvilleSkeleton_iff hX hS,
    ← hN.isClosed_relativeLiouvilleSkeleton_iff hY hT]
  refine ⟨fun hc ↦ ?_, fun ⟨hs, ht⟩ ↦ hs.prod ht⟩
  obtain ⟨x, hx⟩ := hM.liouvilleSkeleton_nonempty hX
  obtain ⟨y, hy⟩ := hN.liouvilleSkeleton_nonempty hY
  constructor
  · rw [← mk_preimage_prod_left (s := relativeLiouvilleSkeleton X S)
      (t := relativeLiouvilleSkeleton Y T)
      (liouvilleSkeleton_subset_relativeLiouvilleSkeleton hy)]
    exact hc.preimage (continuous_id.prodMk continuous_const)
  · rw [← mk_preimage_prod_right (s := relativeLiouvilleSkeleton X S)
      (t := relativeLiouvilleSkeleton Y T)
      (liouvilleSkeleton_subset_relativeLiouvilleSkeleton hx)]
    exact hc.preimage (continuous_const.prodMk continuous_id)

end IsLiouvilleCompletion

end TauCeti
