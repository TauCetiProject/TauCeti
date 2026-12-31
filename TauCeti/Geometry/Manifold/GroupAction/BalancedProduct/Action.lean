/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.SMul

/-!
# Actions on the second factor of a balanced product

Let a group `G` act on `N` and on `M`, and let `π : N × M → Y` be a surjective submersion whose
fibres are the orbits of the diagonal action, such as the projection onto the balanced product
`N ×_G M`. An action of a monoid `L` on `M` commuting with that of `G` descends to an action on `Y`
through the second factor, `l • π (n, x) = π (n, l • x)`, and it is smooth when the action on `M`
is (`Manifold.IsSubmersion.exists_mulAction_snd`). For a commutative group `G` this applies to `G`
itself, so `G` acts on `N ×_G M` through `M`.
-/

public section

open Function
open scoped ContDiff Manifold

namespace Manifold.IsSubmersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {G : Type*} [Group G] {L : Type*} [Monoid L]
  {EL HL : Type*} [NormedAddCommGroup EL] [NormedSpace 𝕜 EL] [TopologicalSpace HL]
  {IL : ModelWithCorners 𝕜 EL HL} [TopologicalSpace L] [ChartedSpace HL L]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {IN : ModelWithCorners 𝕜 EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [MulAction L M]
  [SMulCommClass L G M]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace 𝕜 EY] [TopologicalSpace HY]
  {K : ModelWithCorners 𝕜 EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {π : N × M → Y} {n m : ℕ∞ω}

/-- **Actions on the second factor of a balanced product.** Let `π : N × M → Y` be a surjective
`C^n` submersion whose fibres are the orbits of the diagonal action of `G`, and let `L` act on `M`
by a `C^m` action commuting with that of `G`, `m ≤ n`. Then `L` acts on `Y` by the `C^m` action
`l • π (n, x) = π (n, l • x)`. -/
theorem exists_mulAction_snd [ContMDiffSMul IL IM m L M] (hπ : IsSubmersion (IN.prod IM) K n π)
    (hπs : Surjective π) (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q) (hm : m ≤ n) :
    ∃ _ : MulAction L Y,
      (∀ (l : L) a x, l • π (a, x) = π (a, l • x)) ∧ ContMDiffSMul IL K m L Y := by
  let s : SMul L Y := ⟨fun l y ↦ π ((surjInv hπs y).1, l • (surjInv hπs y).2)⟩
  have hs (l : L) (a : N) (x : M) : l • π (a, x) = π (a, l • x) := by
    obtain ⟨k, hk⟩ := (hπfib _ _).1 (surjInv_eq hπs (π (a, x)))
    have h₁ : k • (surjInv hπs (π (a, x))).1 = a := congrArg Prod.fst hk
    have h₂ : k • (surjInv hπs (π (a, x))).2 = x := congrArg Prod.snd hk
    refine (hπfib _ _).2 ⟨k, Prod.ext h₁ ?_⟩
    exact (smul_comm l k _).symm.trans (congrArg (l • ·) h₂)
  let act : MulAction L Y :=
    { s with
      one_smul := hπs.forall.2 fun ⟨a, x⟩ ↦ (hs 1 a x).trans (by rw [one_smul])
      mul_smul := fun l l' ↦ hπs.forall.2 fun ⟨a, x⟩ ↦ by
        rw [hs, hs, hs, mul_smul] }
  refine ⟨act, hs, hπ.contMDiffSMul hπs hm (a := fun q : L × (N × M) ↦ (q.2.1, q.1 • q.2.2))
    ((contMDiff_fst.comp contMDiff_snd).prodMk (ContMDiffSMul.contMDiff_smul.comp
      (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))) fun l p ↦ hs l p.1 p.2⟩

end Manifold.IsSubmersion
