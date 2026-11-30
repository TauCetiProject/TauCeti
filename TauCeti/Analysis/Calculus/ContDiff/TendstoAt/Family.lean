/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt

/-!
# Operations on jointly converging families

`TendstoContDiffAt.fderiv` passes from joint convergence through order `k+1` to
joint convergence through order `k` of the first derivatives. The open-window
rules `TendstoContDiffAt.comp_of_contDiffOn` and
`TendstoContDiffAt.prodMk_of_contDiffOn` give composition and product convergence
from regularity on fixed open sets.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

namespace TauCeti

/-- For finite `k`, joint `C^(k+1)` convergence controls the derivatives through order `k`
of the family of first derivatives. -/
theorem TendstoContDiffAt.fderiv
    {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι}
    {f : ι → E → F} {f₀ : E → F} {x : E} {k : ℕ}
    (h : TendstoContDiffAt 𝕜 ((k + 1 : ℕ) : ℕ∞) f f₀ l x) :
    TendstoContDiffAt 𝕜 k (fun i ↦ _root_.fderiv 𝕜 (f i)) (_root_.fderiv 𝕜 f₀) l x := by
  rw [tendstoContDiffAt_iff]
  intro j hj
  let L := continuousMultilinearCurryRightEquiv' 𝕜 j E F
  have hL (g : E → F) (y : E) :
      L (iteratedFDeriv 𝕜 (j + 1) g y) = iteratedFDeriv 𝕜 j (_root_.fderiv 𝕜 g) y := by
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, L,
      LinearIsometryEquiv.apply_symm_apply]
  have hle : ((j + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ (by exact_mod_cast hj)
  simpa only [Function.comp_def, hL] using
    (L.continuous.tendsto _).comp (h.tendsto_iteratedFDeriv hle)

/-- Joint derivative convergence is preserved by composition on open source and target
windows. The eventual members and the limit must carry the source window into the
target window. -/
theorem TendstoContDiffAt.comp_of_contDiffOn
    {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {l : Filter ι} {k : ℕ} {S : Set E} {T : Set F} (hS : IsOpen S) (hT : IsOpen T)
    {f : ι → E → F} {g : ι → F → G} {f₀ : E → F} {g₀ : F → G} {x : E} (hx : x ∈ S)
    (hf₀ : ContDiffOn 𝕜 k f₀ S) (hg₀ : ContDiffOn 𝕜 k g₀ T) (hM : MapsTo f₀ S T)
    (hfg : ∀ᶠ i in l, ContDiffOn 𝕜 k (f i) S ∧ ContDiffOn 𝕜 k (g i) T ∧ MapsTo (f i) S T)
    (hf : TendstoContDiffAt 𝕜 k f f₀ l x) (hg : TendstoContDiffAt 𝕜 k g g₀ l (f₀ x)) :
    TendstoContDiffAt 𝕜 k (fun i ↦ g i ∘ f i) (g₀ ∘ f₀) l x := by
  have hE : ∀ᶠ p : ι × E in l ×ˢ 𝓝 x,
      ContDiffAt 𝕜 k (g p.1) (f p.1 p.2) ∧ ContDiffAt 𝕜 k (f p.1) p.2 := by
    filter_upwards [tendsto_fst.eventually hfg, tendsto_snd.eventually (hS.mem_nhds hx)]
      with p hp hy
    exact ⟨(hp.2.1 _ (hp.2.2 hy)).contDiffAt (hT.mem_nhds (hp.2.2 hy)),
      (hp.1 _ hy).contDiffAt (hS.mem_nhds hy)⟩
  exact hg.comp hf (hE.mono fun _ h ↦ h.1) (hE.mono fun _ h ↦ h.2)
    ((hg₀ _ (hM hx)).contDiffAt (hT.mem_nhds (hM hx)))
    ((hf₀ _ hx).contDiffAt (hS.mem_nhds hx))

/-- Joint derivative convergence of two families on one open regularity window gives
joint derivative convergence of their pointwise product map into the product space. -/
theorem TendstoContDiffAt.prodMk_of_contDiffOn
    {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {l : Filter ι} {k : ℕ} {S : Set E} (hS : IsOpen S)
    {f : ι → E → F} {g : ι → E → G} {f₀ : E → F} {g₀ : E → G} {x : E} (hx : x ∈ S)
    (hf₀ : ContDiffOn 𝕜 k f₀ S) (hg₀ : ContDiffOn 𝕜 k g₀ S)
    (hf : ∀ᶠ i in l, ContDiffOn 𝕜 k (f i) S) (hg : ∀ᶠ i in l, ContDiffOn 𝕜 k (g i) S)
    (hfJ : TendstoContDiffAt 𝕜 k f f₀ l x) (hgJ : TendstoContDiffAt 𝕜 k g g₀ l x) :
    TendstoContDiffAt 𝕜 k (fun i y ↦ (f i y, g i y)) (fun y ↦ (f₀ y, g₀ y)) l x := by
  have hSx : ∀ᶠ q : ι × E in l ×ˢ 𝓝 x, q.2 ∈ S := tendsto_snd.eventually (hS.mem_nhds hx)
  exact hfJ.prodMk hgJ
    ((hSx.and (tendsto_fst.eventually hf)).mono fun q h ↦ (h.2 _ h.1).contDiffAt (hS.mem_nhds h.1))
    ((hSx.and (tendsto_fst.eventually hg)).mono fun q h ↦ (h.2 _ h.1).contDiffAt (hS.mem_nhds h.1))
    ((hf₀ _ hx).contDiffAt (hS.mem_nhds hx)) ((hg₀ _ hx).contDiffAt (hS.mem_nhds hx))

end TauCeti
