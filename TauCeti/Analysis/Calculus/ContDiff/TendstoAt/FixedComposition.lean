/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt

/-!
# Composing joint derivative convergence with fixed smooth maps

A converging family can be evaluated at a fixed reparametrization, while keeping the
original point as an additional variable of a fixed smooth output map. This gives joint
derivative convergence for charts rebuilt from a converging family through fixed smooth
coordinate changes, such as the complex graph charts of real-parametric charts.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

namespace TauCeti

/-- Precompose a converging family by a fixed map, then apply a fixed smooth map to
the original point and the family value. The fixed precomposition only needs to be
smooth on its open domain, whose image is in the original family's regularity domain. -/
theorem TendstoContDiffAt.comp_prodMk_of_contDiffOn
    {𝕜 A X Y Z W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {l : Filter A} {n : ℕ∞}
    {f : A → Y → Z} {f₀ : Y → Z} {S : Set X} {T : Set Y} {x : X}
    {r : X → Y} {g : X × Z → W} (h : TendstoContDiffAt 𝕜 n f f₀ l (r x))
    (hS : IsOpen S) (hT : IsOpen T) (hx : x ∈ S)
    (hr : ContDiffOn 𝕜 n r S) (hg : ContDiff 𝕜 n g) (hrT : MapsTo r S T)
    (h₀ : ContDiffOn 𝕜 n f₀ T) (hf : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) T) :
    TendstoContDiffAt 𝕜 n (fun i y ↦ g (y, f i (r y))) (fun y ↦ g (y, f₀ (r y))) l x := by
  have hSx : ∀ᶠ q : A × X in l ×ˢ 𝓝 x, q.2 ∈ S := tendsto_snd.eventually (hS.mem_nhds hx)
  have hfd : ∀ᶠ q : A × X in l ×ˢ 𝓝 x, ContDiffAt 𝕜 n (f q.1) (r q.2) := by
    filter_upwards [tendsto_fst.eventually hf, hSx] with q hq hy
    exact hq.contDiffAt (hT.mem_nhds (hrT hy))
  have hrq := hSx.mono fun _ hq ↦ hr.contDiffAt (hS.mem_nhds hq)
  have hrx := hr.contDiffAt (hS.mem_nhds hx)
  have h₀x := h₀.contDiffAt (hT.mem_nhds (hrT hx))
  have hfx : TendstoContDiffAt 𝕜 n (fun i ↦ f i ∘ r) (f₀ ∘ r) l x :=
    h.comp hrx.tendstoContDiffAt_const hfd hrq h₀x hrx
  have hcomp : ∀ᶠ q : A × X in l ×ˢ 𝓝 x, ContDiffAt 𝕜 n (f q.1 ∘ r) q.2 := by
    filter_upwards [hfd, hrq] with q hqF hqR using hqF.comp q.2 hqR
  have hPair := (contDiffAt_id (𝕜 := 𝕜) (n := n) (x := x)).tendstoContDiffAt_const.prodMk
    hfx (Eventually.of_forall fun _ ↦ contDiffAt_id) hcomp contDiffAt_id (h₀x.comp x hrx)
  exact hg.contDiffAt.tendstoContDiffAt_const.comp hPair
    (Eventually.of_forall fun _ ↦ hg.contDiffAt)
    (hcomp.mono fun _ hq ↦ contDiffAt_id.prodMk hq) hg.contDiffAt
    (contDiffAt_id.prodMk (h₀x.comp x hrx))

end TauCeti
