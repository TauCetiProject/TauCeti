/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Pi
import TauCeti.Analysis.Calculus.IteratedDeriv.Comm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Partial derivatives of maps with a manifold parameter

Let `Φ : E × G → F` be a `C^n` map on an open set, where `E` and `F` are normed spaces and `G` is
a manifold without boundary. For a fixed parameter `g`, the map `x ↦ Φ (x, g)` is a `C^n` map
between normed spaces, with ordinary iterated derivatives. This file proves that these partial
derivatives of every order `k ≤ n` are jointly continuous in `(x, g)`
(`ContMDiffOn.continuousOn_iteratedFDeriv_partial`). The proof reads the parameter in a chart of
`G`, where it becomes `ContDiffOn.continuousOn_iteratedFDeriv_partial` for a parameter in a normed
space.

Joint continuity of the partial derivatives is the hypothesis under which derivatives pass under
an integral over a compact parameter space
(`TauCeti.contDiffOn_integral_smul_of_continuousOn_iteratedFDeriv`), for instance an average over
a compact Lie group acting smoothly.

On a compact set of points at which the family is `C^m`, all its partial derivatives of order at
most `m` are bounded (`IsCompact.exists_forall_norm_iteratedFDeriv_right_le`, with the vector
variable last and no assumption on the boundary of the parameter manifold).

When `E = 𝕜` and `Φ` is `C^(n + k)`, its iterated partial derivatives of order `k` are `C^n`
functions of both variables (`ContMDiff.contMDiff_iteratedDeriv_prodMk`, stated with the scalar
variable last).

On `(ι → 𝕜) × M`, for a finite type `ι`, the derivatives in the coordinates of `ι → 𝕜` are
expressed through `Function.update`: moving a coordinate is smooth
(`TauCeti.contMDiff_update_prodMk`), the derivatives in one coordinate of a `C^(n + m)` function are
`C^n` (`TauCeti.contMDiff_iteratedDeriv_update`), and derivatives in two different coordinates
commute when `𝕜` is `ℝ` or `ℂ` (`TauCeti.iteratedDeriv_update_comm`).
-/

public section

open Set Function
open scoped Topology Manifold ContDiff

section PartialDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F EG HG G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup EG]
  [NormedSpace 𝕜 EG] [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G]
  {n : WithTop ℕ∞} [IsManifold IG n G]

/-- **Continuity of partial derivatives with a manifold parameter.** If `Φ : E × G → F` is `C^n`
on an open set `W`, where `G` is a manifold without boundary, then for every `k ≤ n` the `k`-th
derivative of `x ↦ Φ (x, p.2)` at `p.1` is continuous in `p` on `W`. -/
theorem ContMDiffOn.continuousOn_iteratedFDeriv_partial {Φ : E × G → F} {W : Set (E × G)}
    (hΦ : ContMDiffOn (𝓘(𝕜, E).prod IG) 𝓘(𝕜, F) n Φ W) (hW : IsOpen W) {k : ℕ}
    (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousOn (fun p : E × G ↦ iteratedFDeriv 𝕜 k (fun x ↦ Φ (x, p.2)) p.1) W := by
  intro p hp
  set ψ := extChartAt IG p.2
  -- Read the parameter in the chart `ψ` of `G` at `p.2`, where `Φ` becomes a `C^n` map on an
  -- open subset of the normed space `E × EG`.
  let j : E × EG → E × G := fun q ↦ (q.1, ψ.symm q.2)
  let O : Set (E × EG) := (univ ×ˢ ψ.target) ∩ j ⁻¹' W
  have hj : ContMDiffOn (𝓘(𝕜, E).prod 𝓘(𝕜, EG)) (𝓘(𝕜, E).prod IG) n j (univ ×ˢ ψ.target) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm p.2).comp contMDiffOn_snd
      fun q hq ↦ hq.2)
  have hO : IsOpen O :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target p.2)) hW
  have hΦj : ContDiffOn 𝕜 n (Φ ∘ j) O := by
    rw [← contMDiffOn_iff_contDiffOn, ← contMDiffOn_prod_modelWithCornersSelf_iff]
    exact hΦ.comp (hj.mono inter_subset_left) fun q hq ↦ hq.2
  have hmem : (p.1, ψ p.2) ∈ O :=
    ⟨⟨mem_univ _, mem_extChartAt_target p.2⟩, by simpa [j, ψ, extChartAt_to_inv] using hp⟩
  have hc : ContinuousAt (fun q : E × G ↦ (q.1, ψ q.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt p.2).comp continuousAt_snd)
  have h := ((hΦj.continuousOn_iteratedFDeriv_partial hO hk).continuousAt
    (hO.mem_nhds hmem)).comp (x := p) hc
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IG) p.2)]
    with q hq
  simp only [comp_apply, j, ψ, (extChartAt IG p.2).left_inv hq]

omit [IG.Boundaryless] [IsManifold IG n G] in
/-- **Uniform bounds on partial derivatives over a compact set.** Let `g p`, for `p` in a manifold
`G`, be a family of maps between normed spaces, and let `(p, x) ↦ g p x` be `C^m` at every point of
a compact set `S`. Then the derivatives in `x` of order at most `m` are bounded on `S` by one
constant. -/
theorem IsCompact.exists_forall_norm_iteratedFDeriv_right_le [IsManifold IG 1 G] {g : G → E → F}
    {S : Set (G × E)} (hS : IsCompact S) {m : ℕ}
    (hg : ∀ p ∈ S, ContMDiffAt (IG.prod 𝓘(𝕜, E)) 𝓘(𝕜, F) m (uncurry g) p) :
    ∃ C, ∀ p ∈ S, ∀ j ≤ m, ‖iteratedFDeriv 𝕜 j (g p.1) p.2‖ ≤ C := by
  have h (j : Fin (m + 1)) : ∃ C, ∀ p ∈ S, ‖iteratedFDeriv 𝕜 j (g p.1) p.2‖ ≤ C :=
    hS.exists_bound_of_continuousOn fun p hp ↦
      ((hg p hp).iteratedFDeriv_right (m := 0) (i := j)
        (by rw [zero_add]; exact_mod_cast j.is_le)).continuousAt.continuousWithinAt
  choose C hC using h
  exact ⟨∑ j, |C j|, fun p hp j hj ↦ ((hC ⟨j, by omega⟩ p hp).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))⟩

end PartialDerivatives

section Scalar

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F H M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- **The iterated derivatives along `𝕜` of a `C^(n + k)` function on `M × 𝕜` are `C^n`**, as
functions on `M × 𝕜`, for a boundaryless manifold `M`. -/
theorem ContMDiff.contMDiff_iteratedDeriv_prodMk {f : M × 𝕜 → F} {n : WithTop ℕ∞} (k : ℕ)
    (hf : ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) (n + k) f) :
    ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) n
      fun z : M × 𝕜 ↦ iteratedDeriv k (fun s ↦ f (z.1, s)) z.2 := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    have h : ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) (n + 1 + k) f := by
      rwa [add_assoc, add_comm 1, ← Nat.cast_add_one]
    simpa only [iteratedDeriv_succ] using (ih h).contMDiff_deriv_prodMk

end Scalar

section Coordinates

namespace TauCeti

variable {𝕜 ι E H M F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : (ι → 𝕜) × M → F}

/-- Moving the `i`-th coordinate of a point of `(ι → 𝕜) × M` is smooth in the point and in the new
value of the coordinate. -/
theorem contMDiff_update_prodMk {n : WithTop ℕ∞} (i : ι) :
    ContMDiff ((𝓘(𝕜, ι → 𝕜).prod I).prod 𝓘(𝕜)) (𝓘(𝕜, ι → 𝕜).prod I) n
      (fun p : ((ι → 𝕜) × M) × 𝕜 ↦ (update p.1.1 i p.2, p.1.2)) := by
  have h : ContDiff 𝕜 n fun q : (ι → 𝕜) × 𝕜 ↦ update q.1 i q.2 :=
    contDiff_fst.update i contDiff_snd
  exact (h.contMDiff.comp (contMDiff_fst.fst.prodMk_space contMDiff_snd)).prodMk contMDiff_fst.snd

/-- **Mixed derivatives in two of the coordinates of `ι → 𝕜` commute**, for a `C^(l + m)` function
on `(ι → 𝕜) × M`. -/
theorem iteratedDeriv_update_comm [IsRCLikeNormedField 𝕜] (l m : ℕ)
    (hf : ContMDiff (𝓘(𝕜, ι → 𝕜).prod I) 𝓘(𝕜, F) (l + m : ℕ) f) {i j : ι} (hij : i ≠ j)
    (t : ι → 𝕜) (x : M) (c d : 𝕜) :
    iteratedDeriv l (fun s ↦ iteratedDeriv m (fun r ↦ f (update (update t i s) j r, x)) d) c =
      iteratedDeriv m (fun r ↦ iteratedDeriv l (fun s ↦ f (update (update t j r) i s, x)) c) d := by
  have h : ContDiff 𝕜 (l + m : ℕ) fun z : 𝕜 × 𝕜 ↦ f (update (update t i z.1) j z.2, x) := by
    have := hf.comp ((contMDiff_update_prodMk j).comp
      ((((contMDiff_update_prodMk i).comp (contMDiff_const (c := (t, x)) |>.prodMk
        contMDiff_id)).comp contMDiff_fst).prodMk contMDiff_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  rw [iteratedDeriv_iteratedDeriv_comm h.contDiffAt]
  simp only [update_comm hij]

/-- The derivative of order `m` in the coordinate `i` at the value `c` of that coordinate, of a
`C^(n + m)` function on `(ι → 𝕜) × M`, is `C^n`, for a boundaryless manifold `M`. -/
theorem contMDiff_iteratedDeriv_update [I.Boundaryless] {n : WithTop ℕ∞} (m : ℕ)
    (hf : ContMDiff (𝓘(𝕜, ι → 𝕜).prod I) 𝓘(𝕜, F) (n + m) f) (i : ι) (c : 𝕜) :
    ContMDiff (𝓘(𝕜, ι → 𝕜).prod I) 𝓘(𝕜, F) n
      fun p : (ι → 𝕜) × M ↦ iteratedDeriv m (fun s ↦ f (update p.1 i s, p.2)) c :=
  ((hf.comp (contMDiff_update_prodMk i)).contMDiff_iteratedDeriv_prodMk m).comp
    (contMDiff_id.prodMk contMDiff_const)

end TauCeti

end Coordinates
