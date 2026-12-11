/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Symplectic.Annulus.SmoothIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Ultrafilter
import TauCeti.Analysis.Calculus.ContDiff.PeriodicExtension
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Instances.AddCircle.Annulus

/-!
# Isotopies of the closed strip as isotopies of the plane

Let `h_t`, `t ∈ ℝ`, be maps of the plane, jointly `C^(r+1)` in `(t, p)` (`r ≥ 1`), which on the
closed strip `S = ℝ × [0, 1]` are lifts of diffeomorphisms of the closed annulus
`(ℝ / ℤ) × [0, 1]` preserving each boundary circle: each `h_t` commutes with the deck translation
`(x, y) ↦ (x + 1, y)` on `S`, maps `S` bijectively onto itself and each of its boundary lines into
itself, and has invertible differential at the points of `S`. Off the strip `h_t` need not be
injective. If `h_0` is the identity on `S`, then there are `C^r`
diffeomorphisms `k_t` of the plane, jointly `C^r` in `(t, p)` together with their inverses, which
commute with the deck translation, map each boundary line into itself and `S` onto itself, start at
`k_0 = id`, and agree with `h_t` on `S` for `t ∈ [0, 1]`
(`TauCeti.exists_diffeomorph_eqOn_strip_of_isotopy`). So a smooth isotopy of the closed annulus,
given by maps of the strip only, is the restriction of an isotopy of the plane by deck-equivariant
diffeomorphisms, which is the form in which the fixed-point theorems for isotopies of the annulus
take it.

The maps `k_t` form the flow of the velocity field of the isotopy.

* **The inverse on the strip.** Write `g_t` for the inverse of `h_t` on `S`. Since `h_t - id` is
  periodic in `x` on `S`, it is bounded for `t` in a compact set, so near a point of `ℝ × S` the
  values of `(t, q) ↦ g_t q` stay in a compact set, and each of their cluster values `p` solves
  `h_t p = q`, hence is `g_t q`. So `g` is continuous on `ℝ × S`. The map `(t, p) ↦ (t, h_t p)`
  has invertible differential at the points of `ℝ × S`, and by the inverse function theorem it has
  a `C^(r+1)` local inverse near `(t, h_t p)`, which by continuity of `g` is `(t, q) ↦ (t, g_t q)`
  on `ℝ × S`. So `g` is `C^(r+1)` on `ℝ × S`, up to its boundary.
* **The velocity field.** The field `X_t(q) = ∂ₜ h_t (g_t q)` on `S` is `C^r`, periodic in `x`,
  and its second component vanishes on both boundary lines, since `h_t` maps each of them onto
  itself. It extends to a `C^r` field on the plane, periodic in `x`
  (`TauCeti.exists_contDiff_periodic_eqOn_univ_prod_univ_prod_Icc`), which a bump function of the
  time and of the height, equal to `1` on `[0, 1]`, cuts off to a globally Lipschitz field.
* **The flow.** The time-dependent flow `k_t` of the cut-off field from time `0` consists of `C^r`
  diffeomorphisms of the plane, jointly `C^r` in `(t, p)`
  (`TauCeti.contDiff_timeDependentFlow_jointly`), commuting with the deck translation and
  preserving both boundary lines, hence the strip. For `p ∈ S`, the curve `t ↦ h_t p` solves the
  equation of this flow for `t ∈ [0, 1]` and starts at `h_0 p = p`, so by uniqueness of solutions
  it is `t ↦ k_t p`.

Isotopies of the closed strip defined only for `t ∈ [0, 1]` are reparametrized by
`Real.smoothTransition`, which is constant off `[0, 1]`. This gives the Poincaré–Birkhoff theorem
for a lift `F` which on the strip is the time-one map of such an isotopy from the identity
(`TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy_strip`): the Jacobian
determinants of the diffeomorphisms `k_t` do not vanish and are `1` at `t = 0`, so they are
positive, and `TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy` applies.

## Main results

* `TauCeti.exists_diffeomorph_eqOn_strip_of_isotopy`: a smooth isotopy of the closed strip from the
  identity, through lifts of diffeomorphisms of the closed annulus, is the restriction of a smooth
  isotopy of the plane through deck-equivariant diffeomorphisms preserving the strip.
* `TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy_strip`: a Poincaré–Birkhoff lift
  which on the strip is the time-one map of a smooth isotopy of the closed strip from the identity
  has two fixed points in `[0, 1) × (0, 1)`.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 8, Section 1 (isotopies as flows of time-dependent vector fields).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {h : ℝ → ℝ × ℝ → ℝ × ℝ}

/-! ### The inverse on the strip -/

/-- For times in a compact interval, the displacement `h t p - p` of the points `p` of the strip is
bounded, since it is periodic in `x`. -/
private theorem exists_forall_norm_sub_le (hh : Continuous (uncurry h))
    (hdeck : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h t (p + (1, 0)) = h t p + (1, 0)) (a b : ℝ) :
    ∃ C, ∀ t ∈ Icc a b, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, ‖h t p - p‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (f := fun z : ℝ × (ℝ × ℝ) ↦ h z.1 z.2 - z.2) (hh.sub continuous_snd).continuousOn
  refine ⟨C, fun t ht p hp ↦ ?_⟩
  -- Translate `p` by an integer into the unit square.
  have hk := apply_add_intCast_of_apply_add_on_band (J := Icc 0 1) (f := h t)
    (fun q hq ↦ hdeck t q ⟨mem_univ _, hq⟩) (-⌊p.1⌋) (q := p) hp.2
  have hsq : p + (((-⌊p.1⌋ : ℤ) : ℝ), 0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by simpa using hp.2⟩
    simp only [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hb := hC (t, p + (((-⌊p.1⌋ : ℤ) : ℝ), 0)) ⟨ht, hsq⟩
  simp only at hb
  rwa [hk, add_sub_add_right_eq_sub] at hb

/-- The inverse of `h t` on the strip maps a horizontal line of the strip which `h t` maps into
itself into itself, since `h t` maps that line onto itself. -/
private theorem snd_invFunOn_mk (hh : Continuous (uncurry h))
    (hdeck : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h t (p + (1, 0)) = h t p + (1, 0))
    (hbij : ∀ t, BijOn (h t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hlc : ∀ t x, (h t (x, c)).2 = c) (t x : ℝ) :
    (invFunOn (h t) (univ ×ˢ Icc 0 1) (x, c)).2 = c := by
  have hF (p : ℝ × ℝ) : h t (p.1 + 1, c) = ((h t (p.1, c)).1 + 1, (h t (p.1, c)).2) := by
    simpa [Prod.ext_iff] using hdeck t (p.1, c) ⟨mem_univ _, hc⟩
  have hcont : Continuous fun x : ℝ ↦ h t (x, c) :=
    hh.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  obtain ⟨x', hx'⟩ := surjective_fst_apply_of_apply_add (ℓ := 1) one_ne_zero
    (F := fun p : ℝ × ℝ ↦ h t (p.1, c)) hF (y := (0 : ℝ)) (continuous_fst.comp hcont) x
  rw [show ((x, c) : ℝ × ℝ) = h t (x', c) from Prod.ext hx'.symm (hlc t x').symm,
    (hbij t).invOn_invFunOn.1 ⟨mem_univ _, hc⟩]

/-- The inverse of `h t` on the strip depends continuously on `t` and the point of the strip. -/
private theorem continuousWithinAt_invFunOn (hh : Continuous (uncurry h))
    (hdeck : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h t (p + (1, 0)) = h t p + (1, 0))
    (hbij : ∀ t, BijOn (h t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ univ ×ˢ (univ ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousWithinAt (fun w : ℝ × (ℝ × ℝ) ↦ invFunOn (h w.1) (univ ×ˢ Icc 0 1) w.2)
      (univ ×ˢ (univ ×ˢ Icc 0 1)) z := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  set G := fun w : ℝ × (ℝ × ℝ) ↦ invFunOn (h w.1) S w.2
  have hGS (w : ℝ × (ℝ × ℝ)) (hw : w ∈ univ ×ˢ S) : G w ∈ S :=
    (hbij w.1).surjOn.mapsTo_invFunOn hw.2
  have hhG (w : ℝ × (ℝ × ℝ)) (hw : w ∈ univ ×ˢ S) : h w.1 (G w) = w.2 :=
    (hbij w.1).invOn_invFunOn.2 hw.2
  obtain ⟨C, hC⟩ := exists_forall_norm_sub_le hh hdeck (z.1 - 1) (z.1 + 1)
  -- Near `z`, the values of `G` lie in a compact ball around `z.2`.
  have hev : ∀ᶠ w in 𝓝[univ ×ˢ S] z, G w ∈ closedBall z.2 (C + 1) ∩ S := by
    have h₁ : ∀ᶠ w in 𝓝[univ ×ˢ S] z, w.1 ∈ Icc (z.1 - 1) (z.1 + 1) :=
      nhdsWithin_le_nhds ((continuous_fst.tendsto z).eventually
        (Icc_mem_nhds (by linarith) (by linarith)))
    have h₂ : ∀ᶠ w in 𝓝[univ ×ˢ S] z, w.2 ∈ closedBall z.2 1 :=
      nhdsWithin_le_nhds ((continuous_snd.tendsto z).eventually (closedBall_mem_nhds _ one_pos))
    filter_upwards [self_mem_nhdsWithin, h₁, h₂] with w hw hw₁ hw₂
    refine ⟨?_, hGS w hw⟩
    have hd := hC w.1 hw₁ (G w) (hGS w hw)
    rw [hhG w hw, norm_sub_rev] at hd
    rw [mem_closedBall, dist_eq_norm] at hw₂ ⊢
    calc ‖G w - z.2‖ ≤ ‖G w - w.2‖ + ‖w.2 - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C + 1 := add_le_add hd hw₂
  refine ((isCompact_closedBall _ _).inter_right (isClosed_univ.prod isClosed_Icc))
    |>.tendsto_nhds_of_unique_mapClusterPt hev fun p hp hcl ↦ ?_
  -- A cluster value `p` of `G` at `z` solves `h z.1 p = z.2`, so it is `G z`.
  obtain ⟨U, hU, hUG⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hUz : Tendsto id (U : Filter (ℝ × (ℝ × ℝ))) (𝓝 z) :=
    tendsto_id'.2 (hU.trans nhdsWithin_le_nhds)
  have hlim : Tendsto (fun w ↦ h w.1 (G w)) U (𝓝 (h z.1 p)) :=
    (hh.tendsto (z.1, p)).comp (((continuous_fst.tendsto z).comp hUz).prodMk_nhds hUG)
  have hlim' : Tendsto (fun w ↦ h w.1 (G w)) U (𝓝 z.2) :=
    ((continuous_snd.tendsto z).comp hUz).congr'
      (Filter.eventually_of_mem (hU self_mem_nhdsWithin) fun w hw ↦ (hhG w hw).symm)
  exact (hbij z.1).injOn hp.2 (hGS z hz)
    ((tendsto_nhds_unique hlim hlim').trans (hhG z hz).symm)

/-- The inverse of `h t` on the strip is as smooth, jointly in `t` and the point, as `h`, up to the
boundary of the strip. -/
private theorem contDiffOn_invFunOn {m : WithTop ℕ∞} (hm : m ≠ 0)
    (hh : ContDiff ℝ m (uncurry h))
    (hdeck : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h t (p + (1, 0)) = h t p + (1, 0))
    (hbij : ∀ t, BijOn (h t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hinv : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h t) p).IsInvertible) :
    ContDiffOn ℝ m (fun z : ℝ × (ℝ × ℝ) ↦ invFunOn (h z.1) (univ ×ˢ Icc 0 1) z.2)
      (univ ×ˢ (univ ×ˢ Icc 0 1)) := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  set G := fun w : ℝ × (ℝ × ℝ) ↦ invFunOn (h w.1) S w.2
  intro z hz
  have hhG (w : ℝ × (ℝ × ℝ)) (hw : w ∈ univ ×ˢ S) : h w.1 (G w) = w.2 :=
    (hbij w.1).invOn_invFunOn.2 hw.2
  -- The joint implicit function of `h t p = q` at `(z.1, G z)`.
  set u : ℝ × (ℝ × ℝ) := (z.1, G z)
  have hdu := (hh.contDiffAt (x := u)).hasStrictFDerivAt_fderiv hm
  have hinvu : (fderiv ℝ (uncurry h) u ∘L .inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [← fderiv_slice_right ((hh.differentiable hm) u)]
    exact hinv z.1 _ ((hbij z.1).surjOn.mapsTo_invFunOn hz.2)
  have hfu : uncurry h u = z.2 := hhG z hz
  -- Near `z` in `ℝ × S`, `G` solves `h t (G (t, q)) = q` with values near `G z`, so it is the
  -- joint implicit function there.
  have ht : Tendsto (fun w ↦ ((w.1, G w), w.2)) (𝓝[univ ×ˢ S] z) (𝓝 (u, uncurry h u)) := by
    rw [hfu]
    exact (continuousWithinAt_fst.prodMk (continuousWithinAt_invFunOn hh.continuous hdeck hbij
      hz)).prodMk continuousWithinAt_snd
  have heq : G =ᶠ[𝓝[univ ×ˢ S] z] hdu.jointImplicitFunctionOfProdDomain hinvu := by
    filter_upwards [self_mem_nhdsWithin,
      ht.eventually (hdu.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain hinvu)]
      with w hw hwe
    exact (hwe.1 (hhG w hw)).symm
  have hψ := hdu.contDiffAt_jointImplicitFunctionOfProdDomain hinvu hh.contDiffAt
  rw [show (u.1, uncurry h u) = z from Prod.ext rfl hfu] at hψ
  exact hψ.contDiffWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hz)

/-! ### The velocity field -/

/-- **The velocity field of an isotopy of the strip.** The field `(t, q) ↦ ∂ₜ h_t (h_t⁻¹ q)` on the
strip is `C^n`, periodic in `x`, tangent to both boundary lines, and it is the velocity of the
isotopy: `∂ₜ h_t p` is its value at `(t, h_t p)`. -/
private theorem exists_contDiffOn_velocity {n : ℕ∞} (hh : ContDiff ℝ (n + 1) (uncurry h))
    (hdeck : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h t (p + (1, 0)) = h t p + (1, 0))
    (hbij : ∀ t, BijOn (h t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hline : ∀ t x, (h t (x, 0)).2 = 0 ∧ (h t (x, 1)).2 = 1)
    (hinv : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h t) p).IsInvertible) :
    ∃ V : ℝ × (ℝ × ℝ) → ℝ × ℝ, ContDiffOn ℝ n V (univ ×ˢ (univ ×ˢ Icc 0 1)) ∧
      (∀ t x, ∀ y ∈ Icc (0 : ℝ) 1, V (t, (x + 1, y)) = V (t, (x, y))) ∧
      (∀ t x, (V (t, (x, 0))).2 = 0 ∧ (V (t, (x, 1))).2 = 0) ∧
      ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ h s p) (V (t, h t p)) t := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  set G := fun w : ℝ × (ℝ × ℝ) ↦ invFunOn (h w.1) S w.2
  have hd : Differentiable ℝ (uncurry h) := hh.differentiable (by simp)
  -- The time derivative of `s ↦ h s p` is the derivative of `uncurry h` applied to `(1, 0)`.
  have hderiv (t : ℝ) (p : ℝ × ℝ) :
      HasDerivAt (fun s ↦ h s p) (fderiv ℝ (uncurry h) (t, p) (1, 0)) t := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ (s, p)) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t p)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hd (t, p)).hasFDerivAt.comp_hasDerivAt t h₁
  have hGh (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ S) : G (t, h t p) = p := (hbij t).invOn_invFunOn.1 hp
  have hGS (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ S) : G (t, q) ∈ S := (hbij t).surjOn.mapsTo_invFunOn hq
  have hhG (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ S) : h t (G (t, q)) = q := (hbij t).invOn_invFunOn.2 hq
  -- The second component of the velocity vanishes on a boundary line, since `h_t` maps that line
  -- onto itself.
  have hsnd (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (hlc : ∀ t x, (h t (x, c)).2 = c) (t x : ℝ) :
      (fderiv ℝ (uncurry h) (t, G (t, (x, c))) (1, 0)).2 = 0 := by
    set x' := (G (t, (x, c))).1
    rw [show G (t, (x, c)) = (x', c) from Prod.ext rfl
      (snd_invFunOn_mk hh.continuous hdeck hbij hc hlc t x)]
    have hsnd' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hderiv t (x', c))
    rw [show (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ fun s ↦ h s (x', c)) = fun _ ↦ c from
      funext fun s ↦ hlc s x'] at hsnd'
    simpa using hsnd'.unique (hasDerivAt_const t c)
  have hGc : ContDiffOn ℝ (n + 1) G (univ ×ˢ S) :=
    contDiffOn_invFunOn (by simp) hh hdeck hbij hinv
  refine ⟨fun z ↦ fderiv ℝ (uncurry h) (z.1, G z) (1, 0),
    ((hh.fderiv_right le_rfl).comp_contDiffOn
      (contDiffOn_fst.prodMk (hGc.of_le le_self_add))).clm_apply contDiffOn_const,
    fun t x y hy ↦ ?_,
    fun t x ↦ ⟨hsnd 0 ⟨le_rfl, zero_le_one⟩ (fun t x ↦ (hline t x).1) t x,
      hsnd 1 ⟨zero_le_one, le_rfl⟩ (fun t x ↦ (hline t x).2) t x⟩,
    fun t p hp ↦ by simpa only [hGh t hp] using hderiv t p⟩
  -- Periodicity: `h_t⁻¹` commutes with the deck translation, and so does `h_s` for every `s`.
  have hq : ((x, y) : ℝ × ℝ) ∈ S := ⟨mem_univ _, hy⟩
  set p := G (t, (x, y))
  have hpS : p ∈ S := hGS t hq
  have hp₁ : p + (1, 0) ∈ S := ⟨mem_univ _, by simpa using hpS.2⟩
  have hhp₁ : h t (p + (1, 0)) = (x + 1, y) := by
    rw [hdeck t p hpS, hhG t hq, Prod.mk_add_mk, add_zero]
  have hGp₁ : G (t, (x + 1, y)) = p + (1, 0) := by rw [← hhp₁, hGh t hp₁]
  simp only [hGp₁]
  refine (hderiv t (p + (1, 0))).unique ?_
  rw [show (fun s ↦ h s (p + (1, 0))) = fun s ↦ h s p + (1, 0) from
    funext fun s ↦ hdeck s p hpS]
  exact (hderiv t p).add_const _

/-- A `C¹` field on `ℝ × (ℝ × ℝ)`, periodic in `x` and multiplied by a bump function of the time
and one of the height, is globally Lipschitz: its derivative is bounded on one period of its
support, which is compact. -/
private theorem exists_lipschitzWith_bump_smul {W : ℝ × (ℝ × ℝ) → ℝ × ℝ} (hW : ContDiff ℝ 1 W)
    (hper : ∀ t x y, W (t, (x + 1, y)) = W (t, (x, y))) (χ : ContDiffBump (1 / 2 : ℝ)) :
    ∃ K, LipschitzWith K fun q : ℝ × (ℝ × ℝ) ↦ (χ q.1 * χ q.2.2) • W q := by
  set F := fun q : ℝ × (ℝ × ℝ) ↦ (χ q.1 * χ q.2.2) • W q
  have hFc : ContDiff ℝ 1 F :=
    ((χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd.snd)).smul hW
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (1 / 2 : ℝ) χ.rOut).prod (isCompact_Icc.prod
    (isCompact_closedBall (1 / 2 : ℝ) χ.rOut))).exists_bound_of_continuousOn
      (hFc.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le (hFc.differentiable one_ne_zero)
    fun q ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  by_cases hq : q.1 ∈ closedBall (1 / 2 : ℝ) χ.rOut ∧ q.2.2 ∈ closedBall (1 / 2 : ℝ) χ.rOut
  · -- Translate `q` by an integer in `x` into the compact set.
    set w : ℝ × (ℝ × ℝ) := (0, ((⌊q.2.1⌋ : ℤ) : ℝ), 0)
    have hFw : (fun q' ↦ F (q' + w)) = F := by
      funext ⟨t, x, y⟩
      have h := (Function.Periodic.int_mul (f := fun x ↦ W (t, (x, y))) (c := 1)
        (fun x ↦ hper t x y) ⌊q.2.1⌋) x
      simp only [mul_one] at h
      simp [F, w, h]
    have hq' : q - w ∈ closedBall (1 / 2 : ℝ) χ.rOut ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ closedBall (1 / 2 : ℝ) χ.rOut) :=
      ⟨by simpa [w] using hq.1, ⟨by simp [w], by simpa [w] using (Int.fract_lt_one q.2.1).le⟩,
        by simpa [w] using hq.2⟩
    have hd : fderiv ℝ F q = fderiv ℝ F (q - w) := by
      conv_rhs => rw [← hFw]
      rw [fderiv_comp_add_right, sub_add_cancel]
    rw [hd]
    exact (hC _ hq').trans (le_max_left _ _)
  · -- Off the support of the bumps, `F` vanishes near `q`.
    have hzero : F =ᶠ[𝓝 q] 0 := by
      rw [← χ.tsupport_eq, not_and_or] at hq
      rcases hq with hq | hq
      · filter_upwards [(continuous_fst.tendsto q).eventually
          (notMem_tsupport_iff_eventuallyEq.1 hq)] with q' hq'
        simp [F, hq']
      · filter_upwards [(continuous_snd.snd.tendsto q).eventually
          (notMem_tsupport_iff_eventuallyEq.1 hq)] with q' hq'
        simp [F, hq']
    rw [hzero.fderiv_eq, fderiv_zero]
    simp

/-- **The cut-off velocity field.** A globally Lipschitz `C^n` field on the plane, depending on the
time, periodic in `x` and tangent to both boundary lines of the strip, along which every point of
the strip moves under the isotopy `h` for `t ∈ [0, 1]`. -/
private theorem exists_cutoff_velocity {n : ℕ∞} (hn : 1 ≤ n) (hh : ContDiff ℝ (n + 1) (uncurry h))
    (hdeck : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h t (p + (1, 0)) = h t p + (1, 0))
    (hbij : ∀ t, BijOn (h t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hline : ∀ t x, (h t (x, 0)).2 = 0 ∧ (h t (x, 1)).2 = 1)
    (hinv : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h t) p).IsInvertible) :
    ∃ (X : ℝ → ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0),
      LipschitzWith K (fun q : ℝ × (ℝ × ℝ) ↦ X q.1 q.2) ∧
      ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ) ↦ X q.1 q.2) ∧ (∀ t p, X t (p + (1, 0)) = X t p) ∧
      (∀ t x, (X t (x, 0)).2 = 0 ∧ (X t (x, 1)).2 = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ h s p) (X t (h t p)) t := by
  obtain ⟨V, hV, hVper, hVline, hVh⟩ := exists_contDiffOn_velocity hh hdeck hbij hline hinv
  obtain ⟨W, hW, hWper, hWV⟩ := exists_contDiff_periodic_eqOn_univ_prod_univ_prod_Icc hV hVper
  -- A bump equal to `1` on `[-1 / 2, 3 / 2]` and supported in `[-3 / 2, 5 / 2]`.
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hone (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : χ s = 1 := by
    refine χ.one_of_mem_closedBall ?_
    simp only [χ, Real.closedBall_eq_Icc, mem_Icc]
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_bump_smul (hW.of_le (by exact_mod_cast hn)) hWper χ
  have hmem (t x c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
      ((t, (x, c)) : ℝ × (ℝ × ℝ)) ∈ univ ×ˢ (univ ×ˢ Icc (0 : ℝ) 1) :=
    ⟨mem_univ _, mem_univ _, hc⟩
  refine ⟨fun t p ↦ (χ t * χ p.2) • W (t, p), K, hK,
    ((χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd.snd)).smul hW,
    fun t p ↦ ?_, fun t x ↦ ?_, fun t ht p hp ↦ ?_⟩
  · obtain ⟨x, y⟩ := p
    simp [hWper]
  · simp [hWV (hmem t x 0 ⟨le_rfl, zero_le_one⟩), hWV (hmem t x 1 ⟨zero_le_one, le_rfl⟩),
      (hVline t x).1, (hVline t x).2]
  · have hq := (hbij t).mapsTo hp
    simp only
    rw [hone t ht, hone _ hq.2, one_mul, one_smul, hWV ⟨mem_univ _, hq⟩]
    exact hVh t p hp

/-! ### The isotopy of the plane -/

/-- **A smooth isotopy of the closed strip is the restriction of an isotopy of the plane.** Let
`h t`, `t ∈ ℝ`, be maps of the plane, jointly `C^(n+1)` in `(t, p)` with `n ≥ 1`, each of which
commutes with the deck translation `(x, y) ↦ (x + 1, y)` on the strip `ℝ × [0, 1]`, maps the strip
bijectively onto itself and each of its boundary lines into itself, and has invertible differential
at the points of the strip, and let `h 0` be the identity on the strip. Then there are `C^n`
diffeomorphisms `k t` of the plane, jointly `C^n` in `(t, p)` together with their inverses, such
that `k 0 = id`, every `k t` commutes with the deck translation, maps each boundary line into
itself and the strip bijectively onto itself, and `k t = h t` on the strip for `t ∈ [0, 1]`. The
maps `h t` are not assumed injective off the strip. -/
theorem exists_diffeomorph_eqOn_strip_of_isotopy {n : ℕ∞} (hn : 1 ≤ n)
    (hh : ContDiff ℝ (n + 1) (uncurry h))
    (hdeck : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h t (p + (1, 0)) = h t p + (1, 0))
    (hbij : ∀ t, BijOn (h t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hline : ∀ t x, (h t (x, 0)).2 = 0 ∧ (h t (x, 1)).2 = 1)
    (hinv : ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h t) p).IsInvertible)
    (h0 : EqOn (h 0) id (univ ×ˢ Icc 0 1)) :
    ∃ k : ℝ → (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      (ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ k q.1 q.2) ∧
      (ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ (k q.1).symm q.2) ∧
      (∀ p, k 0 p = p) ∧ (∀ t p, k t (p + (1, 0)) = k t p + (1, 0)) ∧
      (∀ t x, (k t (x, 0)).2 = 0 ∧ (k t (x, 1)).2 = 1) ∧
      (∀ t, BijOn (k t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, EqOn (k t) (h t) (univ ×ˢ Icc 0 1) := by
  obtain ⟨X, K, hXK, hX, hXper, hXline, hXh⟩ :=
    exists_cutoff_velocity hn hh hdeck hbij hline hinv
  have hS := lipschitzWith_timeDependentSuspension hXK
  have hjoint := contDiff_timeDependentFlow_jointly hS hX
  -- The time-dependent flow of the cut-off field, from time `0`.
  let k (t : ℝ) : (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    ⟨⟨timeDependentFlow X hS 0 t, timeDependentFlow X hS t 0,
      leftInverse_timeDependentFlow X hS 0 t, rightInverse_timeDependentFlow X hS 0 t⟩,
      (contDiff_timeDependentFlow_apply hS hX 0 t).contMDiff,
      (contDiff_timeDependentFlow_apply hS hX t 0).contMDiff⟩
  have hk (t : ℝ) : ⇑(k t) = timeDependentFlow X hS 0 t := rfl
  have hks (t : ℝ) : ⇑(k t).symm = timeDependentFlow X hS t 0 := rfl
  have h₀ (t x : ℝ) : (X t (x, 0)).2 = 0 := (hXline t x).1
  have h₁ (t x : ℝ) : (X t (x, 1)).2 = 0 := (hXline t x).2
  have hstrip (s t : ℝ) : MapsTo (timeDependentFlow X hS s t) (univ ×ˢ Icc (0 : ℝ) 1)
      (univ ×ˢ Icc (0 : ℝ) 1) := fun p hp ↦
    ⟨trivial, timeDependentFlow_snd_mem_Icc hS h₀ h₁ s t hp.2⟩
  refine ⟨k, ?_, ?_, fun p ↦ timeDependentFlow_self X hS 0 p,
    fun t p ↦ timeDependentFlow_add_const X hS hXper 0 t p,
    fun t x ↦ ⟨timeDependentFlow_snd_eq_of_snd_eq hS h₀ 0 t rfl,
      timeDependentFlow_snd_eq_of_snd_eq hS h₁ 0 t rfl⟩,
    fun t ↦ InvOn.bijOn ⟨fun p _ ↦ leftInverse_timeDependentFlow X hS 0 t p,
      fun p _ ↦ rightInverse_timeDependentFlow X hS 0 t p⟩ (hstrip 0 t) (hstrip t 0),
    fun t ht p hp ↦ ?_⟩
  · have hc := hjoint.comp
      (by fun_prop : ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ (((0 : ℝ), q.1), q.2))
    simpa only [hk, Function.comp_def] using hc
  · have hc := hjoint.comp
      (by fun_prop : ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ ((q.1, (0 : ℝ)), q.2))
    simpa only [hks, Function.comp_def] using hc
  -- For `t ∈ [0, 1]`, the orbits of the flow and of the isotopy through `p` solve the same
  -- equation, from the same initial point `p`.
  rw [hk]
  refine ODE_solution_unique_of_mem_Icc_right (v := X) (s := fun _ ↦ univ) (K := K)
    (fun s _ ↦ (lipschitzWith_of_lipschitzWith_timeDependentSuspension X hS s).lipschitzOnWith)
    (fun s _ ↦ (hasDerivAt_timeDependentFlow X hS 0 s p).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_timeDependentFlow X hS 0 s p).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _)
    (fun s hs ↦ (hXh s hs p hp).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hXh s (Ico_subset_Icc_self hs) p hp).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _) ?_ ht
  rw [timeDependentFlow_self, h0 hp, id_eq]

/-! ### The Poincaré–Birkhoff theorem for isotopies of the closed strip -/

/-- Along a jointly `C¹` family of diffeomorphisms `k t` of the plane with `k 0 = id`, the Jacobian
determinant of `k t` at every point is positive for `t ≥ 0`, since it never vanishes and is `1` at
`t = 0`. -/
private theorem det_fderiv_pos {n : ℕ∞} (hn : 1 ≤ n)
    {k : ℝ → (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)}
    (hk : ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ k q.1 q.2) (hk0 : ∀ p, k 0 p = p) {t : ℝ}
    (ht : 0 ≤ t) (p : ℝ × ℝ) : 0 < (fderiv ℝ (k t) p).det := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hn).ne'
  set f : ℝ → ℝ := fun s ↦ (fderiv ℝ (k s) p).det with hf
  have hfc : Continuous f :=
    ContinuousLinearMap.continuous_det.comp (ContDiff.fderiv (f := fun s x ↦ k s x)
      (g := fun _ ↦ p) (n := 0) hk contDiff_const (by simpa using hn)).continuous
  -- Every `k s` is a diffeomorphism, so its Jacobian determinant does not vanish.
  have hne (s : ℝ) : f s ≠ 0 := by
    have hd : Differentiable ℝ (k s) := (k s).contMDiff.contDiff.differentiable hn0
    have hds : Differentiable ℝ (k s).symm := (k s).symm.contMDiff.contDiff.differentiable hn0
    exact det_fderiv_ne_zero_of_eqOn_comp_id (S := univ) (uniqueDiffWithinAt_univ) (hd p)
      (hds (k s p)) (fun q _ ↦ (k s).symm_apply_apply q) (mem_univ p)
  have hf0 : f 0 = 1 := by
    have hk0' : ⇑(k 0) = id := funext hk0
    simp only [hf, hk0', fderiv_id, ContinuousLinearMap.det_id]
  by_contra hle
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' ht hfc.continuousOn
    ⟨not_lt.1 hle, hf0 ▸ zero_le_one⟩
  exact hne c hc

/-- **Two fixed points of a Poincaré–Birkhoff lift isotopic to the identity on the closed strip.**
Let `F` be a Poincaré–Birkhoff lift for a density `ρ`, and let `H t`, `t ∈ [0, 1]`, be maps of the
plane, jointly `C⁵` in `(t, p)`, which on the strip `ℝ × [0, 1]` are lifts of diffeomorphisms of
the closed annulus preserving each boundary circle: for `t ∈ [0, 1]`, `H t` commutes with the deck
translation on the strip, maps the strip bijectively onto itself and each of its boundary lines
into itself, and has invertible differential at the points of the strip. If `H 0` is the identity
and `H 1 = F` on the strip, then `F` has two fixed points in `[0, 1) × (0, 1)`, distinct points of
the annulus. Neither the intermediate maps `H t` nor any map off the strip need be injective or
preserve `ρ dx ∧ dy`. -/
theorem IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy_strip {ρ : ℝ × ℝ → ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsPoincareBirkhoffLift ρ F)
    {H : ℝ → ℝ × ℝ → ℝ × ℝ} (hH : ContDiff ℝ 5 (uncurry H))
    (hdeck : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, H t (p + (1, 0)) = H t p + (1, 0))
    (hbij : ∀ t ∈ Icc (0 : ℝ) 1, BijOn (H t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (H t (x, 0)).2 = 0 ∧ (H t (x, 1)).2 = 1)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (H t) p).IsInvertible)
    (h0 : EqOn (H 0) id (univ ×ˢ Icc 0 1)) (h1 : EqOn (H 1) F (univ ×ˢ Icc 0 1)) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ F p = p ∧ F q = q := by
  -- Reparametrized by `smoothTransition`, which is constant off `[0, 1]`, the hypotheses hold at
  -- all times.
  have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hH' : ContDiff ℝ ((4 : ℕ∞) + 1) (uncurry fun t ↦ H (Real.smoothTransition t)) :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨k, hk, -, hk0, hkdeck, hkline, hkbij, hkH⟩ := exists_diffeomorph_eqOn_strip_of_isotopy
    (by norm_num) hH' (fun t ↦ hdeck _ (hσ t)) (fun t ↦ hbij _ (hσ t))
    (fun t ↦ hline _ (hσ t)) (fun t ↦ hinv _ (hσ t)) (by rw [hσ0]; exact h0)
  refine hF.exists_ne_fixedPoints_of_isotopy (h := fun t ↦ (k t).toHomeomorph)
    (by simpa [Function.uncurry_def] using hk)
    (fun t _ ↦ by
      rw [Diffeomorph.coe_toHomeomorph_symm]
      exact (k t).symm.contMDiff.contDiff.of_le (by norm_num))
    (fun t p ↦ by simpa using hkdeck t p) (fun t _ ↦ by simpa using (hkbij t).image_eq)
    (fun t _ x ↦ by simpa using hkline t x)
    (fun t ht p _ ↦ by simpa using det_fderiv_pos (by norm_num) hk hk0 ht.1 p)
    (fun p _ ↦ by simpa using hk0 p) (fun p hp ↦ ?_)
  have h := hkH 1 ⟨zero_le_one, le_rfl⟩ hp
  rw [hσ1] at h
  simpa [h] using h1 hp

end TauCeti
