/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalFrameCoeff
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# The fibre of a vector bundle as sections modulo the vanishing ideal

Let `V` be a smooth real vector bundle of finite rank over a finite-dimensional Hausdorff smooth
manifold `M`, and let `I_x` be the ideal of smooth real functions vanishing at `x`. The smooth
sections `Γ(V)` form a module over `C^∞(M)`, and its submodule `I_x Γ(V)` consists of the finite
sums `∑ fᵢ sᵢ` with `fᵢ(x) = 0`. A smooth section lies in `I_x Γ(V)` exactly when it vanishes at
`x`, so evaluation at `x` identifies the quotient `Γ(V) / I_x Γ(V)` with the fibre `V_x`.

Together with `TauCeti.smoothCotangentEquiv`, which identifies `I_x / I_x²` with the cotangent
space `T_x*M` at interior points `x`, this turns the algebraic description of differential
operators between modules of sections into fibrewise statements: a `C^∞(M)`-linear construction
on sections that descends to the quotients by `I_x Γ(V)` becomes a map between fibres at `x`.

Finite rank enters through local frames: near `x` a section is a finite combination of frame
sections, which is what makes `I_x Γ(V)`, a submodule of *finite* sums, large enough.

## Main results

* `TauCeti.mem_smoothVanishingIdeal_smul_top_iff`: a smooth section lies in `I_x Γ(V)` if and
  only if it vanishes at `x`.
* `TauCeti.mem_smoothVanishingIdeal_pow_succ_smul_top_of_iteratedFDeriv_eq_zero`: at an interior
  point `x`, a smooth section whose frame coefficients have vanishing `r`-jet at `x` lies in
  `I_x ^ (r + 1) Γ(V)`.
* `iteratedFDeriv_continuousLinearMapAt_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top` in the
  namespace `OpenPartialHomeomorph`: conversely, the frame coefficients of a section in
  `I_x ^ (m + 1) Γ(V)`, read in a chart of the maximal atlas, have vanishing derivatives of order
  at most `m` at the image of `x`.
* `ContMDiffSection.ker_evalLinearMap`: the kernel of evaluation at `x` is `I_x Γ(V)`.
* `TauCeti.smoothSectionFiberEquiv`: the real-linear equivalence `Γ(V) / I_x Γ(V) ≃ V_x` sending
  the class of `s` to `s x`, and `TauCeti.smoothSectionFiberEquiv_smul`, its compatibility with
  multiplication by smooth functions through evaluation at `x`.
* `TauCeti.smoothSectionFiberMap`: a `C^∞(M)`-linear map `L : Γ(V) → Γ(W)` is tensorial, and
  induces the real-linear fibre map `V_x → W_x`, `s x ↦ (L s) x`
  (`TauCeti.smoothSectionFiberMap_apply`); fibre maps are compatible with composition and with
  multiplication by smooth functions, and a smooth bundle map acting on sections has its own
  fibre maps (`TauCeti.smoothSectionFiberMap_mapFunctionLinearMap`).
* `TauCeti.smoothSectionFiberMapEquiv`: the fibre maps of a `C^∞(M)`-linear equivalence of
  sections of finite-rank bundles are real-linear equivalences of the fibres.

## Implementation notes

A section vanishing near `x` is `(1 - χ) s` for a bump function `χ` equal to one near `x`, so it
lies in `I_x Γ(V)`. The class of a section modulo `I_x Γ(V)` is an additive operation, and
`f s - f(x) s = (f - f(x)) s` shows it is linear over smooth functions through evaluation at
`x`. The tensoriality criterion `TauCeti.Manifold.eq_of_contMDiff_tensorial`, proved by a cut-off
local frame expansion, then shows that this class depends only on the value at `x`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer,
  1993, §§1.3–1.6 and §12.
-/

public section

noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A section in `I_x Γ(V)` vanishes at `x`. -/
theorem apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top {x : M} {s : Cₛ^∞⟮I; F, V⟯}
    (hs : s ∈ smoothVanishingIdeal I x • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)) :
    s x = 0 := by
  refine Submodule.smul_induction_on (p := fun s : Cₛ^∞⟮I; F, V⟯ ↦ s x = 0) hs ?_ ?_
  · intro f hf t _
    simp [mem_smoothVanishingIdeal_iff.mp hf]
  · intro s t hs ht
    simp [hs, ht]

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- A smooth section vanishing on a neighbourhood of `x` lies in `I_x ^ m Γ(V)` for every `m`. -/
theorem mem_smoothVanishingIdeal_pow_smul_top_of_eventuallyEq_zero {x : M} {s : Cₛ^∞⟮I; F, V⟯}
    (hs : ∀ᶠ y in 𝓝 x, s y = 0) (m : ℕ) :
    s ∈ smoothVanishingIdeal I x ^ m • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hs).mem_iff.mp hs
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have hχ : ⇑χ = ρ := ContMDiffMap.coeFn_mk _ _
  have hfac : s = (1 - χ) ^ m • s := by
    ext y
    by_cases hy : ρ y = 0
    · simp [hχ, hy]
    · simp [(hρ (Function.mem_support.mpr hy)).out]
  rw [hfac]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (by simp [hχ]) m) Submodule.mem_top

/-- A smooth section vanishing on a neighbourhood of `x` lies in `I_x Γ(V)`. -/
theorem mem_smoothVanishingIdeal_smul_top_of_eventuallyEq_zero {x : M} {s : Cₛ^∞⟮I; F, V⟯}
    (hs : ∀ᶠ y in 𝓝 x, s y = 0) :
    s ∈ smoothVanishingIdeal I x • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) := by
  simpa using mem_smoothVanishingIdeal_pow_smul_top_of_eventuallyEq_zero hs 1

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **A section vanishing at a point is a finite sum of products with functions vanishing
there.** A smooth section of a finite-rank bundle vanishing at `x` lies in `I_x Γ(V)`. -/
theorem mem_smoothVanishingIdeal_smul_top_of_apply_eq_zero {x : M} {s : Cₛ^∞⟮I; F, V⟯}
    (hs : s x = 0) :
    s ∈ smoothVanishingIdeal I x • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) := by
  classical
  let N := smoothVanishingIdeal I x • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)
  -- The class modulo `I_x Γ(V)` of a smooth section, extended by zero to all sections.
  let Φ : (Π y : M, V y) → Cₛ^∞⟮I; F, V⟯ ⧸ N := fun u ↦
    if hu : CMDiff ∞ (T% u) then Submodule.Quotient.mk ⟨u, hu⟩ else 0
  have hΦ {u : Π y : M, V y} (hu : CMDiff ∞ (T% u)) : Φ u = Submodule.Quotient.mk ⟨u, hu⟩ :=
    dite_eq_left hu
  -- `Φ` is tensorial, so it only depends on the value at `x`.
  have h := Manifold.eq_of_contMDiff_tensorial (I := I) Φ x
    (fun hu hu' ↦ by
      rw [hΦ (hu.add_section hu'), hΦ hu, hΦ hu', ← Submodule.Quotient.mk_add]
      exact congrArg _ (ContMDiffSection.ext fun y ↦ by simp))
    (fun {f u} hf hu ↦ by
      rw [hΦ (hf.smul_section hu), hΦ hu, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      let g : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ f y - f x, hf.sub contMDiff_const⟩
      have hg_apply (y : M) : g y = f y - f x := rfl
      have hg : (⟨f • u, hf.smul_section hu⟩ : Cₛ^∞⟮I; F, V⟯) - f x • ⟨u, hu⟩ = g • ⟨u, hu⟩ := by
        ext y
        simp [hg_apply, sub_smul]
      rw [hg]
      exact Submodule.smul_mem_smul (by rw [mem_smoothVanishingIdeal_iff, hg_apply, sub_self])
        Submodule.mem_top)
    s.contMDiff (contMDiff_zeroSection ℝ V) (by simpa using hs)
  rw [hΦ s.contMDiff, hΦ (contMDiff_zeroSection ℝ V)] at h
  exact (Submodule.Quotient.mk_eq_zero N).mp (h.trans ((Submodule.Quotient.mk_eq_zero N).mpr
    (Submodule.zero_mem N)))

/-- A smooth section of a finite-rank bundle lies in `I_x Γ(V)`, the submodule of finite sums of
products with smooth functions vanishing at `x`, if and only if it vanishes at `x`. -/
@[simp]
theorem mem_smoothVanishingIdeal_smul_top_iff {x : M} {s : Cₛ^∞⟮I; F, V⟯} :
    s ∈ smoothVanishingIdeal I x • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) ↔ s x = 0 :=
  ⟨apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top,
    mem_smoothVanishingIdeal_smul_top_of_apply_eq_zero⟩

/-- **Sections with vanishing `r`-jet.** At an interior point `x`, if the chart expression of the
coefficients of a smooth section `s` in a trivialization `e` has vanishing derivatives of every
order at most `r` at `x`, then `s` lies in `I_x ^ (r + 1) Γ(V)`: it is a finite sum of
sections times products of `r + 1` smooth functions vanishing at `x`. -/
theorem mem_smoothVanishingIdeal_pow_succ_smul_top_of_iteratedFDeriv_eq_zero
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet)
    (hxI : I.IsInteriorPoint x) {r : ℕ} {s : Cₛ^∞⟮I; F, V⟯}
    (hs : ∀ k ≤ r, iteratedFDeriv ℝ k ((fun y ↦ (e ⟨y, s y⟩).2) ∘ (extChartAt I x).symm)
      (extChartAt I x x) = 0) :
    s ∈ smoothVanishingIdeal I x ^ (r + 1) •
      (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) := by
  classical
  let b := Module.finBasis ℝ F
  have he : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) he).mem_iff.mp he
  let c := e.cutoffLocalFrameCoeff b ⟨ρ, ρ.contMDiff⟩ hρ
  obtain ⟨fr', hfr', hfreq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := ∞) b le_rfl hx
  let fr (i : Fin (Module.finrank ℝ F)) : Cₛ^∞⟮I; F, V⟯ := ⟨fr' i, hfr' i⟩
  -- Near `x`, the cut-off coefficient `c i s` is the `i`-th coordinate of the frame coefficients.
  have hcoeff (i : Fin (Module.finrank ℝ F)) : ((c i s : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 x]
      (b.coord i).toContinuousLinearMap ∘ fun y ↦ (e ⟨y, s y⟩).2 := by
    filter_upwards [ρ.eventuallyEq_one, he] with y hy hyb
    have h := e.cutoffLocalFrameCoeff_apply b ⟨ρ, ρ.contMDiff⟩ hρ i s y
    rw [ContMDiffMap.coeFn_mk, hy, Pi.one_apply, one_mul,
      e.localFrameCoeff_apply_of_mem_baseSet b hyb] at h
    simp [c, h, Bundle.Trivialization.basisAt]
  -- Each cut-off coefficient has vanishing `r`-jet at `x`, so it lies in `I_x ^ (r + 1)`.
  have hc (i : Fin (Module.finrank ℝ F)) : c i s ∈ smoothVanishingIdeal I x ^ (r + 1) := by
    rw [mem_smoothVanishingIdeal_pow_succ_iff_of_isInteriorPoint hxI]
    intro k hk
    have hg : ContDiffAt ℝ ∞ ((fun y ↦ (e ⟨y, s y⟩).2) ∘ (extChartAt I x).symm)
        (extChartAt I x x) :=
      ((e.contMDiffAt_section_iff hx).mp
        (s.contMDiff x)).contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hxI
    have hc : ((c i s : C^∞⟮I, M; ℝ⟯) : M → ℝ) ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
        (b.coord i).toContinuousLinearMap ∘
          ((fun y ↦ (e ⟨y, s y⟩).2) ∘ (extChartAt I x).symm) := by
      have h := (continuousAt_extChartAt_symm (I := I) x).tendsto
      rw [extChartAt_to_inv] at h
      exact h.eventually (hcoeff i)
    rw [(hc.iteratedFDeriv ℝ k).eq_of_nhds,
      ContinuousLinearMap.iteratedFDeriv_comp_left _ hg (by exact_mod_cast le_top), hs k hk]
    ext v
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
  -- Near `x`, `s` is the sum of the `c i s • fr i`; the difference vanishes near `x`.
  have hsum : ∀ᶠ y in 𝓝 x, (s - ∑ i, c i s • fr i) y = 0 := by
    filter_upwards [ρ.eventuallyEq_one, eventually_all.2 hfreq] with y hy hfry
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero]
    exact e.apply_eq_sum_cutoffLocalFrameCoeff_smul b ⟨ρ, ρ.contMDiff⟩ hρ fr s hy hfry
  rw [← sub_add_cancel s (∑ i, c i s • fr i)]
  exact add_mem (mem_smoothVanishingIdeal_pow_smul_top_of_eventuallyEq_zero hsum (r + 1))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hc i) Submodule.mem_top)

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

/-- **Sections in a power of the vanishing ideal have vanishing jets in charts and frames.** If
`s ∈ I_x ^ (m + 1) Γ(V)`, then the frame coefficients `tV s ∘ e⁻¹` of `s`, read in a chart `e` of
the maximal atlas and a frame `tV` around `x`, have vanishing derivatives of order at most `m` at
`e x`. -/
theorem iteratedFDeriv_continuousLinearMapAt_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (tV : Trivialization F (π F V)) [MemTrivializationAtlas tV] {x : M} (hx : x ∈ e.source)
    (hxV : x ∈ tV.baseSet) {m : ℕ} {s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
    (hs : s ∈ smoothVanishingIdeal 𝓘(ℝ, E) x ^ (m + 1) •
      (⊤ : Submodule C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x) =
      0 := by
  have hy : e.symm (e x) ∈ tV.baseSet := by rwa [e.left_inv hx]
  have hG (t : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) := e.contDiffAt_continuousLinearMapAt_symm_apply tV
    (contMDiffOn_symm_of_mem_maximalAtlas he) t (e.map_source hx) hy
  refine Submodule.smul_induction_on (p := fun s ↦ ∀ k ≤ m,
    iteratedFDeriv ℝ k (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x) = 0)
    hs (fun f hf t _ k hk ↦ ?_) (fun a b ha hb k hk ↦ ?_) k hk
  · -- The frame coefficients of `f • t` are those of `t` times the chart expression `g` of `f`,
    -- which vanishes to order `m + 1` at `e x`.
    set g : E → ℝ := (f : M → ℝ) ∘ e.symm
    have hg : ContDiffAt ℝ ∞ g (e x) :=
      ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas f.contMDiff.contMDiffAt he hx
    let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
    have hfun : (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((f • t) (e.symm y))) =
        fun y ↦ (L ∘ g) y (tV.continuousLinearMapAt ℝ (e.symm y) (t (e.symm y))) := by
      funext y
      simp [L, g]
    rw [hfun]
    refine iteratedFDeriv_clm_apply_eq_zero_of_lt_add (L.contDiff.contDiffAt.comp _ hg) (hG t)
      (m := m + 1) (n := 0) (fun i hi ↦ ?_) (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) (by omega)
      (by exact_mod_cast le_top)
    rw [L.iteratedFDeriv_comp_left hg (by exact_mod_cast le_top),
      e.iteratedFDeriv_comp_symm_eq_zero_of_mem_smoothVanishingIdeal_pow he hx hf (by omega)]
    ext
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
  · have hfun : (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((a + b) (e.symm y))) =
        (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (a (e.symm y))) +
          fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (b (e.symm y)) := by
      funext y
      simp
    rw [hfun, iteratedFDeriv_add_apply ((hG a).of_le (by exact_mod_cast le_top))
      ((hG b).of_le (by exact_mod_cast le_top)), ha k hk, hb k hk, add_zero]

end OpenPartialHomeomorph

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The kernel of evaluation at `x` on smooth sections of a finite-rank bundle is `I_x Γ(V)`. -/
theorem ker_evalLinearMap [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] (x : M) :
    LinearMap.ker (evalLinearMap I F ∞ V x) =
      (TauCeti.smoothVanishingIdeal I x •
        (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)).restrictScalars ℝ := by
  ext s
  simp [TauCeti.mem_smoothVanishingIdeal_smul_top_iff]

end ContMDiffSection

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

variable (I F V) in
/-- **The fibre of a vector bundle is the module of sections modulo the vanishing ideal.** For a
smooth real vector bundle `V` of finite rank over a finite-dimensional Hausdorff manifold,
evaluation at `x` induces a real-linear equivalence `Γ(V) / I_x Γ(V) ≃ V_x`. -/
def smoothSectionFiberEquiv (x : M) :
    (Cₛ^∞⟮I; F, V⟯ ⧸ smoothVanishingIdeal I x • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)) ≃ₗ[ℝ]
      V x :=
  (Submodule.Quotient.restrictScalarsEquiv ℝ _).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ContMDiffSection.ker_evalLinearMap x).symm ≪≫ₗ
    (ContMDiffSection.evalLinearMap I F ∞ V x).quotKerEquivOfSurjective
      (ContMDiffSection.evalLinearMap_surjective ∞ x)

/-- The equivalence `Γ(V) / I_x Γ(V) ≃ V_x` sends the class of a section to its value at `x`. -/
@[simp]
theorem smoothSectionFiberEquiv_mk (x : M) (s : Cₛ^∞⟮I; F, V⟯) :
    smoothSectionFiberEquiv I F V x (Submodule.Quotient.mk s) = s x := by
  simp [smoothSectionFiberEquiv]

/-- The inverse of `Γ(V) / I_x Γ(V) ≃ V_x` sends the value of a section at `x` to its class. -/
@[simp]
theorem smoothSectionFiberEquiv_symm_apply (x : M) (s : Cₛ^∞⟮I; F, V⟯) :
    (smoothSectionFiberEquiv I F V x).symm (s x) = Submodule.Quotient.mk s := by
  rw [LinearEquiv.symm_apply_eq, smoothSectionFiberEquiv_mk]

/-- The equivalence `Γ(V) / I_x Γ(V) ≃ V_x` turns multiplication by a smooth function into
multiplication by its value at `x`. -/
@[simp]
theorem smoothSectionFiberEquiv_smul (x : M) (f : C^∞⟮I, M; ℝ⟯)
    (q : Cₛ^∞⟮I; F, V⟯ ⧸ smoothVanishingIdeal I x • (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)) :
    smoothSectionFiberEquiv I F V x (f • q) = f x • smoothSectionFiberEquiv I F V x q := by
  induction q using Submodule.Quotient.induction_on with
  | H s => rw [← Submodule.Quotient.mk_smul, smoothSectionFiberEquiv_mk,
      smoothSectionFiberEquiv_mk, ContMDiffSection.smul_apply]

/-! ### Fibre maps of function-linear maps of sections -/

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]

/-- **The fibre map of a function-linear map of sections.** A `C^∞(M)`-linear map
`L : Γ(V) → Γ(W)` is tensorial: for a smooth real vector bundle `V` of finite rank, the value
`(L s)(x)` depends only on `s(x)`. So `L` induces a real-linear map `V_x → W_x`, sending `s(x)` to
`(L s)(x)` (`TauCeti.smoothSectionFiberMap_apply`); it depends real-linearly on `L`. -/
def smoothSectionFiberMap (x : M) :
    (Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) →ₗ[ℝ] (V x →ₗ[ℝ] W x) where
  -- A section vanishing at `x` lies in `I_x Γ(V)`, which `L` maps into `I_x Γ(W)`.
  toFun L := (ContMDiffSection.evalLinearMap I F ∞ V x).liftOfSurjective
    (ContMDiffSection.evalLinearMap_surjective ∞ x)
    ⟨ContMDiffSection.evalLinearMap I F' ∞ W x ∘ₗ L.restrictScalars ℝ, fun s hs ↦ by
      simpa using apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top
        (Submodule.smul_top_le_comap_smul_top _ L
          (by simpa [ContMDiffSection.ker_evalLinearMap] using hs))⟩
  map_add' _ _ := by
    ext v
    obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x v
    simp only [LinearMap.add_apply, LinearMap.equivOfSurjective_apply]
    simp
  map_smul' _ _ := by
    ext v
    obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x v
    simp only [LinearMap.smul_apply, LinearMap.equivOfSurjective_apply]
    simp

/-- The fibre map of a function-linear map `L` of sections sends `s(x)` to `(L s)(x)`. -/
@[simp]
theorem smoothSectionFiberMap_apply (x : M)
    (L : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    smoothSectionFiberMap x L (s x) = L s x := by
  rw [← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := F) (n := ∞) (V := V) x s]
  simp only [smoothSectionFiberMap, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.equivOfSurjective_apply]
  simp

/-- A real-linear map `V_x → W_x` agrees with the fibre map of `L` as soon as it sends the value
of every smooth section `s` at `x` to `(L s)(x)`. -/
theorem smoothSectionFiberMap_eq_iff (x : M)
    (L : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) (T : V x →ₗ[ℝ] W x) :
    smoothSectionFiberMap x L = T ↔ ∀ s : Cₛ^∞⟮I; F, V⟯, T (s x) = L s x := by
  refine ⟨fun h s ↦ h ▸ smoothSectionFiberMap_apply x L s, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply, smoothSectionFiberMap_apply, h]

/-- The fibre map of the identity is the identity. -/
@[simp]
theorem smoothSectionFiberMap_id (x : M) :
    smoothSectionFiberMap x (LinearMap.id : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) =
      LinearMap.id :=
  (smoothSectionFiberMap_eq_iff x _ _).2 fun _ ↦ rfl

/-- The fibre map turns multiplication by a smooth function into multiplication by its value. -/
@[simp]
theorem smoothSectionFiberMap_smul (x : M) (f : C^∞⟮I, M; ℝ⟯)
    (L : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) :
    smoothSectionFiberMap x (f • L) = f x • smoothSectionFiberMap x L :=
  (smoothSectionFiberMap_eq_iff x _ _).2 fun s ↦ by
    simp [ContMDiffSection.smul_apply]

/-- Fibre maps compose: the fibre map of `L ∘ L'` is the composition of the fibre maps. -/
@[simp]
theorem smoothSectionFiberMap_comp [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]
    {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle F'' U] [VectorBundle ℝ F'' U] (x : M)
    (L : Cₛ^∞⟮I; F', W⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F'', U⟯)
    (L' : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) :
    smoothSectionFiberMap x (L ∘ₗ L') = smoothSectionFiberMap x L ∘ₗ smoothSectionFiberMap x L' :=
  (smoothSectionFiberMap_eq_iff x _ _).2 fun s ↦ by simp

/-- The fibre maps of a function-linear equivalence `e : Γ(V) ≃ Γ(W)` of sections of finite-rank
bundles form a real-linear equivalence `V_x ≃ W_x`, with inverse the fibre map of `e.symm`. -/
def smoothSectionFiberMapEquiv [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]
    (x : M) (e : Cₛ^∞⟮I; F, V⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) : V x ≃ₗ[ℝ] W x :=
  LinearEquiv.ofLinearMap (smoothSectionFiberMap x e.toLinearMap)
    (smoothSectionFiberMap x e.symm.toLinearMap)
    (by rw [← smoothSectionFiberMap_comp, e.comp_symm, smoothSectionFiberMap_id])
    (by rw [← smoothSectionFiberMap_comp, e.symm_comp, smoothSectionFiberMap_id])

/-- The fibre equivalence of `e` is the fibre map of `e`. -/
@[simp]
theorem coe_smoothSectionFiberMapEquiv [FiniteDimensional ℝ F']
    [ContMDiffVectorBundle ∞ F' W I] (x : M)
    (e : Cₛ^∞⟮I; F, V⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) :
    ⇑(smoothSectionFiberMapEquiv x e) = smoothSectionFiberMap x e.toLinearMap :=
  (rfl)

/-- The inverse of the fibre equivalence of `e` is the fibre map of `e.symm`. -/
@[simp]
theorem coe_smoothSectionFiberMapEquiv_symm [FiniteDimensional ℝ F']
    [ContMDiffVectorBundle ∞ F' W I] (x : M)
    (e : Cₛ^∞⟮I; F, V⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) :
    ⇑(smoothSectionFiberMapEquiv x e).symm = smoothSectionFiberMap x e.symm.toLinearMap :=
  (rfl)

/-- The fibre maps of a function-linear equivalence `e : Γ(V) ≃ Γ(W)` of sections of finite-rank
bundles are bijective. -/
theorem smoothSectionFiberMap_bijective [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]
    (x : M) (e : Cₛ^∞⟮I; F, V⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯) :
    Function.Bijective (smoothSectionFiberMap x e.toLinearMap) :=
  (smoothSectionFiberMapEquiv x e).bijective

/-- The fibre maps of the action on sections of a smooth bundle map `ϕ` are the maps `ϕ x`. -/
@[simp]
theorem smoothSectionFiberMap_mapFunctionLinearMap (x : M) (ϕ : ∀ x, V x →ₗ[ℝ] W x)
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F')) ∞
      (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F' W))) :
    smoothSectionFiberMap x (ContMDiffSection.mapFunctionLinearMap ϕ hϕ) = ϕ x :=
  (smoothSectionFiberMap_eq_iff x _ _).2 fun s ↦
    (ContMDiffSection.mapFunctionLinearMap_apply ϕ hϕ s x).symm

end TauCeti
