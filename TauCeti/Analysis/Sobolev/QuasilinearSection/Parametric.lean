/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.QuasilinearSection
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Analysis.Fredholm.LevelSet.Parametric.Basic
import TauCeti.Analysis.Sobolev.QuasilinearSection.ZeroSet
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Local parametric transversality for quasilinear first-order equations

Let `X` be a space of `Lᵖ(μ)` jets `x = (ξ, ξ_s, ξ_t)` on the plane whose values `ξ` have bounded
continuous representatives `e x`, as in `TauCeti.Analysis.Sobolev.QuasilinearSection`. This file
considers the equations

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) + ∑ cᵢ gᵢ(z, ξ) = 0`, with `G(z, 0) = 0`,

depending on finitely many real parameters `cᵢ`, near the solution `ξ = 0`, `c = 0`. The
coefficients are given only for values of `ξ` in a ball `B(0, r)`, as happens when the unknown is a
map into a manifold read in a chart along a reference map.

`TauCeti.exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq` says the following. Let
the coefficients and the `gᵢ` be uniformly `C^n` in the fibre, with `A(z, 0)` bounded, let the
linearization `D` at `ξ = 0`, `c = 0` be Fredholm of index less than `n`, where `n ≥ 1`, and let the
functions `gᵢ(z, 0)` span its cokernel. Then for `c` outside a nowhere dense set, every solution
`(ξ, c)` near `(0, 0)` is *regular*: the linearized equation at `ξ` can be solved for every
right-hand side in `Lᵖ`. The equation and its linearization are stated almost everywhere, in terms
of the coefficients themselves.

More generally, the parameter may be taken from a Banach space `Λ`, with a `C^n` map
`N : X × Λ → Lᵖ` in place of `∑ cᵢ gᵢ(z, ξ)`
(`TauCeti.exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_add_eq`). This allows the
space of parameters to be fixed in advance, independently of the solution at which the equation is
considered. The statement for finitely many parameters is the case `N (ξ, c) = ∑ cᵢ gᵢ(·, ξ)`.

**Proof.** Composing the coefficients with a cutoff in the fibre makes them defined for all values
without changing them near `ξ = 0`, and the sections of
`TauCeti.Analysis.Sobolev.QuasilinearSection` built from them are `C^n` at `ξ = 0`
(`TauCeti.exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq`).
This is the regularity that the local form of the Sard-Smale theorem
(`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl`) needs for index less
than `n`; for index at most `0`, `C¹` is enough.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.5 (the Sard-Smale theorem).
* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {r C : ℝ} {n : ℕ}

/-- The superposition section of a variation `g` uniformly `C^n` on the ball `B(0, r)` in the fibre:
a strictly differentiable map `N`, of class `C^n` at `0`, with `N 0 = d`, the class of `g(z, 0)`,
which on the `x` with values in a smaller ball `B(0, δ)` is `g(z, ξ)`, with derivative
`h ↦ ∂_y g(z, ξ) h`.

It is a difference of two sections of the form in
`TauCeti.exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq`, which cancels `ξ_s`. -/
private theorem exists_variation [FiniteDimensional ℝ V]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hr : 0 < r) (hn : n ≠ 0) {g : ℝ × ℝ → V → V} (hg : IsUniformlyContDiffOn n U (ball 0 r) g)
    {d : Lp V p μ} (hd : d =ᵐ[μ] fun z ↦ g z 0) :
    ∃ (N : X → Lp V p μ) (N' : X → X →L[ℝ] Lp V p μ), (∀ x, HasStrictFDerivAt N (N' x) x) ∧
      ContDiffAt ℝ n N 0 ∧ N 0 = d ∧ ∃ δ > 0, ∀ x, (∀ z, ‖e x z‖ < δ) →
        (N x =ᵐ[μ] fun z ↦ g z (e x z)) ∧
        ∀ h, N' x h =ᵐ[μ] fun z ↦ fderiv ℝ (g z) (e x z) (e h z) := by
  have h0 := IsUniformlyContDiffOn.const (V := V) n U (ball 0 r) (0 : V →L[ℝ] V)
  obtain ⟨S₀, S₀', hS₀, hS₀n, hS₀0, -, δ₀, hδ₀, -, hS₀x⟩ :=
    exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq he hU hr hn h0 (C := 0) (by simp)
      (.const n U (ball 0 r) (0 : V))
  obtain ⟨T, T', hT, hTn, hT0, -, δ₁, hδ₁, -, hTx⟩ :=
    exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq he hU hr hn h0 (C := 0) (by simp) hg
  refine ⟨fun x ↦ T x - S₀ x + d, fun x ↦ T' x - S₀' x, fun x ↦ ((hT x).sub (hS₀ x)).add_const _,
    (hTn.sub hS₀n).add contDiffAt_const, by simp [hT0, hS₀0], min δ₀ δ₁, lt_min hδ₀ hδ₁,
    fun x hx ↦ ?_⟩
  replace hS₀x := hS₀x x fun z ↦ (hx z).trans_le (min_le_left _ _)
  replace hTx := hTx x fun z ↦ (hx z).trans_le (min_le_right _ _)
  refine ⟨?_, fun h ↦ ?_⟩
  · filter_upwards [hTx.1, hS₀x.1, Lp.coeFn_sub (T x) (S₀ x),
      Lp.coeFn_add (T x - S₀ x) d, hd] with z h₁ h₂ h₃ h₄ h₅
    rw [h₄, Pi.add_apply, h₃, Pi.sub_apply, h₁, h₂, h₅]
    simp
  · filter_upwards [hTx.2 h, hS₀x.2 h, Lp.coeFn_sub (T' x h) (S₀' x h)]
      with z h₁ h₂ h₃
    rw [sub_apply, h₃, Pi.sub_apply, h₁, h₂]
    simp

/-- **Local parametric transversality for quasilinear first-order equations, with parameters in a
Banach space.** Let the coefficients `A` and `G` be uniformly `C^n` on the ball `B(0, r)` for
`z ∈ U`, with `A(z, 0)` bounded and `G(z, 0) = 0`, and let `N : X × Λ → Lᵖ` be `C^n` at `(0, 0)`,
with `N(x, 0) = 0`, so that `ξ = 0` solves the equation with parameter `0`. Let the linearization
`D h = h_s + A(z, 0) h_t + ∂_y G(z, 0) h` be Fredholm of index less than `n`, and let its range
together with the range of the derivative of `N` in the parameter span `Lᵖ`. Then there are a
neighbourhood `U'` of `(0, 0)` and a nowhere dense set `Z ⊆ Λ` such that every `(x, l) ∈ U'` takes
values in `B(0, r)`, and if `x` solves

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) + N(x, l) = 0`

almost everywhere and `l ∉ Z`, then the linearization of this equation at `x` is onto `Lᵖ`. -/
theorem exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_add_eq
    [FiniteDimensional ℝ V] [CompleteSpace X] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [CompleteSpace Λ] {N : X × Λ → Lp V p μ} {D : X →L[ℝ] Lp V p μ}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hr : 0 < r) (hA : IsUniformlyContDiffOn n U (ball 0 r) A) (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyContDiffOn n U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hN : ContDiffAt ℝ n N 0) (hN0 : ∀ᶠ x in 𝓝 0, N (x, 0) = 0)
    (hD : ∀ h : X, D h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
      A z 0 ((h : Lp (V × V × V) p μ) z).2.2 + fderiv ℝ (G z) 0 ((h : Lp (V × V × V) p μ) z).1)
    (hDF : D.IsFredholm) (hind : D.index.toNat < n)
    (hspan : D.range ⊔ ((fderiv ℝ N 0).comp (ContinuousLinearMap.inr ℝ X Λ)).range = ⊤) :
    ∃ U' ∈ 𝓝 (0 : X × Λ), ∃ Z : Set Λ, IsNowhereDense Z ∧ ∀ x l, (x, l) ∈ U' →
      (∀ z, ‖e x z‖ < r) ∧
      ((∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + G z (e x z) + N (x, l) z = 0) →
        l ∉ Z → ∀ φ : Lp V p μ, ∃ h : X, ∀ᵐ z ∂μ,
          ((h : Lp (V × V × V) p μ) z).2.1 + A z (e x z) ((h : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (A z) (e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (G z) (e x z) (e h z) + fderiv ℝ N (x, l) (h, 0) z = φ z) := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt hind
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  obtain ⟨S, S', hS, hSn, hS0, hSD, δ, hδ, hδr, hSx⟩ :=
    exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq he hU hr hn hA hAC hG
  replace hSD := hSD D hD
  -- The derivative of the section `S x + N (x, l)` of all the equations.
  have hf {q : X × Λ} (hq : ContDiffAt ℝ n N q) :
      HasFDerivAt (fun q : X × Λ ↦ S q.1 + N q)
        ((S' q.1).comp (ContinuousLinearMap.fst ℝ X Λ) + fderiv ℝ N q) q :=
    ((hS q.1).hasFDerivAt.comp q hasFDerivAt_fst).add (hq.differentiableAt hn').hasFDerivAt
  have hNinl : (fderiv ℝ N 0).comp (ContinuousLinearMap.inl ℝ X Λ) = 0 :=
    ((hN.differentiableAt hn').hasFDerivAt.comp (0 : X) (hasFDerivAt_prodMk_left 0 0)).unique
      ((hasFDerivAt_const 0 0).congr_of_eventuallyEq hN0)
  obtain ⟨U₁, hU₁, Z, hZ, hreg⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl (n := n) (z := (0 : X × Λ))
      (f := fun q : X × Λ ↦ S q.1 + N q) (c := 0) (D := D)
      (T := (fderiv ℝ N 0).comp (ContinuousLinearMap.inr ℝ X Λ))
      (by simpa [hS0, Prod.mk_zero_zero] using hN0.self_of_nhds)
      ((hSn.comp (0 : X × Λ) contDiffAt_fst).add hN)
      ((hf hN).congr_fderiv (by
        ext q
        · simp [hSD, hNinl]
        · simp)) hDF hspan hind
  have hVo : ∀ᶠ q : X × Λ in 𝓝 0, ‖e q.1‖ < δ :=
    ((e.continuous.comp continuous_fst).norm.tendsto' 0 0 (by simp)).eventually_lt_const hδ
  refine ⟨_, inter_mem (inter_mem hU₁ hVo) (hN.eventually (by simp)), Z, hZ, fun x l hxl ↦ ?_⟩
  have hx (z : ℝ × ℝ) : ‖e x z‖ < δ := ((e x).norm_coe_le_norm z).trans_lt hxl.1.2
  refine ⟨fun z ↦ (hx z).trans_le hδr, fun hsol hlZ φ ↦ ?_⟩
  -- A solution of the equation is a zero of the section, hence regular.
  have hzero : S x + N (x, l) = 0 := by
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [Lp.coeFn_add (S x) (N (x, l)), (hSx x hx).1, hsol, hU] with z h₁ h₂ h₃ hzU
    simp only [h₁, Pi.add_apply, h₂, hG0 z hzU, sub_zero, Pi.zero_apply, h₃]
  obtain ⟨h, rfl⟩ := hreg x l hxl.1.1 hzero hlZ φ
  refine ⟨h, ?_⟩
  rw [(hf hxl.2).fderiv]
  filter_upwards [Lp.coeFn_add (S' x h) (fderiv ℝ N (x, l) (h, 0)), (hSx x hx).2 h] with z h₁ h₂
  exact (h₁.trans (by rw [Pi.add_apply, h₂])).symm

/-- **Local parametric transversality for quasilinear first-order equations.** Let the coefficients
`A`, `G` and the variations `gᵢ` be uniformly `C^n` on the ball `B(0, r)` for `z ∈ U`, with
`A(z, 0)` bounded and `G(z, 0) = 0`, so that `ξ = 0` solves the equation with `c = 0`. Let the
linearization `D h = h_s + A(z, 0) h_t + ∂_y G(z, 0) h` be Fredholm of index less than `n`, where
`n ≥ 1`, and let its range together with the classes `dᵢ` of `gᵢ(z, 0)` span `Lᵖ`. Then there are a
neighbourhood `U'` of `(0, 0)` and a nowhere dense set `N` of parameters such that every
`(x, c) ∈ U'` takes values in `B(0, r)`, and if `x` solves

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) + ∑ cᵢ gᵢ(z, ξ) = 0`

almost everywhere and `c ∉ N`, then the linearization of this equation at `x` is onto `Lᵖ`. -/
theorem exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq [FiniteDimensional ℝ V]
    [CompleteSpace X] {ι : Type*} [Fintype ι] {g : ι → ℝ × ℝ → V → V} {D : X →L[ℝ] Lp V p μ}
    {d : ι → Lp V p μ}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hr : 0 < r) (hA : IsUniformlyContDiffOn n U (ball 0 r) A) (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyContDiffOn n U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hg : ∀ i, IsUniformlyContDiffOn n U (ball 0 r) (g i)) (hd : ∀ i, d i =ᵐ[μ] fun z ↦ g i z 0)
    (hD : ∀ h : X, D h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
      A z 0 ((h : Lp (V × V × V) p μ) z).2.2 + fderiv ℝ (G z) 0 ((h : Lp (V × V × V) p μ) z).1)
    (hDF : D.IsFredholm) (hind : D.index.toNat < n)
    (hspan : D.range ⊔ Submodule.span ℝ (range d) = ⊤) :
    ∃ U' ∈ 𝓝 (0 : X × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧ ∀ x c, (x, c) ∈ U' →
      (∀ z, ‖e x z‖ < r) ∧
      ((∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + G z (e x z) +
            ∑ i, c i • g i z (e x z) = 0) →
        c ∉ N → ∀ φ : Lp V p μ, ∃ h : X, ∀ᵐ z ∂μ,
          ((h : Lp (V × V × V) p μ) z).2.1 + A z (e x z) ((h : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (A z) (e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (G z) (e x z) (e h z) + ∑ i, c i • fderiv ℝ (g i z) (e x z) (e h z) =
              φ z) := by
  choose N N' hN hNn hN0 δ hδ hNx using fun i ↦
    exists_variation he hU hr (Nat.ne_zero_of_lt hind) (hg i) (hd i)
  -- The combinations `∑ cᵢ Nᵢ x` depend on the parameter `c ∈ ℝ^ι` as in the general theorem.
  have hNd (x : X) (c : ι → ℝ) : HasFDerivAt (fun q : X × (ι → ℝ) ↦ ∑ i, q.2 i • N i q.1)
      ((∑ i, c i • N' i x).coprod
        (Fintype.linearCombination ℝ fun i ↦ N i x).toContinuousLinearMap) (x, c) := by
    simpa using (HasStrictFDerivAt.add_sum_smul_snd c (hasStrictFDerivAt_const (0 : Lp V p μ) x)
      fun i ↦ hN i x).hasFDerivAt
  obtain ⟨U₁, hU₁, Z, hZ, hreg⟩ :=
    exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_add_eq he hU hr hA hAC hG hG0
      (N := fun q : X × (ι → ℝ) ↦ ∑ i, q.2 i • N i q.1)
      (by
        simpa [Prod.mk_zero_zero] using ContDiffAt.add_sum_smul_snd (0 : ι → ℝ)
          (contDiffAt_const (c := (0 : Lp V p μ))) hNn)
      (by simp) hD hDF hind (by
        rwa [← Prod.mk_zero_zero, (hNd 0 0).fderiv, ContinuousLinearMap.coprod_comp_inr,
          LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination, funext hN0])
  have hVo : ∀ᶠ q : X × (ι → ℝ) in 𝓝 0, ∀ i, ‖e q.1‖ < δ i := eventually_all.2 fun i ↦
    ((e.continuous.comp continuous_fst).norm.tendsto' 0 0 (by simp)).eventually_lt_const (hδ i)
  refine ⟨_, inter_mem hU₁ hVo, Z, hZ, fun x c hxc ↦ ⟨(hreg x c hxc.1).1, fun hsol hcN φ ↦ ?_⟩⟩
  have hx (i : ι) (z : ℝ × ℝ) : ‖e x z‖ < δ i := ((e x).norm_coe_le_norm z).trans_lt (hxc.2 i)
  obtain ⟨h, hh⟩ := (hreg x c hxc.1).2 (by
    filter_upwards [hsol, Lp.coeFn_finsetSum_smul Finset.univ c (N · x),
      ae_all_iff.2 fun i ↦ (hNx i x (hx i)).1] with z h₁ h₂ h₃
    simp only [h₂, h₃, h₁]) hcN φ
  refine ⟨h, ?_⟩
  filter_upwards [hh, Lp.coeFn_finsetSum_smul Finset.univ c (N' · x h),
    ae_all_iff.2 fun i ↦ (hNx i x (hx i)).2 h] with z h₁ h₂ h₃
  rw [← h₁, (hNd x c).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, map_zero, add_zero, sum_apply, smul_apply, h₂, h₃]

end TauCeti
