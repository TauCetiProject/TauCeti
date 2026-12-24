/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Liouville.Floer.NoEscape

/-!
# Compactness of Floer cylinders on Liouville completions

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. The manifold `M` is not compact, so a sequence of Floer cylinders in `M` of bounded energy
could in principle escape to infinity. This file shows that it does not for the cylinders from
which symplectic homology is built: for Hamiltonians linear at infinity, `K = a r + b` on
`{r > R}` with a slope `a` which does not decrease in `s`, and almost complex structures of contact
type on `{r > R}`, a sequence of Floer cylinders `u : ℝ × ℝ → M`, of period one in `t`, whose ends
converge to loops in `{r ≤ R}` and whose energies are bounded has a subsequence converging off
finitely many bubbling points, with limit in `{r ≤ R}`.

By the maximum principle
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`) such
cylinders lie in the sublevel set `{r ≤ R}`. This set is compact
(`TauCeti.IsLiouvilleCompletion.isCompact_setOf_liouvilleRadialCoordinate_le`), so compactness for
Floer cylinders with values in a compact set applies
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_of_ends_of_mapsTo`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

The maximum principle is stated for maps of the complex coordinate `s + i t`, and compactness for
maps of the real coordinates `(s, t)`. The first theorem below is the maximum principle in the real
coordinates, with the Floer equation in the form used for compactness: the perturbed derivative
`du - X_K dt` is complex linear.

As for closed manifolds, sizes in `M` are measured through a `C¹` map `e : M → F` into a normed
space, here injective on `{r ≤ R}`. The convergence is locally uniform. Neither the exclusion of
bubbling by the exactness of `ω` nor the breaking of cylinders as energy escapes along `s → ±∞` is
treated here.

## Main results

The results are in the namespace `TauCeti.IsLiouvilleCompletion`.

* `liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv`: a Floer cylinder
  `ℝ × ℝ → M` of Hamiltonians linear at infinity, with slope nondecreasing in `s`, whose ends
  converge to loops in `{r ≤ R}`, lies in `{r ≤ R}`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_of_ends`: compactness off
  finitely many bubbling points for such cylinders, when the data are independent of `s` near the
  two ends. These are the continuation cylinders from a smaller slope to a larger one.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_cylindrical`: the same when
  the data depend on `t` only. These are the cylinders counted by the Floer differential of a
  Hamiltonian linear at infinity.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer cylinders of Hamiltonians linear at infinity, and continuation maps).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleCompletion

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {R : ℝ}

/-- **No escape for Floer cylinders in real coordinates.** Let `r` be the radial coordinate of a
completion of the Liouville domain `W`, let `R ≥ 1`, and let `K_z` be Hamiltonians with
`K_z = a(z) r + b(z)` on `{r > R}`, for a differentiable slope `a` which at every `t` is
nondecreasing in `s`. Let `J_z` be almost complex structures which on `{r > R}` are of contact type,
`dr ∘ J_z = -α`, and satisfy `ω(v, J_z v) ≥ 0`. Let `u : ℝ × ℝ → M` be a `C²` map of period one in
`t`, with `du - X_K dt` complex linear for `J_z(u)`, that is, `∂ₛu + J_z(u) (∂ₜu - X_{K_z}(u)) = 0`.
If, as `s → -∞` and `s → +∞`, the loops `t ↦ u (s, t)` converge, jointly in `s` and `t ∈ [0, 1]`, to
loops lying in `{r ≤ R}`, then `u` maps the whole cylinder into `{r ≤ R}`.

This is `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends` for
maps of the real coordinates `(s, t)` instead of `s + i t`. -/
theorem liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    {K : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → SmoothAlmostComplexStructure I M} {a b : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → M} {p q : ℝ → M}
    (hK : ∀ z x, R < liouvilleRadialCoordinate Z W x →
      K z x = a z * liouvilleRadialCoordinate Z W x + b z)
    (ha : Differentiable ℝ a) (has : ∀ t, Monotone fun s ↦ a (s, t))
    (hJ : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J z x v) = -α.val x ![v])
    (hJt : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J z x v))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J z).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) K u z).toLinearMap)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℝ × ℝ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- Read the cylinder and its data in the complex coordinate `s + i t`.
  let c : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hc1 : c 1 = stdComplexLineReal := by simp [c, stdComplexLineReal_eq]
  have hcI : c Complex.I = stdComplexLineImag := by simp [c, stdComplexLineImag_eq]
  have hcz (s : ℝ × ℝ) : c (s.1 + s.2 * Complex.I) = s := by ext <;> simp [c]
  have hmf (w : ℂ) (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (u ∘ c) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (c w) (c v) := by
    have hd := ((hu (c w)).mdifferentiableAt (by norm_num)).hasMFDerivAt.comp w c.hasMFDerivAt
    rw [hd.mfderiv]
    -- The composite of the two derivatives is evaluated by definition.
    rfl
  have hF (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (u ∘ c) w (Complex.I : ℂ) =
      J (c w) (u (c w)) (mfderiv 𝓘(ℝ, ℂ) I (u ∘ c) w (1 : ℂ)) +
        ω.hamiltonianVectorField (K (c w)) (u (c w)) := by
    rw [hmf, hmf, hc1, hcI, ← sub_eq_iff_eq_add]
    simpa using (isComplexLinearMap_stdComplexLine_iff _).1 (hfl (c w))
  have hbound := h.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends (u := u ∘ c)
    (J := J ∘ c) (K := K ∘ c) (a := a ∘ c) (b := b ∘ c) hZ hR (fun w ↦ hK (c w))
    (fun w ↦ hJ (c w)) (fun w ↦ hJt (c w)) (fun w ↦ ?_)
    ((h.continuous_liouvilleRadialCoordinate hZ).comp (hu.continuous.comp c.continuous))
    (fun w _ ↦ (hu.comp c.contMDiff) w) (fun w _ ↦ hF w)
    (fun w _ ↦ (ha _).comp w c.differentiableAt) (fun w _ ↦ ?_) hp hq
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (z.1 + z.2 * Complex.I)
  · simpa only [comp_apply, hcz] using hbound
  · simpa [c] using hper w.re w.im
  · have hd : HasDerivAt (fun s ↦ a (s, w.im)) (fderiv ℝ (a ∘ c) w 1) w.re := by
      rw [fderiv_comp w (ha _) c.differentiableAt, c.fderiv, ContinuousLinearMap.comp_apply, hc1,
        stdComplexLineReal_eq]
      exact (ha (c w)).hasFDerivAt.comp_hasDerivAt w.re
        ((hasDerivAt_id w.re).prodMk (hasDerivAt_const w.re w.im))
    exact hd.deriv ▸ (has w.im).deriv_nonneg
  · simpa only [comp_apply, hcz] using hup t ht
  · simpa only [comp_apply, hcz] using huq t ht

/-- **Floer cylinders of Hamiltonians linear at infinity on a Liouville completion converge off
finitely many bubbling points.** Let `r` be the radial coordinate of a completion of the Liouville
domain `W`, and let `R ≥ 1`. Let `K_z` be `C³` Hamiltonians with `K_z = a(z) r + b(z)` on `{r > R}`,
for a differentiable slope `a` which at every `t` is nondecreasing in `s`. Let `J_z` be almost
complex structures tamed by `ω`, `C²` in the charts of `M`, and of contact type on `{r > R}`,
`dr ∘ J_z = -α`. Let `K` and `J` be of period one in `t`, and independent of `s` for `s ≤ s₀` and
for `s ≥ s₁`. Let `e : M → F` be a `C¹` map into a normed space, injective on `{r ≤ R}`.

There is a threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be `C³` solutions of
the Floer equation `∂ₛu + J_z(u) (∂ₜu - X_{K_z}(u)) = 0` of period one in `t`, whose ends converge
to loops in `{r ≤ R}`, with integrable Floer energy density over the strip `ℝ × [0, 1)` and Floer
energy over it at most `E₀`. Then there are a subsequence `φ`, a finite set `S` in the strip with
`#S * δ ≤ E₀`, and a map `v` of period one in `t`, continuous and with values in `{r ≤ R}` off the
translates `S + (0, n)` of `S`, such that along `φ` every disc about a point of `S` eventually
carries Floer energy at least `δ`, the energy densities are uniformly bounded on every compact set
disjoint from the translates of `S`, and the solutions converge to `v` off the translates of `S`,
locally uniformly after applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_of_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    {K : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → SmoothAlmostComplexStructure I M} {a b : ℝ × ℝ → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
    (hKlin : ∀ z x, R < liouvilleRadialCoordinate Z W x →
      K z x = a z * liouvilleRadialCoordinate Z W x + b z)
    (ha : Differentiable ℝ a) (has : ∀ t, Monotone fun s ↦ a (s, t))
    (hJ : ∀ β, ContDiffOn ℝ 2
      (Floer.almostComplexInChartAt I β fun z ↦ (J z).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ z, ω.Tames (J z))
    (hJc : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J z x v) = -α.val x ![v])
    (hKper : ∀ s t, K (s, t + 1) = K (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    {s₀ s₁ : ℝ} (hK₀ : ∀ s t, s ≤ s₀ → K (s, t) = K (s₀, t))
    (hJ₀ : ∀ s t, s ≤ s₀ → J (s, t) = J (s₀, t)) (hK₁ : ∀ s t, s₁ ≤ s → K (s, t) = K (s₁, t))
    (hJ₁ : ∀ s t, s₁ ≤ s → J (s, t) = J (s₁, t)) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : InjOn e {x | liouvilleRadialCoordinate Z W x ≤ R}) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃p q : ℕ → ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J z).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) K (u k) z).toLinearMap) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p k t) ≤ R) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q k t) ≤ R) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u k) (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p k t))) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u k) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) K (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) K (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (S : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (S : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ S.card * δ ≤ E₀ ∧
        (∀ z ∈ S, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) K (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity (fun _ _ ↦ 0) K (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S} ∧
        MapsTo v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S}
          {x | liouvilleRadialCoordinate Z W x ≤ R} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hω := h.isNondegenerate
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_of_ends_of_mapsTo
      (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) (Ks := fun _ _ ↦ 0)
      contMDiff_const hK hJ (fun z x _ ↦ hω.tames_iff.1 (hJt z) x) (fun _ _ ↦ rfl) hKper
      (fun s t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJper s t))
      (fun _ _ _ ↦ rfl) hK₀
      (fun s t hs ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJ₀ s t hs))
      (fun _ _ _ ↦ rfl) hK₁
      (fun s t hs ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJ₁ s t hs))
      he he_inj
  refine ⟨δ, hδ, fun u p q E₀ hu hper hfl hp hq hup huq hint hE ↦
    hconv (fun k z ↦ ?_) hu hper hfl hint hE⟩
  -- By the maximum principle the cylinders lie in the compact set `{r ≤ R}`.
  exact h.liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv hZ hR hKlin ha has
    hJc (fun z x _ ↦ (hJt z).eval₂_nonneg x) ((hu k).of_le (by norm_num)) (hper k) (hfl k)
    (hp k) (hq k) (hup k) (huq k) z

/-- **Floer trajectories of a Hamiltonian linear at infinity on a Liouville completion converge off
finitely many bubbling points.** This is
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_of_ends` for data independent
of `s`: a `C³` Hamiltonian `G_t` of period one in `t` with `G_t = a r + b(t)` on `{r > R}` for a
constant slope `a`, and almost complex structures `J_t` of period one in `t`, tamed by `ω`, `C²` in
the charts of `M`, and of contact type on `{r > R}`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_cylindrical
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    {G : ℝ → M → ℝ} {J : ℝ → SmoothAlmostComplexStructure I M} {a : ℝ} {b : ℝ → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hGper : Periodic G 1)
    (hGlin : ∀ t x, R < liouvilleRadialCoordinate Z W x →
      G t x = a * liouvilleRadialCoordinate Z W x + b t)
    (hJ : ∀ β, ContDiffOn ℝ 2
      (Floer.almostComplexInChartAt I β fun t ↦ (J t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (hJper : Periodic J 1) (hJt : ∀ t, ω.Tames (J t))
    (hJc : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J t x v) = -α.val x ![v])
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : InjOn e {x | liouvilleRadialCoordinate Z W x ≤ R}) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃p q : ℕ → ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J z.2).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ G z.2) (u k) z).toLinearMap) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p k t) ≤ R) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q k t) ≤ R) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u k) (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p k t))) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u k) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ G z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ G z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (S : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (S : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ S.card * δ ≤ E₀ ∧
        (∀ z ∈ S, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ G z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ G z.2) (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S} ∧
        MapsTo v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S}
          {x | liouvilleRadialCoordinate Z W x ≤ R} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ S},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
  h.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_translates_of_ends hZ hR
    (K := fun z ↦ G z.2) (J := fun z ↦ J z.2) (a := fun _ ↦ a) (b := fun z ↦ b z.2)
    (hG.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun z ↦ hGlin z.2) (differentiable_const a) (fun _ ↦ monotone_const)
    (fun β ↦ (h.isNondegenerate
      |>.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
        (n := 2) hG hJ β).1)
    (fun z ↦ hJt z.2) (fun z ↦ hJc z.2) (fun _ t ↦ hGper t) (fun _ t ↦ hJper t)
    (s₀ := 0) (s₁ := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) he he_inj

end IsLiouvilleCompletion

end TauCeti
