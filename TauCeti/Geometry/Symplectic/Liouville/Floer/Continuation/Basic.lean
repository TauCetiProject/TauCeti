/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ModuliSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
public import TauCeti.Geometry.Symplectic.Liouville.Floer.NoEscape
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact

/-!
# Breaking of continuation cylinders on Liouville completions

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. Symplectic homology is the direct limit of the Floer homologies of Hamiltonians linear at
infinity, `H = c r + const` on `{r > R}`, as the slope `c` grows. The maps of this direct system
count continuation cylinders: solutions of the Floer equation for a homotopy `G(s, t)` from `H₀` to
`H₁`, of slope `c(s, t)` nondecreasing in `s`.

This file proves the compactness theorem behind these maps. If the one-periodic orbits of `H₀` and
of `H₁` in `{r ≤ R}` are nondegenerate, a sequence of continuation cylinders between two loops in
`{r ≤ R}` has a subsequence converging to a broken trajectory: a chain of Floer cylinders of `H₀`,
one continuation cylinder, and a chain of Floer cylinders of `H₁`
(`TauCeti.IsLiouvilleCompletion.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_ends`).

Since the slope does not decrease along the homotopy, the maximum principle
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_isContinuationCylinder`) keeps the
cylinders in `{r ≤ R}`, which is compact
(`TauCeti.IsLiouvilleCompletion.isCompact_setOf_liouvilleRadialCoordinate_le`). So the breaking
theorem for continuation cylinders in a compact subset of an exact manifold
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact`) applies.

No transversality is assumed, and nothing is said about gluing. For data independent of `s` see
`TauCeti.Geometry.Symplectic.Liouville.Floer.Breaking`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (continuation maps for Hamiltonians linear at infinity).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3 (continuation maps, compactness up to breaking).
-/

public section

open Filter Function MeasureTheory Set
open scoped Manifold Topology

namespace TauCeti.IsLiouvilleCompletion

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [UniformSpace F]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {R : ℝ} {G : ℝ × ℝ → M → ℝ} {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → SmoothAlmostComplexStructure I M}
  {J₀ J₁ : ℝ → SmoothAlmostComplexStructure I M} {c d : ℝ × ℝ → ℝ} {a b : ℝ} {e : M → F}

/-- **Continuation cylinders do not escape to infinity.** Let `r` be the radial coordinate of a
completion of the Liouville domain `W`, and let `R ≥ 1`. Let `G` be a smooth homotopy of
Hamiltonians with `G_z = c(z) r + d(z)` on `{r > R}`, for a differentiable slope `c` nondecreasing
in `s`, and let `J_z` be a smooth homotopy of almost complex structures of contact type on
`{r > R}`, with `ω(v, J_z v) ≥ 0` there. Then every continuation cylinder between two loops in
`{r ≤ R}` has values in `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_isContinuationCylinder
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hGlin : ∀ z x, R < liouvilleRadialCoordinate Z W x →
      G z x = c z * liouvilleRadialCoordinate Z W x + d z)
    (hc : Differentiable ℝ c) (hcs : ∀ t, Monotone fun s ↦ c (s, t))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun z ↦ (J z).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (htame : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J z x v))
    (hJc : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J z x v) = -α.val x ![v])
    {x₀ x₁ : ℝ → M}
    (hx₀R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₀ t) ≤ R)
    (hx₁R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₁ t) ≤ R) {u : ℝ × ℝ → M}
    (hu : SmoothTwoForm.IsContinuationCylinder ω G (fun z ↦ (J z).almostComplexStructureAt) x₀ x₁ u)
    (z : ℝ × ℝ) : liouvilleRadialCoordinate Z W (u z) ≤ R :=
  h.liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv hZ hR hGlin hc hcs hJc htame
    ((hu.contMDiff h.isNondegenerate hG hJ).of_le (by simp)) hu.apply_add_one
    hu.isComplexLinearMap hx₀R hx₁R
    (fun t _ ↦ (hu.tendsto_atBot t).mono_left (prod_mono_right _ nhdsWithin_le_nhds))
    (fun t _ ↦ (hu.tendsto_atTop t).mono_left (prod_mono_right _ nhdsWithin_le_nhds)) z

/-- **Continuation cylinders on a Liouville completion converge to broken trajectories.** Let `M` be
a completion of the Liouville domain `W` for the form `ω` with primitive `α`, let `Z` be its
Liouville vector field, `ι_Z ω = α`, with radial coordinate `r`, and let `R ≥ 1`. Let `G(s, t)` be a
smooth homotopy of time-dependent Hamiltonians, equal to `H₀` for `s ≤ a` and to `H₁` for `s ≥ b`,
with `G_z = c(z) r + d(z)` on `{r > R}` for a differentiable slope `c` nondecreasing in `s`. Let the
one-periodic orbits of `H₀` and of `H₁` in `{r ≤ R}` be nondegenerate. Let `J(s, t)` be a smooth
family of almost complex structures tamed by `ω` and of contact type on `{r > R}`,
`dr ∘ J = -α`, equal to `J₀` for `s ≤ a` and to `J₁` for `s ≥ b`. Let `e : M → F` be a continuous
map into a uniform space.

Let `u_k : ℝ × ℝ → M` be `C¹` solutions of the Floer equation
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`, of period one in `t`, whose loops converge, locally
uniformly in `t`, to two fixed loops `x₀` and `x₁` in `{r ≤ R}`: for every `t`, `u_k (s, t')` tends
to `x₀ t` as `s → -∞` and `t' → t` jointly, and to `x₁ t` as `s → ∞` and `t' → t` jointly. Then
there are a subsequence `φ`, a number `ℓ`, a distinguished level `j₀ ≤ ℓ`, shifts `τ 0, …, τ ℓ`,
maps `g 0, …, g ℓ` and loops `x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` in `{r ≤ R}`, such that:

* `y 0, …, y j₀` are one-periodic orbits of `H₀`, and `y (j₀ + 1), …, y (ℓ + 1)` of `H₁`;
* the translates `(s, t) ↦ u_{φ n} (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in the charts at points of `{r ≤ R}`; the shift `τ j₀` is `0`, and
  `τ (j + 1) n - τ j n → ∞`;
* each `g j` is smooth, of period one in `t` and with values in `{r ≤ R}`, and its loops converge,
  in the same joint sense, to `y j` as `s → -∞` and to `y (j + 1)` as `s → ∞`;
* for `j < j₀` the map `g j` is a Floer cylinder of `(H₀, J₀)`, along which the action
  `A_{H₀}(x) = -∫_x α - ∫₀¹ H₀(t, x(t)) dt` drops strictly, by the energy of `g j`; similarly for
  `j > j₀` and `(H₁, J₁)`;
* the map `g j₀` is a continuation cylinder of `(G, J)`, of energy
  `A_{H₀}(y j₀) - A_{H₁}(y (j₀ + 1)) - ∫ ∂ₛG`, for the integral over `[a, b] × [0, 1]` along `g j₀`.

The loops `x₀` and `x₁` may agree, and no bound on the energies of the `u_k` is assumed. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hGlin : ∀ z x, R < liouvilleRadialCoordinate Z W x →
      G z x = c z * liouvilleRadialCoordinate Z W x + d z)
    (hc : Differentiable ℝ c) (hcs : ∀ t, Monotone fun s ↦ c (s, t))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1) (x 0))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun z ↦ (J z).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (hJ₀ : ∀ s ≤ a, ∀ t, J (s, t) = J₀ t) (hJ₁ : ∀ s ≥ b, ∀ t, J (s, t) = J₁ t)
    (hJt : ∀ z, ω.Tames (J z))
    (hJc : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J z x v) = -α.val x ![v])
    (he : Continuous e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J z).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) G (u k) z).toLinearMap)
    {x₀ x₁ : ℝ → M}
    (hx₀R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₀ t) ≤ R)
    (hx₁R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₁ t) ≤ R)
    (hx₀ : ∀ k t, Tendsto (u k) (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (u k) (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ j₀ : Fin (ℓ + 1), ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧ (∀ i t, liouvilleRadialCoordinate Z W (y i t) ≤ R) ∧
      (∀ i ≤ j₀.castSucc, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1) ∧
      (∀ i > j₀.castSucc, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ x, liouvilleRadialCoordinate Z W x ≤ R → TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I x ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I x ∘ g j)) atTop (g j ⁻¹' (extChartAt I x).source)) ∧
      (∀ n, τ j₀ n = 0) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        ∀ z, liouvilleRadialCoordinate Z W (g j z) ≤ R) ∧
      (∀ j t, Tendsto (g j) (atBot ×ˢ 𝓝 t) (𝓝 (y j.castSucc t)) ∧
        Tendsto (g j) (atTop ×ˢ 𝓝 t) (𝓝 (y j.succ t))) ∧
      (∀ j < j₀, (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((J₀ z.2).almostComplexStructureAt (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (g j) z).toLinearMap) ∧
        -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₀ t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₀ t (y j.succ t)))) ∧
      ((∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((J z).almostComplexStructureAt (g j₀ z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) G (g j₀) z).toLinearMap) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G (g j₀) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j₀.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j₀.castSucc t)) -
              (-pathIntegral α.val (y j₀.succ) 0 1 - ∫ t in 0..1, H₁ t (y j₀.succ t)) -
              ∫ z in Icc a b ×ˢ Icc 0 1,
                fderiv ℝ (fun w ↦ G w (g j₀ z)) z stdComplexLineReal)) ∧
      ∀ j > j₀, (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((J₁ z.2).almostComplexStructureAt (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (g j) z).toLinearMap) ∧
        -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₁ t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₁ t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₁ t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₁ t (y j.succ t))) := by
  have hω := h.isNondegenerate
  -- By the maximum principle the cylinders lie in the compact set `{r ≤ R}`.
  have huR (k : ℕ) : ∀ z, liouvilleRadialCoordinate Z W (u k z) ≤ R :=
    h.liouvilleRadialCoordinate_le_of_isContinuationCylinder hZ hR hG hGlin hc hcs hJ
      (fun z x _ ↦ (hJt z).eval₂_nonneg x) hJc hx₀R hx₁R ⟨hu k, hper k, hfl k, hx₀ k, hx₁ k⟩
  -- The Hamiltonians of the ends are smooth.
  have hslice (s : ℝ) {K : ℝ → M → ℝ} (hK : ∀ t, G (s, t) = K t) :
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry K) := by
    rw [← funext hK]
    exact hG.comp (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  exact hω.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_ends_of_mextDeriv_eq
    h.mextDeriv_eq (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) hG hG₀ hG₁
    (hω.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
      (K := {x | liouvilleRadialCoordinate Z W x ≤ R})
      ((hslice a (hG₀ a le_rfl)).of_le (by simp)) hnd₀)
    (hω.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
      (K := {x | liouvilleRadialCoordinate Z W x ≤ R})
      ((hslice b (hG₁ b le_rfl)).of_le (by simp)) hnd₁)
    hJ (J₀ := fun t ↦ (J₀ t).almostComplexStructureAt)
    (J₁ := fun t ↦ (J₁ t).almostComplexStructureAt) (fun s hs t ↦ by rw [hJ₀ s hs])
    (fun s hs t ↦ by rw [hJ₁ s hs]) (fun z ↦ hω.tames_iff.1 (hJt z)) he hu hper huR hfl
    (fun k t ↦ (hx₀ k t).comp (tendsto_id.prodMk tendsto_const_nhds))
    fun k t ↦ (hx₁ k t).comp (tendsto_id.prodMk tendsto_const_nhds)

end TauCeti.IsLiouvilleCompletion
