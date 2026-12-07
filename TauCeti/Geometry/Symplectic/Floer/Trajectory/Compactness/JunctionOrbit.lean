/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Convergence
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
import TauCeti.Algebra.Order.ToIntervalMod

/-!
# The levels of a broken Floer trajectory in a weakly exact manifold meet at orbits

Let `ω` be a nondegenerate weakly exact two-form on a closed manifold `M`, `H` a Hamiltonian of
period one in time all of whose one-periodic orbits are nondegenerate, and `u_k` Floer cylinders
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` between two end loops `x₀` and `x₁`. Floer compactness up
to breaking
(`IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`, in the
namespace `TauCeti.SmoothTwoForm`) gives, along a subsequence, levels `g_0, …, g_ℓ`, each a
nonstationary Floer cylinder, joined at loops `y_0, …, y_(ℓ+1)` of the space `F` into which `M` is
embedded by `e`: the loops `e ∘ g_j(s, ·)` converge uniformly on `[0, 1]` to `y_j` as `s → -∞` and
to `y_(j+1)` as `s → ∞`.

This file shows that the junctions are one-periodic orbits of `H`: there are orbits
`x₀ = z_0, z_1, …, z_(ℓ+1) = x₁` such that each level `g_j` runs from `z_j` to `z_(j+1)`, its loops
converging to them pointwise in `M` and uniformly in time after `e`
(`IsNondegenerate.exists_subseq_forall_mem_periodicSolutions_of_isWeaklyExact`,
in the namespace `TauCeti.SmoothTwoForm`). In particular the end loops `x₀` and `x₁`, when they
have period one, are orbits. So the limit is a broken trajectory in the sense in which Floer
cylinders are counted: a chain of Floer trajectories between one-periodic orbits.

**Proof.** Each level is a `C²` Floer cylinder of finite energy, so its loops converge at each end
to a one-periodic orbit
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` and
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates`, with no bubbling
points). On `[0, 1]` these limits after `e` are the junction loops, by uniqueness of limits. Two
one-periodic orbits whose images under the injective map `e` agree on `[0, 1]` are equal, since
both have period one (`Function.Periodic.eq_of_eqOn_Ico`). Hence the orbit at the positive end of
`g_j` is the orbit at the negative end of `g_(j+1)`, and the first and last orbits are `x₀` and
`x₁`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_subseq_forall_mem_periodicSolutions_of_isWeaklyExact`:
  a sequence of Floer cylinders between end loops of period one in a closed weakly exact manifold
  has a subsequence converging to a chain of Floer trajectories joined at one-periodic orbits.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, §3.1, on compactness up to breaking.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [T2Space M] in
/-- **The two end orbits of a level.** Let `g` be a `C²` Floer cylinder of period one in `t` with
integrable energy density, in a closed manifold all of whose one-periodic orbits are
nondegenerate. If the loops `e ∘ g(s, ·)` converge uniformly on `[0, 1]` to `y₋` as `s → -∞` and to
`y₊` as `s → ∞`, then there are one-periodic orbits `x₋` and `x₊` with `e ∘ x± = y±` on `[0, 1]`,
to which the loops of `g` converge, pointwise in `M` and uniformly in time after `e`. -/
private theorem exists_mem_periodicSolutions_of_tendstoUniformlyOn [CompactSpace M]
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) {ym yp : ℝ → F}
    (hym : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) ym atBot (Icc 0 1))
    (hyp : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) yp atTop (Icc 0 1)) :
    (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      EqOn (e ∘ x) ym (Icc 0 1) ∧ TendstoUniformly (fun s t ↦ e (g (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ g (s, t)) atBot (𝓝 (x t))) ∧
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      EqOn (e ∘ x) yp (Icc 0 1) ∧ TendstoUniformly (fun s t ↦ e (g (s, t))) (e ∘ x) atTop ∧
        ∀ t, Tendsto (fun s ↦ g (s, t)) atTop (𝓝 (x t)) := by
  -- The results on limit orbits allow a finite set of bubbling points; here it is empty.
  have hset : {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))} = univ := by simp
  have hgC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 g
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))} :=
    hset ▸ (hg.of_le (by norm_num)).contMDiffOn
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α).1
  obtain ⟨xm, hxm, hum, hpm⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper hJ' he he_inj hde hc hJc hnd hgC hgper
      (fun y _ ↦ hgfl y) hgint
  obtain ⟨xp, hxp, hup, hpp⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper hJ' he he_inj hde hc hJc hnd hgC hgper
      (fun y _ ↦ hgfl y) hgint
  -- Uniform limits on `[0, 1]` are unique.
  exact ⟨⟨xm, hxm, fun t ht ↦ tendsto_nhds_unique (hum.tendsto_at t) (hym.tendsto_at ht), hum,
    hpm⟩, xp, hxp, fun t ht ↦ tendsto_nhds_unique (hup.tendsto_at t) (hyp.tendsto_at ht), hup, hpp⟩

/-- **Floer compactness up to breaking in a closed weakly exact manifold, with orbits at the
junctions.** Let `ω` be a nondegenerate weakly exact two-form on a closed manifold `M`, `H` a
smooth Hamiltonian of period one in time all of whose one-periodic orbits are nondegenerate, and
`J_t` almost complex structures of period one in time, tamed by `ω`, each a smooth almost complex
structure on `M` and smooth in `t` in the charts of `M`. Let `e : M → F` be an injective immersion
into a finite-dimensional normed space for which `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`, such as a
Whitney embedding. Let `u_k` be smooth Floer cylinders of period one in `t`, with integrable energy
density over the strip `ℝ × [0, 1)` and one loop with a cap, whose actions tend to `a₀` as
`s → -∞` and to `a₁ < a₀` as `s → ∞`, and whose loops converge uniformly on `[0, 1]` after `e` to
loops `x₀` as `s → -∞` and `x₁` as `s → ∞` of period one.

Then there are a subsequence `u (φ n)`, a number `ℓ + 1` of levels `g j`, shifts `τ j n` and
one-periodic orbits `x₀ = z 0, z 1, …, z (ℓ + 1) = x₁` of `H` such that:

* the translates `(s, t) ↦ u (φ n) (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in every extended chart, and `τ (j + 1) n - τ j n → ∞`;
* each `g j` is a nonstationary `C²` Floer cylinder of period one in `t` with integrable energy
  density;
* the loops `g j (s, ·)` converge to `z j` as `s → -∞` and to `z (j + 1)` as `s → ∞`, pointwise in
  `M` and uniformly in time after `e`. -/
theorem exists_subseq_forall_mem_periodicSolutions_of_isWeaklyExact
    [CompactSpace M] (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ a₁ : ℝ} (ha : a₁ < a₀)
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {x₀ x₁ : ℝ → M} (hx₀per : Periodic x₀ 1) (hx₁per : Periodic x₁ 1)
    (hx₀ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1))
    (hx₁ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ z : Fin (ℓ + 2) → ℝ → M,
      z 0 = x₀ ∧ z (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, z i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun w ↦ u (φ n) (w + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ w, Tendsto (fun n ↦ u (φ n) (w + (τ j n, 0))) atTop (𝓝 (g j w))) ∧
        ∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n) (w + (τ j n, 0))))
          (fderiv ℝ (extChartAt I α ∘ g j)) atTop (g j ⁻¹' (extChartAt I α).source)) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        (∀ w, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J w.2 (g j w))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) w).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j))
          (univ ×ˢ Ico 0 1) ∧
        ∃ s t, g j (s, t) ≠ g j (0, t)) ∧
      ∀ j, (TendstoUniformly (fun s t ↦ e (g j (s, t))) (e ∘ z j.castSucc) atBot ∧
          ∀ t, Tendsto (fun s ↦ g j (s, t)) atBot (𝓝 (z j.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (g j (s, t))) (e ∘ z j.succ) atTop ∧
          ∀ t, Tendsto (fun s ↦ g j (s, t)) atTop (𝓝 (z j.succ t)) := by
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hconv, hdiv, hlev, hends, -⟩ :=
    hω.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact hωe hH hHper hnd hJ
      hJper hJt hJ₀ he he_inj hde hc hJc hu hper hfl hint hcap ha hu₀ hu₁ hx₀ hx₁
  -- Each level runs between two orbits, whose images under `e` are the junction loops on `[0, 1]`.
  have horb (j : Fin (ℓ + 1)) := exists_mem_periodicSolutions_of_tendstoUniformlyOn hω hH hHper
    hnd hJ he he_inj hde hc hJc (hlev j).1 (hlev j).2.1 (hlev j).2.2.1 (hlev j).2.2.2.1
    (hends j).1 (hends j).2
  -- So every junction loop is the image of an orbit on `[0, 1]`: the start of the level beginning
  -- there, and for the last one the end of the last level.
  have hjun (i : Fin (ℓ + 2)) : ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      EqOn (e ∘ x) (y i) (Icc 0 1) := by
    induction i using Fin.lastCases with
    | last => obtain ⟨x, hx, hxy, -⟩ := (horb (Fin.last ℓ)).2; exact ⟨x, hx, hxy⟩
    | cast j => obtain ⟨x, hx, hxy, -⟩ := (horb j).1; exact ⟨x, hx, hxy⟩
  choose z hz hzy using hjun
  -- A loop of period one is determined by its image under `e` on `[0, 1]`.
  have heq {x x' : ℝ → M} (hx : Periodic x 1) (hx' : Periodic x' 1)
      (h : EqOn (e ∘ x) (e ∘ x') (Icc 0 1)) : x = x' :=
    hx.eq_of_eqOn_Ico hx' one_pos 0 fun t ht ↦
      he_inj (h (Ico_subset_Icc_self (by rwa [zero_add] at ht)))
  have hper {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
      Periodic x 1 :=
    (mem_periodicSolutions.1 hx).2
  have hz_eq {i : Fin (ℓ + 2)} {x : ℝ → M}
      (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      (hxy : EqOn (e ∘ x) (y i) (Icc 0 1)) : x = z i :=
    heq (hper hx) (hper (hz i)) fun t ht ↦ (hxy ht).trans (hzy i ht).symm
  refine ⟨φ, hφ, ℓ, τ, g, z,
    heq (hper (hz 0)) hx₀per fun t ht ↦ (hzy 0 ht).trans (congrFun hy0 t),
    heq (hper (hz _)) hx₁per fun t ht ↦ (hzy _ ht).trans (congrFun hyl t), hz, hconv, hdiv,
    hlev, fun j ↦ ?_⟩
  obtain ⟨⟨xm, hxm, hxym, hum, hpm⟩, xp, hxp, hxyp, hup, hpp⟩ := horb j
  obtain rfl := hz_eq hxm hxym
  obtain rfl := hz_eq hxp hxyp
  exact ⟨⟨hum, hpm⟩, hup, hpp⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
