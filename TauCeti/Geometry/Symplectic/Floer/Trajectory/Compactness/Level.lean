/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.WeaklyExact
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Convergence
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops

/-!
# Levels of Floer cylinders at regular action values in a weakly exact manifold

Let `ω` be a two-form on a compact boundaryless manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold, and let `H` be a Hamiltonian of period one in time. The action
of a contractible loop `γ` is `A_H(γ) = ∫ w^* ω - ∫₀¹ H(t, γ(t)) dt` for any cap `w` of `γ`
(`TauCeti.contractibleLoopAction`), and along a Floer cylinder it decreases by the energy
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`).

A sequence of Floer cylinders of bounded energy can break: its energy may split into pieces that
drift apart in `s`, and the limit is a broken trajectory, a chain of nonstationary Floer cylinders,
its *levels*, joined at periodic orbits. In a weakly exact manifold no sphere bubbles off, and
bounded-energy Floer cylinders converge in `C¹` on compact sets, along a subsequence, to a Floer
cylinder (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`), but that limit
may be stationary, the cylinder over a periodic orbit at which the energy has escaped. Call `a` a
*regular action value* if it is not the action of any contractible one-periodic orbit of `H`.
This file shows that normalizing the cylinders at a regular action value selects a level: a limit of
Floer cylinders whose loops at `s = 0` have actions tending to a regular action value is not
stationary (`TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`).
The hypotheses on the convergence are the conclusions of the compactness theorem: the cylinders
converge locally uniformly after an injective continuous map `e : M → F`, such as a Whitney
embedding, and their derivatives converge locally uniformly in every extended chart. Applied to the
translates `(s, t) ↦ u_k(s + σ_k, t)` of Floer cylinders `u_k` by shifts `σ_k` at which the action
of the loop is the regular value, this gives a nonstationary level of the sequence.

* **A stationary Floer cylinder lies over a periodic orbit.** If a differentiable Floer cylinder
  `g` of period one in `t` does not depend on `s`, then `t ↦ g(0, t)` is a one-periodic orbit of
  `X_H` (`TauCeti.SmoothTwoForm.mem_periodicSolutions_of_forall_apply_eq`): `∂ₛ g = 0`, so the
  Floer equation `∂ₛ g + J (∂ₜ g - X_H(g)) = 0` gives `∂ₜ g = X_H(g)`.
* **The loops converge in `C¹`.** The hypotheses give the convergence of the points `u_k(0, t)`
  with the velocities `∂ₜ u_k(0, t)` in the tangent bundle, jointly as `k → ∞` and `t → t₀`
  (`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly`). This is the
  convergence along which the actions of loops converge
  (`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`) and their caps pass to the limit
  (`TauCeti.exists_isCap_of_tendsto`).
* **The level is not stationary.** If the limit `g` were stationary, the loop `x = g(0, ·)` would be
  a one-periodic orbit with a cap, and the actions of the loops at `s = 0` would tend to its action,
  which is not regular.

The vector-space version, with the action of a symplectic vector space and Lipschitz bounds in
place of the compactness theorem, is
`TauCeti.SymplecticForm.exists_apply_ne_apply_zero_of_tendstoLocallyUniformly`.

**Selecting a level.** The criterion is then combined with the compactness theorem. For smooth
Floer cylinders `u_k` of energy at most `E₀` and shifts `σ_k` at which the loops have caps and
actions tending to a regular action value `a`, a subsequence of the translates
`(s, t) ↦ u_k(s + σ_k, t)` converges in `C¹` on compact sets to a nonstationary `C²` Floer cylinder
`v` of energy at most `E₀` whose loop at `s = 0` has a cap and action `a` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`). The translates
satisfy the hypotheses of the compactness theorem, the `C¹` limit is `C²` by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), and the loops at
`s = 0` converge in `C¹` to the loop of `v`, which therefore has a cap and the limit action. The
shifts exist whenever `b` lies between the actions of two loops of each `u_k`, for instance for
cylinders running from an orbit of action above `b` to an orbit of action below `b`: the action of
the loops is differentiable along a cylinder
(`TauCeti.SmoothTwoForm.IsNondegenerate.differentiable_contractibleLoopAction`), so it takes the
value `b` (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_contractibleLoopAction_eq_subseq_tendstoLocallyUniformly_comp_add`). The
assembly of the levels at all regular action values into a broken trajectory on a manifold is not
treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly`: the loop of a
  limit of capped cylinders has a cap and the limit action.
* `exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`: a limit of Floer cylinders at a
  regular action value is not stationary.
* `IsNondegenerate.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`:
  Floer cylinders normalized at a regular action value have translates converging to a level.
* `IsNondegenerate.exists_contractibleLoopAction_eq_subseq_tendstoLocallyUniformly_comp_add`: a
  regular action value between the actions of two loops of each cylinder normalizes the cylinders
  and selects a level.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories of symplectically aspherical
  manifolds.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of Floer trajectories to broken trajectories.
-/

public section

open Filter Function Set Topology
open scoped Manifold Uniformity

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [UniformSpace F] [T2Space F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {g : ℝ × ℝ → M}

/-- **The loop of a limit of capped cylinders has a cap and the limit action.** Let `ω` be a
weakly exact two-form on a compact manifold `M` and `H` a continuous Hamiltonian. Let `u_k` be
`C²` maps of period one in `t` whose loops `t ↦ u_k(0, t)` have caps, converging to a `C²` map `g`
of period one in `t` as in the compactness theorem: locally uniformly after an injective continuous
map `e` of `M` into a Hausdorff uniform space, with their derivatives converging locally uniformly
in every extended chart. Then the loop `t ↦ g(0, t)` has a cap, and the actions `A_H(u_k(0, ·))`
tend to its action: the loops converge in `C¹`
(`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly`), along which caps pass
to the limit (`TauCeti.exists_isCap_of_tendsto`) and actions converge
(`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`). -/
theorem exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    [CompactSpace M] (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k)) (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (0, t)) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ u k) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) :
    (∃ w, IsCap I w fun t ↦ g (0, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (0, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (0, t))) := by
  have hloop : ∀ {P : ℝ × ℝ → M}, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 P →
      ContMDiff 𝓘(ℝ) I 2 fun t ↦ P (0, t) :=
    fun hP ↦ hP.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hγ : ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ) I 2 (fun t ↦ u k (0, t)) ∧
      Periodic (fun t ↦ u k (0, t)) 1 :=
    .of_forall fun k ↦ ⟨hloop (hu k), fun t ↦ hper k 0 t⟩
  -- The loops at `s = 0` converge in `C¹` to the loop `x = g(0, ·)`.
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℕ × ℝ ↦
      (⟨u p.1 (0, p.2), Manifold.curveVelocity I (fun τ ↦ u p.1 (0, τ)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨g (0, t), Manifold.curveVelocity I (fun τ ↦ g (0, τ)) t⟩) :=
    fun t _ ↦ (tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly he he_inj
      (fun k ↦ (hu k).mdifferentiable two_ne_zero) (hg.of_le one_le_two) hconv hd 0 t).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds)
  obtain ⟨w, hw⟩ := exists_isCap_of_tendsto (hloop hg) (fun t ↦ hgper 0 t) hγ hlim
    (.of_forall hcap)
  exact ⟨⟨w, hw⟩, hωe.tendsto_contractibleLoopAction_of_isCap (ω.isSmoothForm.of_le (by simp)) hH
    hw hγ hlim⟩

/-- **A limit of Floer cylinders at a regular action value is not stationary.** Let `ω` be a
weakly exact two-form on a compact boundaryless manifold `M` and `H` a continuous Hamiltonian. Let
`u_k` be `C²` maps of period one in `t` whose loops `t ↦ u_k(0, t)` have caps, and whose actions
`A_H(u_k(0, ·))` tend to a value `a` that is not the action of any one-periodic orbit of `X_H`
with a cap. Let the `u_k` converge to a `C²` Floer cylinder `g` of period one in `t` (for smooth
data the `C¹` limit of the compactness theorem is smooth by elliptic regularity,
`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), as in that theorem:
locally uniformly after an injective continuous map `e` of `M` into a Hausdorff uniform space, with
their derivatives converging locally uniformly in every extended chart. Then `g` depends on `s`:
`g(s, t) ≠ g(0, t)` for some `s` and `t`. -/ theorem
    exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction [CompactSpace M] (hωe :
    IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F} (he : Continuous e) (he_inj :
    Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k)) (hper : ∀ k s t, u
    k (s, t + 1) = u k (s, t)) (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (0, t)) {a : ℝ}
    (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hua : Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (0, t)) atTop (𝓝 a))
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap)
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ u k) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) :
    ∃ s t, g (s, t) ≠ g (0, t) := by
  by_contra! hst
  obtain ⟨⟨w, hw⟩, hA⟩ :=
    exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly hωe hH he he_inj hu
      hper hcap hg hgper hconv hd
  -- A stationary limit lies over a periodic orbit, whose action is not regular.
  exact ha ⟨_, ⟨mem_periodicSolutions_of_forall_apply_eq (hg.mdifferentiable two_ne_zero) hgper
    hgfl hst, w, hw⟩, tendsto_nhds_unique hA hua⟩

section Selection

open MeasureTheory

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompactSpace M] {e : M → F'}
  {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The translates `(s, t) ↦ u_k(s + σ_k, t)` of smooth Floer cylinders of energy at most `E₀`
are smooth Floer cylinders of period one in `t` and of energy at most `E₀`. -/
private theorem contMDiff_and_floer_comp_add (σ : ℕ → ℝ)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) (k : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun z ↦ u k (z + (σ k, 0))) ∧
      (∀ s t, u k ((s, t + 1) + (σ k, 0)) = u k ((s, t) + (σ k, 0))) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k (z + (σ k, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (fun z ↦ u k (z + (σ k, 0)))
          z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (fun z ↦ u k (z + (σ k, 0)))) (univ ×ˢ Ico 0 1) ∧
      ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (fun z ↦ u k (z + (σ k, 0))) z ≤ E₀ := by
  have hτ : MeasurePreserving (· + ((σ k, 0) : ℝ × ℝ)) volume volume :=
    (measurePreserving_add_right volume (σ k)).prod (measurePreserving_add_right volume 0)
  have hS : (· + ((σ k, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico (0 : ℝ) 1) = univ ×ˢ Ico 0 1 := by
    ext z; simp
  have hdens : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (fun z ↦ u k (z + (σ k, 0))) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) ∘ (· + (σ k, 0)) :=
    funext (ω.floerEnergyDensity_cylindrical_comp_add_right H (u k) (σ k))
  refine ⟨(hu k).comp (contDiff_id.add contDiff_const).contMDiff, fun s t ↦ ?_, fun z ↦ ?_, ?_, ?_⟩
  · simpa using hper k (s + σ k) t
  · have h := hfl k (z + (σ k, 0))
    rw [show (z + ((σ k, 0) : ℝ × ℝ)).2 = z.2 by simp] at h
    exact ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp) h
  · rw [hdens, ← hS]
    exact (hτ.integrableOn_comp_preimage (measurableEmbedding_addRight _)).2 (hint k)
  · rw [hdens, ← hS]
    exact (hτ.setIntegral_preimage_emb (measurableEmbedding_addRight _) _ _).trans_le (hE k)

omit [T2Space M] in
/-- **Floer cylinders normalized at a regular action value converge to a level.** Let `ω` be a
nondegenerate weakly exact two-form on a closed manifold `M` (`TauCeti.IsWeaklyExact`), as for the
symplectic form of a closed symplectically aspherical manifold, `H` a `C³` Hamiltonian and `J_t`
almost complex structures tamed by `ω` and `C²` in the charts of `M`, both of period one in time,
with every frozen structure `J_t` a smooth almost complex structure, and `e : M → F'` an injective
`C¹` map into a normed space, such as a Whitney embedding. Let `u_k` be smooth Floer cylinders
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` of period one in `t` and energy at most `E₀`, and `σ_k`
shifts at which the loops `u_k(σ_k, ·)` have caps and actions tending to a value `a` that is not
the action of any one-periodic orbit of `X_H` with a cap.

Then along a subsequence the translates `(s, t) ↦ u_k(s + σ_k, t)` converge in `C¹` on compact
sets, as in the compactness theorem (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`), to a `C²` Floer
cylinder `v` of energy at most `E₀`, a *level* of the sequence: its loop at `s = 0` has a cap and
action `a`, and `v` is not stationary
(`TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`). The limit
of the compactness theorem is `C¹`; it is `C²` by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`). -/
theorem IsNondegenerate.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀)
    {σ : ℕ → ℝ} (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (σ k, t)) {a : ℝ}
    (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hσa : Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (σ k, t)) atTop (𝓝 a)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ v) atTop ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v) (univ ×ˢ Ico 0 1) ∧
      (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y ≤ E₀) ∧
      (∃ w, IsCap I w fun t ↦ v (0, t)) ∧
      contractibleLoopAction ω.val H (fun t ↦ v (0, t)) = a ∧ ∃ s t, v (s, t) ≠ v (0, t) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  choose hu' hper' hfl' hint' hE' using
    contMDiff_and_floer_comp_add σ hu hper hfl hint hE
  obtain ⟨φ, v, hφ, -, hv, hvper, hconv, -, hd, hvfl, hvint, hvE⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact hW hH hHper hJ
      hJper hJt hJ₀ he he_inj hu' hper' hfl' hint' hE'
  -- The `C¹` limit is `C²` by elliptic regularity.
  have hv2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v := by
    have hreg (α : M) :=
      hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
        (n := 2) hH hJ α
    exact contMDiffOn_univ.1 (ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ
      (fun α ↦ (hreg α).1) (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
      (fun α ↦ (hreg α).2) hv.contMDiffOn fun z _ ↦ hvfl z)
  -- The loops of the translates at `s = 0` are the loops of the `u_k` at `σ_k`.
  have hloop (k : ℕ) : (fun t ↦ u k ((0, t) + (σ k, 0))) = fun t ↦ u k (σ k, t) :=
    funext fun t ↦ by simp
  have hcap' (n : ℕ) : ∃ w, IsCap I w fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0)) := by
    rw [hloop]; exact hcap (φ n)
  have hσa' : Tendsto (fun n ↦ contractibleLoopAction ω.val H
      fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0))) atTop (𝓝 a) :=
    (hσa.comp hφ.tendsto_atTop).congr fun n ↦ congr_arg _ (hloop (φ n)).symm
  have hu2 (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 fun z ↦ u (φ n) (z + (σ (φ n), 0)) :=
    (hu' (φ n)).of_le (WithTop.coe_le_coe.2 le_top)
  -- The loop of `v` at `s = 0` has a cap and the limit action `a`, and `v` is not stationary.
  obtain ⟨hw, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly hW
    hH.continuous he.continuous he_inj hu2 (fun n ↦ hper' (φ n)) hcap' hv2 hvper hconv hd
  exact ⟨φ, v, hφ, hv2, hvper, hconv, hd, hvfl, hvint, hvE, hw, tendsto_nhds_unique hA hσa',
    exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction hW hH.continuous he.continuous
      he_inj hu2 (fun n ↦ hper' (φ n)) hcap' ha hσa' hv2 hvper hvfl hconv hd⟩

omit [T2Space M] in
/-- **Every regular action value between the actions of two loops selects a level.** Let `ω`,
`H`, `J`, `e` and the Floer cylinders `u_k` be as in (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`)
`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`. Suppose that each
`u_k` has a loop with a cap, and that `b`, which is not the action of any one-periodic orbit of
`X_H` with a cap, lies between the actions `A_H(u_k(s'_k, ·)) ≤ b ≤ A_H(u_k(s_k, ·))` of two
loops of `u_k`, for every `k`. This holds for Floer cylinders running from an orbit of action
above `b` to an orbit of action below `b`. Then there are shifts `σ_k` with
`A_H(u_k(σ_k, ·)) = b`, chosen by the continuity of the action along the cylinder
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_uIcc_contractibleLoopAction_eq`), and
along a subsequence the translates `(s, t) ↦ u_k(s + σ_k, t)` converge in `C¹` on compact sets
to a nonstationary `C²` Floer cylinder of energy at most `E₀`, whose loop at `s = 0` has a cap
and action `b`. -/
theorem IsNondegenerate.exists_contractibleLoopAction_eq_subseq_tendstoLocallyUniformly_comp_add
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀)
    (hcap : ∀ k, ∃ s₀ w, IsCap I w fun t ↦ u k (s₀, t)) {b : ℝ}
    (hb : b ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hbr : ∀ k, ∃ s s', b ≤ (contractibleLoopAction ω.val H fun t ↦ u k (s, t)) ∧
      (contractibleLoopAction ω.val H fun t ↦ u k (s', t)) ≤ b) :
    ∃ σ : ℕ → ℝ, (∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b) ∧
      ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ v) atTop ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v) (univ ×ˢ Ico 0 1) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y ≤ E₀) ∧
        (∃ w, IsCap I w fun t ↦ v (0, t)) ∧
        contractibleLoopAction ω.val H (fun t ↦ v (0, t)) = b ∧ ∃ s t, v (s, t) ≠ v (0, t) := by
  have hu2 (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k) := (hu k).of_le (WithTop.coe_le_coe.2 le_top)
  have hper2 (k : ℕ) (z : ℝ × ℝ) : u k (z.1, z.2 + 1) = u k z := hper k z.1 z.2
  choose s₀ hcap' using hcap
  -- Each `u_k` has a loop of action `b`, between its loops of actions above and below `b`.
  have hσ (k : ℕ) : ∃ σ, contractibleLoopAction ω.val H (fun t ↦ u k (σ, t)) = b := by
    obtain ⟨s, s', hs, hs'⟩ := hbr k
    obtain ⟨σ, -, hσ⟩ := hω.exists_mem_uIcc_contractibleLoopAction_eq hW
      (hH.of_le (by norm_num)) (hu2 k) (hper2 k) (hcap' k) hs hs'
    exact ⟨σ, hσ⟩
  choose σ hσ using hσ
  refine ⟨σ, hσ, hω.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction hW hH
    hHper hJ hJper hJt hJ₀ he he_inj hu hper hfl hint hE
    (fun k ↦ exists_isCap_slice_of_isCap (hu2 k) (hper2 k) (hcap' k) (σ k)) hb ?_⟩
  simp only [hσ, tendsto_const_nhds]

end Selection

end TauCeti.SmoothTwoForm
