/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Energy

/-!
# The multiplicity of a closed formal flow

Let `φ` be a diffeomorphism of a manifold `M`. A closed formal flow line of the Floer–Novikov
theory of `φ` is a seamed Floer cylinder `u : ℝ × ℝ → M`, `u (s, t + 1) = φ⁻¹ (u (s, t))`, that is
periodic in `s`, `u (s + T, t) = u (s, t)` for some `T > 0`. Translation in `s` acts on such maps.
If `u` depends on `s`, it is a periodic trajectory of this flow
(`ContinuousMap.translationTrajectory`), so its closed orbit has a **multiplicity** `m`
(`Flow.ClosedOrbit.multiplicity`): the periods of `u` in `s` are the multiples of `T / m`
(`ContinuousMap.periods_translationFlow_eq_zmultiples`), and its stabilizer in the circle `ℝ ⧸ Tℤ`
of translations is cyclic of order `m`
(`ContinuousMap.coe_mem_reparamSubgroup_translationTrajectory_iff`,
`Flow.ClosedOrbit.natCard_reparamSubgroup`). The flow is **simple** when `m = 1`; in general `u`
with the period `T` is the `m`-fold cover of the simple flow `u` with the period `T / m`.

This file compares the two in Floer-theoretic terms.

* **The torus class.** The loop of seamed paths `s ↦ u (T s, ·)` that `u` traces over the period
  `T` sweeps out `m` times the torus class of the loop `s ↦ u (T s / m, ·)` of the simple flow
  (`TauCeti.Floer.torusClassHom_ofMul_mk_eq_multiplicity_nsmul`). This is the general fact that a
  loop traced over `n` periods is the `n`-th power of the loop over one period
  (`TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_nsmul`), at `n = m`.
* **The energy.** The energy of a closed formal flow over its period `T` is `m` times the energy of
  the simple flow over the period `T / m`
  (`TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_mul`). Both are the Novikov
  characters `N_X = -P_X` of their torus classes
  (`TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`), and `N_X` is additive.

So the contribution of `u` with the period `T` to a count of closed formal flows has class
`m • A` and energy `m N_X(A)`, for the class `A` of the simple flow: this is the indexing of the
weighted sum `Σ_u ε(u) / m(u) · e^[u]` of Hutchings and Lee by simple flows and their covers.

## Main results

* `TauCeti.Floer.torusClassHom_ofMul_mk_eq_multiplicity_nsmul`: the torus class of a closed formal
  flow over its period is its multiplicity times that of its simple flow.
* `TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_mul`: the energy of a closed formal
  flow over its period is its multiplicity times that of its simple flow.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3–4, on closed formal flows, their multiple covers
  and the rational counts defining the zeta function.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), 861–888, §2.
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

/-! ### The torus class -/

section TorusClass

variable {F : Type} [TopologicalSpace F] [T1Space F] {ψ : F ≃ₜ F} {γ : SeamedPath ψ}
  {u : C(ℝ × ℝ, F)} {T : ℝ}

/-- **The torus class of a multiply covered closed formal flow.** Let `u` be a continuous seamed
map, `u (s, t + 1) = ψ (u (s, t))`, periodic of period `T > 0` in `s` and depending on `s`, and let
`m` be the multiplicity of its closed orbit under the translation in `s`. Then the loop of seamed
paths `p s = u (T s, ·)` that `u` traces over the period `T` has `m` times the torus class of the
loop `q s = u (T s / m, ·)` traced over the least period `T / m`. -/
theorem torusClassHom_ofMul_mk_eq_multiplicity_nsmul
    (hseam : ∀ s t, u (s, t + 1) = ψ (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (hne : ∃ s t, u (s, t) ≠ u (0, t))
    {p q : Ω^ (Fin 1) (SeamedPath ψ) γ}
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hq : ∀ s t : unitInterval, (q fun _ ↦ s).val t =
      u (T / (Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity * s, t)) :
    SeamedPath.torusClassHom ψ γ (Additive.ofMul ⟦p⟧) =
      ((Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity : ℕ) •
        SeamedPath.torusClassHom ψ γ (Additive.ofMul ⟦q⟧) := by
  set m := (Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.ne_zero
  -- The least period `T / m` is a period of `u` in `s`.
  have hper' (s t : ℝ) : u (s + T / m, t) = u (s, t) := by
    have h : T / m ∈ (translationFlow ((1, 0) : ℝ × ℝ)).periods u := by
      rw [u.periods_translationFlow_eq_zmultiples hT hper hne]
      exact AddSubgroup.mem_zmultiples _
    simpa using mem_periods_translationFlow.1 h (s, t)
  refine SeamedPath.torusClassHom_ofMul_mk_eq_nsmul ψ u.continuous hseam hper' m hq fun s t ↦ ?_
  rw [hp, mul_div_cancel₀ _ hm]

end TorusClass

/-! ### The energy -/

section Energy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] [I.Boundaryless]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  (hσc : σ.IsClosed) {X : ℝ → (x : M) → TangentSpace I x} {u : C(ℝ × ℝ, M)} {T : ℝ}

include hσ hσc in
/-- **The energy of a multiply covered closed formal flow.** Let `σ` be a closed two-form preserved
by `φ`, and `X_t` a time-dependent vector field whose one-forms `θ_t = ι_(X_t) σ` are closed and
jointly `C¹` in the time `t ∈ [0, 1]` and the point. Let `u` be a smooth seamed map,
`u (s, t + 1) = φ⁻¹ (u (s, t))`, periodic of period `T > 0` in `s` and depending on `s`, solving the
Floer equation `∂_s u + J (∂_t u - X_t(u)) = 0` on `[0, T] × [0, 1]`, and let `m` be the
multiplicity of its closed orbit under the translation in `s`. Then the energy
`∫ σ(J ∂_s u, ∂_s u)` of `u` over `[0, T] × [0, 1]` is `m` times its energy over
`[0, T / m] × [0, 1]`, the energy of the underlying simple flow. -/
theorem setIntegral_apply_apply_self_eq_multiplicity_mul
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (hne : ∃ s t, u (s, t) ≠ u (0, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∫ z in Icc (0, 0) (T, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      (Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity *
        ∫ z in Icc (0, 0)
            (T / (Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity, 1),
          σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] := by
  set m := (Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast m.pos
  have hTm : 0 < T / m := div_pos hT (by linarith)
  have hper' (s t : ℝ) : u (s + T / m, t) = u (s, t) := by
    have h : T / m ∈ (translationFlow ((1, 0) : ℝ × ℝ)).periods u := by
      rw [u.periods_translationFlow_eq_zmultiples hT hper hne]
      exact AddSubgroup.mem_zmultiples _
    simpa using mem_periods_translationFlow.1 h (s, t)
  -- The loops of seamed paths traced over the period `T` and over the least period `T / m`.
  let γ : SeamedPath φ.toHomeomorph.symm :=
    ⟨⟨fun t ↦ u (0, t), by fun_prop⟩, by simpa using hseam 0 0⟩
  have h₀ (t : unitInterval) : u (0, t) = γ.val t := rfl
  obtain ⟨p, hp⟩ := SeamedPath.exists_genLoop_apply_eq_of_apply_add u.continuous hseam hper h₀
  obtain ⟨q, hq⟩ := SeamedPath.exists_genLoop_apply_eq_of_apply_add u.continuous hseam hper' h₀
  have hJ' : ∀ z ∈ Icc (0, 0) (T / m, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0 := fun z hz ↦
    hJ z ⟨hz.1, hz.2.trans (Prod.mk_le_mk.2 ⟨div_le_self hT.le hm, le_rfl⟩)⟩
  -- Both energies are Novikov characters, and the torus classes differ by the factor `m`.
  rw [setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam hT.le hper hp J
      hJ,
    setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam hTm.le hper' hq J
      hJ',
    torusClassHom_ofMul_mk_eq_multiplicity_nsmul hseam hT hper hne hp hq, map_nsmul, nsmul_eq_mul,
    mul_neg]

end Energy

end TauCeti.Floer
