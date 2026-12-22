/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.Multiplicity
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
  (`TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_mul`). This is the general fact
  that the energy over `n` periods is `n` times the energy over one period
  (`TauCeti.Floer.setIntegral_apply_apply_self_eq_natCast_mul`), at `n = m`: both energies are the
  Novikov characters `N_X = -P_X` of their torus classes
  (`TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`), and `N_X` is additive.

So the contribution of `u` with the period `T` to a count of closed formal flows has class
`m • A` and energy `m N_X(A)`, for the class `A` of the simple flow: this is the indexing of the
weighted sum `Σ_u ε(u) / m(u) · e^[u]` of Hutchings and Lee by simple flows and their covers.

The simple flow can also be read off the flow directly, through the minimal period `T₀ = T / m` of
the translation flow at `u`.

* **Torus classes of covers.** The torus class of the loop `p` traced over the period `T` is `m`
  times the class `A₀` of the loop `p₀` traced over `T₀`
  (`TauCeti.SeamedPath.torusClassHom_eq_multiplicity_smul`).
* **Energy of covers.** For a nonstationary periodic Floer cylinder with positive energy density,
  the simple flow has negative period character, `N_X(A₀) > 0`
  (`TauCeti.Floer.periodCharacter_torusClassHom_minimalPeriod_neg`), and the energy over the
  period `T` is `m N_X(A₀)` (`TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_smul`).
* **The period as a parameter.** Rescaling `v (r, t) = u (T r, t)` moves a solution of the Floer
  equation on `[0, T] × [0, 1]` to the fixed square `[0, 1] × [0, 1]`, where the period becomes a
  coefficient of the equation: `v` solves `∂_r v + T J (∂_t v - X_t(v)) = 0`, with the almost
  complex structure `J (T r, t)` (`TauCeti.Floer.mfderiv_rescale_add_smul_eq_zero`).

## Main results

* `TauCeti.Floer.torusClassHom_ofMul_mk_eq_multiplicity_nsmul`: the torus class of a closed formal
  flow over its period is its multiplicity times that of its simple flow.
* `TauCeti.Floer.setIntegral_apply_apply_self_eq_natCast_mul`: the energy of a periodic seamed
  Floer cylinder over `n` periods is `n` times its energy over one period.
* `TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_mul`: the energy of a closed formal
  flow over its period is its multiplicity times that of its simple flow.
* `TauCeti.Floer.periodCharacter_torusClassHom_minimalPeriod_neg`: the simple closed formal flow
  underlying a nonstationary periodic Floer cylinder has positive energy.
* `TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_smul`: the energy of an `m`-fold
  cover is `m` times the Novikov character of the torus class of the simple flow.
* `TauCeti.Floer.mfderiv_rescale_add_smul_eq_zero`: the rescaled Floer equation on
  `[0, 1] × [0, 1]`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3–4, on closed formal flows, their multiple covers
  and the rational counts defining the zeta function.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §7.6 (the weights `1 / m` of multiply covered closed orbits in the zeta function).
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
  refine SeamedPath.torusClassHom_ofMul_mk_eq_nsmul ψ u.continuous hseam
    (u.apply_add_div_multiplicity hT hper hne) m hq fun s t ↦ ?_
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
/-- **The energy over `n` periods.** Let `σ` be a closed two-form preserved by `φ`, and `X_t` a
time-dependent vector field whose one-forms `θ_t = ι_(X_t) σ` are closed and jointly `C¹` in the
time `t ∈ [0, 1]` and the point. Let `u` be a smooth seamed map, `u (s, t + 1) = φ⁻¹ (u (s, t))`,
periodic of period `S ≥ 0` in `s`, solving the Floer equation `∂_s u + J (∂_t u - X_t(u)) = 0` on
`[0, n S] × [0, 1]`. Then the energy `∫ σ(J ∂_s u, ∂_s u)` of `u` over `[0, n S] × [0, 1]` is `n`
times its energy over `[0, S] × [0, 1]`. -/
theorem setIntegral_apply_apply_self_eq_natCast_mul
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) {S : ℝ} (hS : 0 ≤ S)
    (hper : ∀ s t, u (s + S, t) = u (s, t)) (n : ℕ)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (n * S, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∫ z in Icc (0, 0) (n * S, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      n * ∫ z in Icc (0, 0) (S, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] := by
  -- Over zero periods the rectangle is a segment, of measure zero.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_mul, zero_mul, ← Icc_prod_Icc, Measure.volume_eq_prod]
    exact setIntegral_measure_zero _ (by simp [Measure.prod_prod])
  have hper' (s t : ℝ) : u (s + n * S, t) = u (s, t) := by
    simpa [nsmul_eq_mul] using Periodic.nsmul (f := fun s ↦ u (s, t)) (fun s ↦ hper s t) n s
  -- The loops of seamed paths traced over one period and over `n` periods.
  let γ : SeamedPath φ.toHomeomorph.symm :=
    ⟨⟨fun t ↦ u (0, t), by fun_prop⟩, by simpa using hseam 0 0⟩
  have h₀ (t : unitInterval) : u (0, t) = γ.val t := rfl
  obtain ⟨p, hp⟩ := SeamedPath.exists_genLoop_apply_eq_of_apply_add u.continuous hseam hper h₀
  obtain ⟨q, hq⟩ := SeamedPath.exists_genLoop_apply_eq_of_apply_add u.continuous hseam hper' h₀
  have hJ' : ∀ z ∈ Icc (0, 0) (S, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0 := fun z hz ↦
    hJ z ⟨hz.1, hz.2.trans (Prod.mk_le_mk.2
      ⟨le_mul_of_one_le_left hS (by exact_mod_cast hn), le_rfl⟩)⟩
  -- Both energies are Novikov characters, and the torus classes differ by the factor `n`.
  rw [setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam
      (mul_nonneg n.cast_nonneg hS) hper' hq J hJ,
    setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam hS hper hp J hJ',
    SeamedPath.torusClassHom_ofMul_mk_eq_nsmul _ u.continuous hseam hper n hp hq, map_nsmul,
    nsmul_eq_mul, mul_neg]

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
  have hmT : (m : ℝ) * (T / m) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 m.ne_zero)
  -- The energy over `m` least periods `T / m`.
  have h := setIntegral_apply_apply_self_eq_natCast_mul hσ hσc hX hXc hu hseam
    (div_nonneg hT.le (Nat.cast_nonneg _)) (u.apply_add_div_multiplicity hT hper hne) m J
    (by rwa [hmT])
  rwa [hmT] at h

end Energy

/-! ### Energy of covers -/

section CoverEnergy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] [I.Boundaryless]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  (hσc : σ.IsClosed) {γ : SeamedPath φ.toHomeomorph.symm}
  {X : ℝ → (x : M) → TangentSpace I x} {u : C(ℝ × ℝ, M)} {T : ℝ}
  {p p₀ : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ}

include hσ hσc

/-- **The simple flow line underlying a nonstationary periodic Floer cylinder has positive
energy.** Under the hypotheses of `TauCeti.Floer.periodCharacter_torusClassHom_neg_of_apply_ne`
for a period `T > 0`, the loop `p₀` of seamed paths traced over the minimal period `T₀` of `u` in
`s` has negative period character: the energy `N_X(A₀)` of the simple closed formal flow line is
positive. -/
theorem periodCharacter_torusClassHom_minimalPeriod_neg
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp₀ : ∀ s t : unitInterval, (p₀ fun _ ↦ s).val t =
      u ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc (0, 0) (T, 1), ∀ v : TangentSpace I (u z), v ≠ 0 →
      0 < σ.val (u z) ![J z v, v])
    (hne : ∃ s t, u (s, t) ≠ u (0, t)) :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p₀⟧)) < 0 := by
  let γ₁ := u.translationTrajectory hT hper hne
  have hT₀ : 0 < (translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u := by
    simpa [γ₁] using γ₁.minimalPeriod_pos
  -- The box `[0, T₀] × [0, 1]` lies in the box `[0, T] × [0, 1]`, since `T₀ ≤ T`.
  have hsub : Icc ((0 : ℝ), (0 : ℝ)) ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u, 1) ⊆
      Icc (0, 0) (T, 1) :=
    Icc_subset_Icc le_rfl (Prod.mk_le_mk.2 ⟨by
      simpa [γ₁] using (Flow.ClosedOrbit.mk γ₁).minimalPeriod_le_period, le_rfl⟩)
  exact periodCharacter_torusClassHom_neg_of_apply_ne hσ hσc hX hXc hu hseam hT₀
    apply_add_minimalPeriod_translationFlow_fst hp₀ J (fun z hz ↦ hJ z (hsub hz))
    (fun z hz ↦ hpos z (hsub hz)) hne

/-- **The energy of a multiply covered closed formal flow line.** Under the hypotheses of
`TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter` for a period `T > 0`, if `u`
depends on `s`, with multiplicity `m` and minimal period `T₀` in `s`, then the energy over the
period `T` is `m` times the energy `N_X(A₀) = -P_X(A₀)` of the simple flow line, the period
character of the torus class of the loop `p₀` traced over `T₀`. -/
theorem setIntegral_apply_apply_self_eq_multiplicity_smul
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hp₀ : ∀ s t : unitInterval, (p₀ fun _ ↦ s).val t =
      u ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hne : ∃ s t, u (s, t) ≠ u (0, t)) :
    ∫ z in Icc (0, 0) (T, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      ((Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity : ℤ) •
        -SmoothMappingTorus.periodCharacter hσ hσc
          (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
            fun t ↦ RoughForm.interior (X t) σ.val)
          (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p₀⟧)) := by
  rw [setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam hT.le hper hp J
    hJ, SeamedPath.torusClassHom_eq_multiplicity_smul _ hseam hT hper hne hp hp₀, map_zsmul,
    smul_neg]

end CoverEnergy

/-! ### The period as a parameter -/

section Rescaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {u : ℝ × ℝ → M} {T : ℝ}

/-- **The rescaled Floer equation on the unit square.** If `u` solves the Floer equation
`∂_s u + J (∂_t u - X_t(u)) = 0` on `[0, T] × [0, 1]` for some `T ≥ 0`, then its rescaling
`v (r, t) = u (T r, t)` solves `∂_r v + T J (∂_t v - X_t(v)) = 0` on `[0, 1] × [0, 1]`, with the
almost complex structure `J (T r, t)`. In this form `T` is a coefficient of an equation on a fixed
domain. -/
theorem mfderiv_rescale_add_smul_eq_zero (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (hT : 0 ≤ T)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (1, 1),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (1, 0) +
        T • J (T * z.1, z.2) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (0, 1) -
          X z.2 (u (T * z.1, z.2))) = 0 := by
  intro z hz
  -- The rescaling is the linear map `L (r, t) = (T r, t)`, its own derivative.
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (T • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hL (w : ℝ × ℝ) : L w = (T * w.1, w.2) := by ext <;> simp [L]
  have hv : (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) = u ∘ L := funext fun w ↦ by rw [comp_apply, hL]
  -- By the chain rule, `∂_r v = T ∂_s u` and `∂_t v = ∂_t u` at `(T r, t)`.
  have hd (a : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z) (L a) := by
    rw [hv, mfderiv_comp z (hu (L z)) L.mdifferentiableAt, L.mfderiv_eq]
    exact ContinuousLinearMap.comp_apply (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z)) L a
  -- The tangent spaces of the plane are `ℝ × ℝ` itself, so the derivatives at `L z` apply to
  -- `L (1, 0) = T • (1, 0)` and `L (0, 1) = (0, 1)` as vectors of `ℝ × ℝ`.
  have h₁ : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (1, 0) =
      T • mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z) (1, 0) := by
    rw [hd, show L (1, 0) = T • ((1, 0) : ℝ × ℝ) by ext <;> simp [L]]
    exact map_smul _ _ _
  have h₂ : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (0, 1) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z) (0, 1) := by
    rw [hd, show L (0, 1) = ((0, 1) : ℝ × ℝ) by ext <;> simp [L]]
  have hmem : (T * z.1, z.2) ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1) :=
    ⟨⟨mul_nonneg hT hz.1.1, hz.1.2⟩, ⟨mul_le_of_le_one_right hT hz.2.1, hz.2.2⟩⟩
  -- Since `L z = (T r, t)`, this is `T` times the Floer equation of `u` at `(T r, t)`.
  rw [h₁, h₂, hL, ← smul_add, hJ _ hmem, smul_zero]

end Rescaling

end TauCeti.Floer
