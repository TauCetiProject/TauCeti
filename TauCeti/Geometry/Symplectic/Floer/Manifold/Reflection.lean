/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation

/-!
# The reflection of Floer cylinders, for a manifold target

The point reflection `ρ(s, t) = (-s, -t)` of the domain exchanges the two ends of a cylinder and
reverses the direction of its loops. Let `u : ℝ × ℝ → M` be a map into a manifold with a two-form
`ω`, and `K = K_s ds + K_t dt` a Hamiltonian perturbation. The reflected map is
`v(w) = u(-w)`, and the reflected datum is the pullback `ρ^*K`, with components
`K∨_s(w) = -K_s(-w)` and `K∨_t(w) = -K_t(-w)`. Then:

* the perturbed derivative `dv - X_{K∨}` at `w` is minus the perturbed derivative `du - X_K` at
  `-w` (`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_neg`). So `v` solves the Floer equation at `w`
  for an almost complex structure on `T_{u(-w)} M` exactly when `u` solves it at `-w` for the same
  structure (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`): the
  reflected structures are `J∨(w) = J(-w)`;
* since `ρ` preserves the orientation of the domain, the energy density and the curvature of the
  reflected data along `v` at `w` are those of `K` along `u` at `-w`
  (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_neg`,
  `TauCeti.SmoothTwoForm.hamiltonianCurvature_comp_neg`), and the energy of `v` over `ρ⁻¹(S)` is
  the energy of `u` over `S` (`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_comp_neg`).

For a cylindrical perturbation `K = H_t dt`, the reflected datum is `H∨_t dt` with the reflected
Hamiltonian `H∨_t = -H_{-t}`, and structures `J_t` independent of `s` reflect to `J∨_t = J_{-t}`;
these reflected end data are as regular and as periodic as the end data
(`TauCeti.Floer.contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg`).
If `u(s, ·)` converges to the loops `x₋` and `x₊` as `s → -∞` and `s → ∞`, then `v(s, ·)` converges
to the reversed loop `t ↦ x₊(-t)` as `s → -∞` and to `t ↦ x₋(-t)` as `s → ∞`: the positive end of
`u`, its input in the convention in which the action increases along Floer cylinders, is the
negative end of `v`. The reversed loops are one-periodic orbits of `H∨` exactly when `x₊` and `x₋`
are one-periodic orbits of `H`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`), and their
actions, measured against the reversed caps, are opposite
(`TauCeti.cylinderAction_comp_prodMap_id_one_sub`, where time is reversed by `t ↦ 1 - t`, which on
loops of period one is `t ↦ -t` up to a translation, and
`TauCeti.SymplecticForm.hamiltonianAction_comp_neg` on a symplectic vector space). When the map and
the perturbation have period one in `t`, the reflected cylinder has the same energy over the strip
`ℝ × [0, 1]`
(`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc`). In the local
model of a symplectic vector space, at a constant orbit of a small autonomous Hamiltonian `εF`, the
reflected Hamiltonian `ε(-F)` has the opposite Conley–Zehnder index
(`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_neg_eq_neg_conleyZehnderIndex`).

The reflected data are stated through the pointwise hypotheses `K∨_s w x = -K_s (-w) x` and
`K∨_t w x = -K_t (-w) x`, which hold by `rfl` for the cylindrical data `fun w ↦ H w.2` and
`fun w x ↦ -H (-w.2) x`, and by `simp` for the zero datum.

## Main results

* `TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_neg`: the reflection negates the perturbed
  derivative.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`: the reflection
  exchanges the solutions of the Floer equation for `K` and `J` with those for `K∨` and `J∨`.
* `TauCeti.SmoothTwoForm.floerEnergyDensity_comp_neg`,
  `TauCeti.SmoothTwoForm.hamiltonianCurvature_comp_neg`: the reflection preserves the energy
  density and the curvature.
* `TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_comp_neg`,
  `TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc`: the reflection
  preserves the energy.
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_neg_iff`,
  `TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc`: the statements on
  solutions and on the energy for maps into a symplectic vector space.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_const_sub_iff`,
  `TauCeti.SmoothTwoForm.floerEnergyDensity_comp_const_sub`,
  `TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_const_sub`: the point reflection
  `w ↦ e - w`, which is the reflection followed by a translation, also exchanges the solutions of
  the Floer equation and preserves their energy density and energy; for `e = (1, 0)` it is the
  exchange `w ↦ 1 - w` of the two inputs of the pair of pants. `TauCeti.SymplecticForm` has the
  statements on solutions and on the energy for maps into a symplectic vector space.
* `TauCeti.Floer.contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg`: the
  reflected Hamiltonian and end structures keep the regularity and the period of the end data.
* `TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_comp_neg_univ_prod_Ico_iff`,
  `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_comp_neg_univ_prod_Ico`: the same for the
  Bochner integral over the strip `ℝ × [0, 1)`, in which the energy bounds of compactness are
  stated.
* `TauCeti.SmoothTwoForm.tendsto_tangentBundle_mfderiv_atBot_of_comp_neg`: convergence of the
  derivatives at a negative end follows from that of the reflected map at its positive end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on Floer trajectories and the action functional.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2, on the conventions for Hamiltonian
  Floer cylinders.
-/

public section

open Function MeasureTheory Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ}

/-- **The reflection negates the perturbed derivative.** For the reflected map `w ↦ u (-w)` and
reflected data `K∨_s w = -K_s (-w)`, `K∨_t w = -K_t (-w)`, the perturbed derivative at `z` is minus
the perturbed derivative of `u` for `K` at `-z`. No differentiability is needed. -/
theorem perturbedMFDeriv_comp_neg (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M) (z : ℝ × ℝ)
    (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x) :
    ω.perturbedMFDeriv Ks' Kt' (fun w ↦ u (-w)) z = -ω.perturbedMFDeriv Ks Kt u (-z) := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  -- `mfderiv_comp_neg` read on a vector; the two sides differ only in how the tangent spaces at
  -- `u (-z)` are written.
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w)) z a = -mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-z) a := by
    rw [mfderiv_comp_neg]
    rfl
  have hsz : Ks' z = -Ks (-z) := funext (hs z)
  have htz : Kt' z = -Kt (-z) := funext (ht z)
  simp only [perturbedMFDeriv_apply, hd, hsz, htz, hamiltonianVectorField_neg, neg_apply, smul_neg,
    sub_neg_eq_add, neg_sub]
  abel

/-- **The reflection exchanges the solutions of the Floer equation.** The reflected map
`w ↦ u (-w)` solves the Floer equation for the reflected data at `z`, for an almost complex
structure `J` on `T_{u (-z)} M`, exactly when `u` solves the Floer equation for `K` at `-z`, for the
same structure. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_neg_iff (ω : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (z : ℝ × ℝ) (J : AlmostComplexStructure (TangentSpace I (u (-z))))
    (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks' Kt' (fun w ↦ u (-w)) z).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks Kt u (-z)).toLinearMap := by
  rw [ω.perturbedMFDeriv_comp_neg u z hs ht, ContinuousLinearMap.toLinearMap_neg,
    isComplexLinearMap_neg_iff]

/-- **The reflection preserves the energy density.** The Floer energy density of the reflected map
`w ↦ u (-w)` for the reflected data at `z` is the energy density of `u` for `K` at `-z`. -/
theorem floerEnergyDensity_comp_neg (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M) (z : ℝ × ℝ)
    (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x) :
    ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (-w)) z = ω.floerEnergyDensity Ks Kt u (-z) := by
  rw [floerEnergyDensity_def, floerEnergyDensity_def, ω.perturbedMFDeriv_comp_neg u z hs ht]
  simp only [neg_apply, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_neg_right, neg_neg]

/-- **The reflection preserves the curvature.** The curvature `∂_s K_t - ∂_t K_s - {K_s, K_t}` of
the reflected data at `z` and `x` is the curvature of `K` at `-z` and `x`. No differentiability is
needed. -/
theorem hamiltonianCurvature_comp_neg (ω : SmoothTwoForm I M) (z : ℝ × ℝ) (x : M)
    (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x) :
    ω.hamiltonianCurvature Ks' Kt' z x = ω.hamiltonianCurvature Ks Kt (-z) x := by
  have hs' : (fun w ↦ Ks' w x) = fun w ↦ -Ks (-w) x := funext fun w ↦ hs w x
  have ht' : (fun w ↦ Kt' w x) = fun w ↦ -Kt (-w) x := funext fun w ↦ ht w x
  have hsz : Ks' z = -Ks (-z) := funext (hs z)
  have htz : Kt' z = -Kt (-z) := funext (ht z)
  simp [hamiltonianCurvature_def, fderiv_fun_neg, fderiv_comp_neg (fun w ↦ Ks w x),
    fderiv_comp_neg (fun w ↦ Kt w x), hs', ht', hsz, htz, poissonBracket_neg_left,
    poissonBracket_neg_right]

/-- **The reflection preserves the energy.** The energy of the reflected map `w ↦ u (-w)` for the
reflected data over the preimage of a set `S` under the reflection is the energy of `u` for `K`
over `S`. -/
theorem lintegral_floerEnergyDensity_comp_neg (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M)
    (S : Set (ℝ × ℝ)) (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x) :
    ∫⁻ z in (fun w ↦ -w) ⁻¹' S, ENNReal.ofReal (ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (-w)) z) =
      ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) := by
  simp only [ω.floerEnergyDensity_comp_neg u _ hs ht]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
    (Homeomorph.neg (ℝ × ℝ)).measurableEmbedding
    (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z)) S

/-- **The reflected cylinder has the same energy.** If the map `u` and the data `K` have period one
in `t`, then the energy of the reflected map `w ↦ u (-w)` for the reflected data over the strip
`ℝ × [0, 1]` is the energy of `u` for `K` over the same strip. -/
theorem setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc (ω : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x)
    (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (-w)) z) =
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) := by
  -- The strip `ℝ × [0, 1]` is the reflection of `ℝ × [-1, 0]`, which is the strip translated by
  -- `(0, -1)`; the translation by `(0, 1)` fixes the map and the data.
  have hneg : (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 =
      (fun w ↦ -w) ⁻¹' ((univ : Set ℝ) ×ˢ Icc (-1) 0) := by
    ext ⟨s, t⟩
    simp only [mem_preimage, mem_prod, mem_univ, mem_Icc, true_and, Prod.snd_neg]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have htr : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 0 =
      (· + ((0 : ℝ), (1 : ℝ))) ⁻¹' ((univ : Set ℝ) ×ˢ Icc 0 1) := by
    ext ⟨s, t⟩
    simp only [mem_prod, mem_univ, mem_Icc, true_and, mem_preimage, Prod.mk_add_mk, add_zero]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hu1 : (fun w ↦ u (w + ((0 : ℝ), (1 : ℝ)))) = u := funext fun ⟨s, t⟩ ↦ by simpa using hu s t
  have hKs1 : (fun w ↦ Ks (w + ((0 : ℝ), (1 : ℝ)))) = Ks :=
    funext fun ⟨s, t⟩ ↦ by simpa using hKs s t
  have hKt1 : (fun w ↦ Kt (w + ((0 : ℝ), (1 : ℝ)))) = Kt :=
    funext fun ⟨s, t⟩ ↦ by simpa using hKt s t
  have h := ω.lintegral_floerEnergyDensity_comp_add_right Ks Kt u ((0 : ℝ), (1 : ℝ))
    ((univ : Set ℝ) ×ˢ Icc 0 1)
  rw [hu1, hKs1, hKt1, ← htr] at h
  nth_rw 1 [hneg]
  rw [ω.lintegral_floerEnergyDensity_comp_neg u _ hs ht, h]

/-- On the strip `ℝ × [0, 1)`, the energy density of the reflected cylinder is that of `u` read
along the affine involution `w ↦ -w + (0, 1)`, which carries the strip onto `ℝ × (0, 1]`: the
reflection followed by the translation by one period in `t`, which fixes the map and the data. -/
private theorem floerEnergyDensity_comp_neg_eq_comp_neg_add (ω : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x)
    (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) :
    ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (-w)) =
      ω.floerEnergyDensity Ks Kt u ∘ fun w ↦ -w + ((0 : ℝ), (1 : ℝ)) := by
  funext ⟨s, t⟩
  rw [ω.floerEnergyDensity_comp_neg u _ hs ht, comp_apply]
  simpa using (ω.floerEnergyDensity_add_one_of_periodic hKs hKt hu (-s) (-t)).symm

/-- The affine involution `w ↦ -w + (0, 1)` preserves Lebesgue measure, is a measurable
embedding, and carries the strip `ℝ × [0, 1)` onto `ℝ × (0, 1]`, which agrees with the strip up to
a null set. -/
private theorem measurePreserving_neg_add_and_preimage_univ_prod_Ioc :
    MeasurePreserving (fun w : ℝ × ℝ ↦ -w + ((0 : ℝ), (1 : ℝ))) volume volume ∧
      MeasurableEmbedding (fun w : ℝ × ℝ ↦ -w + ((0 : ℝ), (1 : ℝ))) ∧
      (fun w : ℝ × ℝ ↦ -w + ((0 : ℝ), (1 : ℝ))) ⁻¹' ((univ : Set ℝ) ×ˢ Ioc 0 1) =
        (univ : Set ℝ) ×ˢ Ico 0 1 ∧
      ((univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] (univ : Set ℝ) ×ˢ Ico 0 1 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have htr : MeasurePreserving (· + ((0 : ℝ), (1 : ℝ))) volume volume :=
    (measurePreserving_add_right volume 0).prod (measurePreserving_add_right volume 1)
  refine ⟨htr.comp (Measure.measurePreserving_neg volume),
    ((Homeomorph.neg (ℝ × ℝ)).trans (Homeomorph.addRight ((0 : ℝ), (1 : ℝ)))).measurableEmbedding,
    ?_, Measure.set_prod_ae_eq .rfl Ico_ae_eq_Ioc.symm⟩
  ext ⟨s, t⟩
  simp only [mem_preimage, Prod.neg_mk, Prod.mk_add_mk, add_zero, mem_prod, mem_univ, mem_Ioc,
    mem_Ico, true_and]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The reflected cylinder has integrable energy density exactly when the cylinder does.** If the
map `u` and the data `K` have period one in `t`, then the energy density of the reflected map
`w ↦ u (-w)` for the reflected data is integrable over the strip `ℝ × [0, 1)` exactly when the
energy density of `u` for `K` is. -/
theorem integrableOn_floerEnergyDensity_comp_neg_univ_prod_Ico_iff (ω : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x)
    (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) :
    IntegrableOn (ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (-w))) (univ ×ˢ Ico 0 1) ↔
      IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Ico 0 1) := by
  obtain ⟨hg, hemb, hpre, hae⟩ := measurePreserving_neg_add_and_preimage_univ_prod_Ioc
  rw [floerEnergyDensity_comp_neg_eq_comp_neg_add ω u hs ht hu hKs hKt]
  conv_lhs => rw [← hpre, hg.integrableOn_comp_preimage hemb]
  exact ⟨fun h ↦ h.congr_set_ae hae.symm, fun h ↦ h.congr_set_ae hae⟩

/-- **The reflected cylinder has the same energy, as a Bochner integral.** If the map `u` and the
data `K` have period one in `t`, then the energy of the reflected map `w ↦ u (-w)` for the
reflected data over the strip `ℝ × [0, 1)` is the energy of `u` for `K` over the same strip. -/
theorem setIntegral_floerEnergyDensity_comp_neg_univ_prod_Ico (ω : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x)
    (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) :
    ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (-w)) z =
      ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt u z := by
  obtain ⟨hg, hemb, hpre, hae⟩ := measurePreserving_neg_add_and_preimage_univ_prod_Ioc
  rw [floerEnergyDensity_comp_neg_eq_comp_neg_add ω u hs ht hu hKs hKt]
  conv_lhs => rw [← hpre]
  exact (hg.setIntegral_preimage_emb hemb _ _).trans (setIntegral_congr_set hae)

open Filter Topology in
/-- **The derivatives at a negative end, from the reflected end.** Let `v(s, t) = u(-s, -t)` be the
reflection of a map `u`. If the derivatives of `v` converge, as `s → ∞`, to those of the stationary
cylinder over the reversed loop `t ↦ x(-t)` for the reflected Hamiltonian `-F(-t)`, then those of
`u` converge, as `s → -∞`, to those of the stationary cylinder over `x` for `F`. So the convergence
at the positive end of a Floer half-cylinder
(`TauCeti.SmoothTwoForm.IsNondegenerate.tendsto_tangentBundle_mfderiv_atTop_of_floer`), applied to
the reflection, gives that at a negative end. -/
theorem tendsto_tangentBundle_mfderiv_atBot_of_comp_neg {ω : SmoothTwoForm I M} {F : ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {x : ℝ → M}
    (h : ∀ (t : ℝ) (w : ℝ × ℝ), Tendsto
      (fun z ↦ (⟨u (-z), mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (-z)) z w⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 t)
        (𝓝 ⟨x (-t), w.2 • ω.hamiltonianVectorField (fun y ↦ -F (-t) y) (x (-t))⟩))
    (t : ℝ) (w : ℝ × ℝ) :
    Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨x t, w.2 • ω.hamiltonianVectorField (F t) (x t)⟩) := by
  have h := (h (-t) (-w)).comp (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto t))
  have hlim : (⟨x (- -t), (-w).2 • ω.hamiltonianVectorField (fun y ↦ -F (- -t) y) (x (- -t))⟩ :
      TangentBundle I M) = ⟨x t, w.2 • ω.hamiltonianVectorField (F t) (x t)⟩ := by
    rw [neg_neg]
    have hX : ω.hamiltonianVectorField (fun y ↦ -F t y) (x t) =
        -ω.hamiltonianVectorField (F t) (x t) := hamiltonianVectorField_neg (f := F t) _
    rw [hX, Prod.snd_neg, neg_smul_neg]
  rw [hlim] at h
  refine h.congr fun z ↦ ?_
  -- The derivative of the reflected map at `-z` on `-w` is that of `u` at `z` on `w`.
  have hz (y : ℝ × ℝ) : (⟨u (-y), mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (-z)) y (-w)⟩ :
      TangentBundle I M) = ⟨u (-y), mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-y) w⟩ := by
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    rw [mfderiv_comp_neg]
    exact neg_eq_iff_eq_neg.2 (map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-y)) w)
  refine (hz (-z)).trans ?_
  rw [neg_neg]

/-! ### Point reflections with an arbitrary centre -/

/-- **Point reflections negate the perturbed derivative.** If `K'_s z = -K_s (e - z)` and
`K'_t z = -K_t (e - z)` at the point `z`, the perturbed derivative of `w ↦ u (e - w)` for `K'` at
`z` is minus the perturbed derivative of `u` for `K` at `e - z`. No differentiability is needed, and
the data are not restricted at other points. The point reflection is the reflection `w ↦ -w`
(`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_neg`) followed by the translation by `e`
(`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_add_right`). -/
theorem perturbedMFDeriv_comp_const_sub (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M) (e z : ℝ × ℝ)
    (hs : Ks' z = -Ks (e - z)) (ht : Kt' z = -Kt (e - z)) :
    ω.perturbedMFDeriv Ks' Kt' (fun w ↦ u (e - w)) z = -ω.perturbedMFDeriv Ks Kt u (e - z) := by
  rw [ω.perturbedMFDeriv_congr_perturbation (Ks' := fun w ↦ -Ks (e - w))
    (Kt' := fun w ↦ -Kt (e - w)) _ hs ht]
  have h := ω.perturbedMFDeriv_comp_neg (fun w ↦ u (w + e)) z
    (Ks' := fun w ↦ -Ks (e - w)) (Kt' := fun w ↦ -Kt (e - w))
    (Ks := fun w ↦ Ks (w + e)) (Kt := fun w ↦ Kt (w + e))
    (fun w x ↦ by rw [neg_add_eq_sub]; rfl) (fun w x ↦ by rw [neg_add_eq_sub]; rfl)
  rw [ω.perturbedMFDeriv_comp_add_right] at h
  have hu : (fun w ↦ u (-w + e)) = fun w ↦ u (e - w) :=
    funext fun w ↦ congrArg u (neg_add_eq_sub w e)
  rw [hu, neg_add_eq_sub] at h
  exact h

/-- **Point reflections exchange the solutions of the Floer equation.** The map `w ↦ u (e - w)`
solves the Floer equation at `z` for data with `K'_s z = -K_s (e - z)`, `K'_t z = -K_t (e - z)` and
an almost complex structure `J` on `T_{u (e - z)} M` exactly when `u` solves it for `K` and `J` at
`e - z`. No differentiability is needed. For `e = (1, 0)` this is the exchange `w ↦ 1 - w` of the
two inputs of a pair of pants. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_const_sub_iff (ω : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (e z : ℝ × ℝ) (J : AlmostComplexStructure (TangentSpace I (u (e - z))))
    (hs : Ks' z = -Ks (e - z)) (ht : Kt' z = -Kt (e - z)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks' Kt' (fun w ↦ u (e - w)) z).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks Kt u (e - z)).toLinearMap := by
  rw [ω.perturbedMFDeriv_comp_const_sub u e z hs ht, ContinuousLinearMap.toLinearMap_neg,
    isComplexLinearMap_neg_iff]

/-- **Point reflections preserve the energy density.** If `K'_s z = -K_s (e - z)` and
`K'_t z = -K_t (e - z)` at the point `z`, the Floer energy density of `w ↦ u (e - w)` for `K'` at
`z` is that of `u` for `K` at `e - z`. -/
theorem floerEnergyDensity_comp_const_sub (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M) (e z : ℝ × ℝ)
    (hs : Ks' z = -Ks (e - z)) (ht : Kt' z = -Kt (e - z)) :
    ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (e - w)) z =
      ω.floerEnergyDensity Ks Kt u (e - z) := by
  rw [floerEnergyDensity_def, floerEnergyDensity_def, ω.perturbedMFDeriv_comp_const_sub u e z hs ht]
  simp only [neg_apply, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_neg_right, neg_neg]

/-- **Point reflections preserve the energy.** The energy of `w ↦ u (e - w)` for `K'`, over the
preimage of `S` under the point reflection, is the energy of `u` for `K` over `S`, if
`K'_s w = -K_s (e - w)` and `K'_t w = -K_t (e - w)` for almost every `w` in that preimage. At these
points the energy densities agree (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_const_sub`), and
the point reflection preserves the measure. -/
theorem setLIntegral_floerEnergyDensity_comp_const_sub (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M)
    (e : ℝ × ℝ) (S : Set (ℝ × ℝ))
    (hs : ∀ᵐ w ∂volume.restrict ((fun w ↦ e - w) ⁻¹' S), Ks' w = -Ks (e - w))
    (ht : ∀ᵐ w ∂volume.restrict ((fun w ↦ e - w) ⁻¹' S), Kt' w = -Kt (e - w)) :
    ∫⁻ z in (fun w ↦ e - w) ⁻¹' S,
        ENNReal.ofReal (ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (e - w)) z) =
      ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) := by
  rw [lintegral_congr_ae (by
    filter_upwards [hs, ht] with w hsw htw
    exact congrArg ENNReal.ofReal (ω.floerEnergyDensity_comp_const_sub u e w hsw htw))]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact (Measure.measurePreserving_sub_left volume e).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft e).measurableEmbedding
    (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z)) S

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

/-! ### Symplectic vector spaces -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}

/-- **The reflection exchanges the solutions of the Floer equation in a symplectic vector space.**
This is `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff` for a constant
form. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_neg_iff (ω : SymplecticForm V) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) (J : AlmostComplexStructure V)
    (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv Ks' Kt' (fun w ↦ u (-w)) z : ℝ × ℝ →ₗ[ℝ] V) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv Ks Kt u (-z) : ℝ × ℝ →ₗ[ℝ] V) := by
  simp only [← toLinearMap_perturbedMFDeriv_constSmooth]
  exact ω.constSmooth.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff u z J hs ht

/-- **The point reflection `w ↦ e - w` preserves the Floer equation in a symplectic vector space.**
This is `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_const_sub_iff` for a
constant form. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_const_sub_iff (ω : SymplecticForm V)
    (u : ℝ × ℝ → V) (e z : ℝ × ℝ) (J : AlmostComplexStructure V)
    (hs : Ks' z = -Ks (e - z)) (ht : Kt' z = -Kt (e - z)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv Ks' Kt' (fun w ↦ u (e - w)) z : ℝ × ℝ →ₗ[ℝ] V) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv Ks Kt u (e - z) : ℝ × ℝ →ₗ[ℝ] V) := by
  simp only [← toLinearMap_perturbedMFDeriv_constSmooth]
  exact ω.constSmooth.isComplexLinearMap_perturbedMFDeriv_comp_const_sub_iff u e z J hs ht

/-- **The point reflection `w ↦ e - w` preserves the energy in a symplectic vector space.** This is
`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_const_sub` for a constant form. -/
theorem setLIntegral_floerEnergyDensity_comp_const_sub (ω : SymplecticForm V) (u : ℝ × ℝ → V)
    (e : ℝ × ℝ) (S : Set (ℝ × ℝ))
    (hs : ∀ᵐ w ∂volume.restrict ((fun w ↦ e - w) ⁻¹' S), Ks' w = -Ks (e - w))
    (ht : ∀ᵐ w ∂volume.restrict ((fun w ↦ e - w) ⁻¹' S), Kt' w = -Kt (e - w)) :
    ∫⁻ z in (fun w ↦ e - w) ⁻¹' S,
        ENNReal.ofReal (ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (e - w)) z) =
      ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) := by
  simpa only [floerEnergyDensity_constSmooth] using
    ω.constSmooth.setLIntegral_floerEnergyDensity_comp_const_sub u e S hs ht

/-- **The reflected cylinder has the same energy, in a symplectic vector space.** This is
`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc` for a constant
form. -/
theorem setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc (ω : SymplecticForm V)
    (u : ℝ × ℝ → V) (hs : ∀ w x, Ks' w x = -Ks (-w) x) (ht : ∀ w x, Kt' w x = -Kt (-w) x)
    (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity Ks' Kt' (fun w ↦ u (-w)) z) =
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) := by
  simpa only [floerEnergyDensity_constSmooth] using
    ω.constSmooth.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc u hs ht hu hKs hKt

end TauCeti.SymplecticForm

namespace TauCeti.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The reflected end data are as regular as the end data.** Let `K` be a `Cᵐ` Hamiltonian of
period one in time, and let the end structures `J(a, t)` of a family over the strip be `Cⁿ` in the
charts of `M`. Then the reflected Hamiltonian `-K(-t)` is `Cᵐ` and of period one in time, and the
reflected structures `J(a, -t)` are `Cⁿ` in the charts. These are the data at a negative end of a
cylinder read through the reflection `(s, t) ↦ (-s, -t)`, in which it is a positive end. -/
theorem contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg {m n : WithTop ℕ∞}
    {K : ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m (uncurry K))
    (hKper : Periodic K 1) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {a : ℝ} (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (a, z.2))
      (univ ×ˢ (extChartAt I α).target)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m (uncurry fun t x ↦ -K (-t) x) ∧
      Periodic (fun t x ↦ -K (-t) x) 1 ∧
      ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α fun t ↦ J (a, -t))
        (univ ×ˢ (extChartAt I α).target) :=
  ⟨(hK.comp (contDiff_neg.contMDiff.prodMap contMDiff_id)).neg, hKper.comp_neg.comp Neg.neg,
    fun α ↦ contDiffOn_almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J (a, z.2))
      (f := fun t ↦ ((0 : ℝ), -t)) (hJ α) (contDiff_const.prodMk contDiff_neg)
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩⟩

end TauCeti.Floer
