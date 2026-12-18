/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Normalized
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
import TauCeti.Geometry.Manifold.Riemannian.Interval.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Time reparametrizations of Hamiltonian isotopies and collared Hamiltonian paths

Let `σ` be a two-form on a manifold `M`, for instance a symplectic form, and let `φ_t` be a smooth
diffeotopy with a Hamiltonian `F` read along the motion (`TauCeti.Diffeotopy.HasHamiltonian`):
`σ_{φ_t x}(∂ₜ φ_t x, dφ_t v) = -d(F_t)_x(v)`. A smooth map `ρ` of the unit interval reparametrizes
`φ_t` in time to `ψ_t = φ_{ρ t} ∘ φ_{ρ 0}⁻¹` (`TauCeti.Diffeotopy.reparam`). By the chain rule
`∂ₜ ψ_t = ρ'(t) (∂_s φ_s)_{s = ρ t} ∘ φ_{ρ 0}⁻¹`, so

`(x, t) ↦ ρ'(t) F (φ_{ρ 0}⁻¹ x, ρ t)`

is a Hamiltonian of `ψ_t` (`TauCeti.Diffeotopy.HasHamiltonian.reparam`). Here the speed `ρ'(t)` is
the derivative of the real values of `ρ` along the unit tangent vector `1` of the interval, so
that `dρ_t(1) = ρ'(t) • 1`, a smooth function of `t`. When `ρ 0 = 0` and `F` has integral zero
over every connected component at every time, so does the new Hamiltonian
(`TauCeti.Diffeotopy.HasNormalizedHamiltonian.reparam`). No compactness of `M` and no
nondegeneracy or closedness of `σ` are needed for these formulas.

Hence Hamiltonian diffeotopies are closed under reparametrization
(`TauCeti.Diffeotopy.IsHamiltonian.reparam`), time reversal `φ_{1 - t} ∘ φ₁⁻¹`
(`TauCeti.Diffeotopy.IsHamiltonian.reverse`) and stationary-time concatenation
(`TauCeti.Diffeotopy.IsHamiltonian.concat`). Reparametrizing by a map fixing `0` and `1` and
constant near both ends (`TauCeti.collaredFirstHalf`) makes any Hamiltonian diffeotopy
*collared*, stationary near both time ends (`TauCeti.Diffeotopy.IsCollared`), without changing
its final map or its homotopy class relative to the ends
(`TauCeti.Diffeotopy.IsHamiltonian.exists_isCollared`).

The Hamiltonian group `Ham(M, σ)` (`TauCeti.SmoothForm.hamiltonianGroup`) is defined through all
Hamiltonian diffeotopies. On a compact manifold it is equally the group of time-one maps of
smooth Hamiltonian isotopies from the identity which have time-end collars and componentwise
normalized Hamiltonians
(`TauCeti.SmoothForm.mem_hamiltonianGroup_iff_exists_isCollared_hasNormalizedHamiltonian`). In
particular these collared time-one maps form a subgroup, normal in the group of diffeomorphisms
preserving `σ` (`TauCeti.SmoothForm.normal_hamiltonianGroup_subgroupOf_diffeomorphStabilizer`).

## Main results

* `TauCeti.Diffeotopy.HasHamiltonian.reparam`: the Hamiltonian of a reparametrized diffeotopy.
* `TauCeti.Diffeotopy.HasNormalizedHamiltonian.reparam`: reparametrizations fixing `0` preserve
  the componentwise normalization.
* `TauCeti.Diffeotopy.IsHamiltonian.reparam`, `TauCeti.Diffeotopy.IsHamiltonian.reverse`,
  `TauCeti.Diffeotopy.IsHamiltonian.concat`: reparametrizations, reversals and concatenations of
  Hamiltonian diffeotopies are Hamiltonian.
* `TauCeti.Diffeotopy.IsHamiltonian.exists_isCollared`: every Hamiltonian diffeotopy is homotopic
  relative to the ends to a collared Hamiltonian diffeotopy.
* `TauCeti.SmoothForm.mem_hamiltonianGroup_iff_exists_isCollared_hasNormalizedHamiltonian`: the
  Hamiltonian group through collared paths with normalized Hamiltonians.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Section 3.1 (the group of Hamiltonian diffeomorphisms).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {σ : SmoothForm J M ℝ 2} {Φ Ψ : Diffeotopy J ∞ M}
  {F : M × unitInterval → ℝ}

/-- **Hamiltonians of a reparametrized diffeotopy.** If `F` is a Hamiltonian of `φ_t`, read along
the motion, then for every smooth map `ρ` of the unit interval the reparametrization
`φ_{ρ t} ∘ φ_{ρ 0}⁻¹` has the Hamiltonian `(x, t) ↦ ρ'(t) F (φ_{ρ 0}⁻¹ x, ρ t)`, where
`ρ'(t) = dρ_t(1)` is the speed of `ρ` read in `ℝ`. The map `ρ` need not fix the ends of the
interval, nor be monotone. -/
theorem HasHamiltonian.reparam (h : Φ.HasHamiltonian σ F)
    (ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) :
    (Φ.reparam ρ).HasHamiltonian σ (fun p ↦
      mvfderiv (𝓡∂ 1) (fun s ↦ (ρ s : ℝ)) p.2 1 * F ((Φ.timeSlice (ρ 0)).symm p.1, ρ p.2)) := by
  set g := (Φ.timeSlice (ρ 0)).symm
  set c : unitInterval → ℝ := fun t ↦ mvfderiv (𝓡∂ 1) (fun s ↦ (ρ s : ℝ)) t 1
  have hk : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (Prod.map g ρ) :=
    g.contMDiff.prodMap ρ.contMDiff
  have hG : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun p : M × unitInterval ↦ c p.2 * F (g p.1, ρ p.2) :=
    ((((contMDiff_subtypeVal_Icc.comp ρ.contMDiff).contMDiff_mvfderiv_apply (by simp)).comp
      contMDiff_one_tangentSpace_Icc).comp contMDiff_snd).mul (h.contMDiff.comp hk)
  refine hasHamiltonian_iff.2 ⟨hG, fun p v ↦ ?_⟩
  obtain ⟨x, t⟩ := p
  have hgd : MDifferentiableAt J J g x := g.contMDiff.mdifferentiableAt (by simp)
  have hρd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) ρ t := ρ.contMDiff.mdifferentiableAt (by simp)
  -- The motion of the reparametrization is the motion of `φ` after `(x, t) ↦ (g x, ρ t)`.
  have hcyl : (Φ.reparam ρ).cylinderMap = Φ.cylinderMap ∘ Prod.map g ρ :=
    funext fun q ↦ by simp [g, symm_timeSlice_apply]
  -- Its differential sends `∂ₜ` to `ρ'(t) ∂ₜ` and a spatial vector `(v, 0)` to `(dg v, 0)`.
  -- After `mfderiv_prodMap`, both are compared componentwise with `Prod.ext`: the tangent space of
  -- `M × unitInterval` is the product of the tangent spaces, with componentwise scalar
  -- multiplication, and `ContinuousLinearMap.prodMap` acts componentwise, all by definition.
  have hD₀ : mfderiv (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) (Prod.map g ρ) (x, t)
      (((0 : E), (1 : TangentSpace (𝓡∂ 1) t)) : TangentSpace (J.prod (𝓡∂ 1)) (x, t)) =
        c t • (((0 : E), (1 : TangentSpace (𝓡∂ 1) (ρ t))) :
          TangentSpace (J.prod (𝓡∂ 1)) (g x, ρ t)) := by
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (ρ t) :=
      (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
    rw [mfderiv_prodMap hgd hρd]
    -- A tangent vector `w` of the interval is `ι'(w) • 1` for the inclusion `ι` into `ℝ`, and
    -- `ι'(dρ_t 1) = ρ'(t)` by the chain rule.
    exact Prod.ext ((map_zero (mfderiv J J g x)).trans (smul_zero (c t)).symm)
      ((eq_mvfderiv_subtypeVal_smul_one_Icc (ρ t) _).trans
        (congrArg (· • (1 : TangentSpace (𝓡∂ 1) (ρ t))) (mvfderiv_comp_apply t hval hρd 1).symm))
  have hD₁ : mfderiv (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) (Prod.map g ρ) (x, t)
      ((v, (0 : EuclideanSpace ℝ (Fin 1))) : TangentSpace (J.prod (𝓡∂ 1)) (x, t)) =
        ((mfderiv J J g x v, (0 : EuclideanSpace ℝ (Fin 1))) :
          TangentSpace (J.prod (𝓡∂ 1)) (g x, ρ t)) := by
    rw [mfderiv_prodMap hgd hρd]
    exact Prod.ext rfl (map_zero (mfderiv (𝓡∂ 1) (𝓡∂ 1) ρ t))
  rw [hcyl, mpullback_comp (hk.mdifferentiable (by simp))
    (Φ.contMDiff_cylinderMap.mdifferentiable (by simp))]
  refine (mpullback_apply_pair _ _ _ _ _).trans ?_
  rw [hD₀, hD₁]
  refine (ContinuousAlternatingMap.cons_smul _ _ _ _).trans ?_
  -- Along `(v, 0)` the derivative of the new Hamiltonian is `ρ'(t)` times that of
  -- `y ↦ F (g y, ρ t)`, which the chain rule and the defining identity of `F` compute.
  have hFt : MDifferentiableAt J 𝓘(ℝ) (fun z ↦ F (z, ρ t)) (g x) :=
    (h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hR : mvfderiv (J.prod (𝓡∂ 1)) (fun p : M × unitInterval ↦ c p.2 * F (g p.1, ρ p.2))
      (x, t) (v, (0 : EuclideanSpace ℝ (Fin 1))) =
        c t * mvfderiv (J.prod (𝓡∂ 1)) F (g x, ρ t)
          (mfderiv J J g x v, (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine ((hG.mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
      (p := (x, t)) (v := (v, 0)) rfl).trans (Eq.trans ?_ (congrArg (c t * ·)
        ((h.contMDiff.mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
          (p := (g x, ρ t)) (v := (mfderiv J J g x v, 0)) rfl).symm))
    have hcF := mvfderiv_const_smul (𝕜 := ℝ) (R := ℝ) (hFt.comp x hgd) (c t)
    exact (DFunLike.congr_fun hcF v).trans
      (congrArg (c t * ·) (mvfderiv_comp_apply x hFt hgd v))
  exact (congrArg (c t • ·) (h.mpullback_cylinderMap_apply (g x, ρ t) _)).trans
    ((smul_neg _ _).trans (congrArg Neg.neg hR.symm))

/-- **Reparametrizations of Hamiltonian diffeotopies are Hamiltonian.** -/
theorem IsHamiltonian.reparam (hΦ : Φ.IsHamiltonian σ)
    (ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) : (Φ.reparam ρ).IsHamiltonian σ := by
  obtain ⟨hΦσ, F, hF⟩ := isHamiltonian_iff.1 hΦ
  exact isHamiltonian_iff.2 ⟨mem_sliceSubgroup.1
    (reparam_mem_sliceSubgroup (mem_sliceSubgroup.2 hΦσ) ρ), _, hF.reparam ρ⟩

/-- **The reversal of a Hamiltonian diffeotopy is Hamiltonian**: if `φ_t` is Hamiltonian, so is
`φ_{1 - t} ∘ φ₁⁻¹`, which runs from the identity to `φ₁⁻¹`. -/
theorem IsHamiltonian.reverse (hΦ : Φ.IsHamiltonian σ) : Φ.reverse.IsHamiltonian σ := by
  rw [reverse_def]
  exact hΦ.reparam _

/-- **Concatenations of Hamiltonian diffeotopies are Hamiltonian**: running through `φ_t` and
then through `ψ_t` after `φ₁`, at double speed and stationary near the seam, is a Hamiltonian
diffeotopy from the identity to `ψ₁ ∘ φ₁`. -/
theorem IsHamiltonian.concat (hΦ : Φ.IsHamiltonian σ) (hΨ : Ψ.IsHamiltonian σ) :
    (Φ.concat Ψ le_rfl).IsHamiltonian σ := by
  rw [concat_def]
  exact (hΦ.reparam _).trans (hΨ.reparam _)

/-- **Hamiltonian diffeotopies can be collared.** Every Hamiltonian diffeotopy `φ_t` is homotopic
relative to both time ends, so with the same final map, to a Hamiltonian diffeotopy which is
stationary near both ends: its reparametrization by a map of the interval fixing `0` and `1` and
constant near both of them. -/
theorem IsHamiltonian.exists_isCollared (hΦ : Φ.IsHamiltonian σ) :
    ∃ Ψ : Diffeotopy J ∞ M, Ψ.IsCollared ∧ Ψ.IsHamiltonian σ ∧ Ψ.Homotopic Φ := by
  have h₀ := collaredFirstHalf_zero (n := ∞) le_rfl
  have h₁ := collaredFirstHalf_one (n := ∞) le_rfl
  refine ⟨_, isCollared_reparam_iff.2 ⟨?_, ?_⟩, hΦ.reparam _, Φ.reparam_homotopic h₀ h₁⟩
  · exact (collaredFirstHalf_eventually_eq_zero le_rfl).mono fun t ht ↦ by rw [ht, h₀]
  · exact (collaredFirstHalf_eventually_eq_one le_rfl).mono fun t ht ↦ by rw [ht, h₁]

variable [MeasurableSpace M] {μ : Measure M}

/-- **Normalized Hamiltonians of a reparametrized diffeotopy.** If `F` is a normalized Hamiltonian
of `φ_t` and `ρ 0 = 0`, then `(x, t) ↦ ρ'(t) F (x, ρ t)` is a normalized Hamiltonian of the
reparametrization `φ_{ρ t}`, where `ρ'(t) = dρ_t(1)` is the speed of `ρ` read in `ℝ`. -/
theorem HasNormalizedHamiltonian.reparam (hF : Φ.HasNormalizedHamiltonian μ σ F)
    {ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯} (h₀ : ρ 0 = 0) :
    (Φ.reparam ρ).HasNormalizedHamiltonian μ σ
      (fun p ↦ mvfderiv (𝓡∂ 1) (fun s ↦ (ρ s : ℝ)) p.2 1 * F (p.1, ρ p.2)) := by
  refine hasNormalizedHamiltonian_iff.2 ⟨?_, fun x t ↦ ?_⟩
  · -- Since `ρ 0 = 0`, the map `φ_{ρ 0}⁻¹` in the general formula is the identity.
    convert hF.hasHamiltonian.reparam ρ using 4
    simp [h₀]
  · -- The speed `ρ'(t)` is constant in space. The unit vector it is evaluated on has a type
    -- mentioning the integration variable, so the constant is moved out of the integral in the
    -- hypothesis rather than in the goal.
    have h := congrArg (mvfderiv (𝓡∂ 1) (fun s ↦ (ρ s : ℝ)) t 1 * ·)
      (hF.setIntegral_connectedComponent x (ρ t))
    rw [mul_zero, ← integral_const_mul] at h
    exact h

end Diffeotopy

namespace SmoothForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {σ : SmoothForm J M ℝ 2}

/-- **The Hamiltonian group through collared paths with normalized Hamiltonians.** On a compact
manifold, a diffeomorphism lies in the Hamiltonian group `Ham(M, σ)` exactly when it is the
time-one map of a diffeotopy from the identity which is stationary near both time ends, preserves
`σ` at every time, and has a Hamiltonian with integral zero for `μ` over every connected component
at every time. -/
theorem mem_hamiltonianGroup_iff_exists_isCollared_hasNormalizedHamiltonian
    {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ hamiltonianGroup σ ↔ ∃ Φ : Diffeotopy J ∞ M, Φ.IsCollared ∧
      (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧
        (∃ F, Φ.HasNormalizedHamiltonian μ σ F) ∧ Φ.final = φ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨Φ, _, hΦ⟩ ↦
    (mem_hamiltonianGroup_iff_exists_hasNormalizedHamiltonian μ).2 ⟨Φ, hΦ⟩⟩
  obtain ⟨Φ, hΦ, rfl⟩ := mem_hamiltonianGroup.1 hφ
  obtain ⟨Ψ, hc, hΨ, hhom⟩ := hΦ.exists_isCollared
  obtain ⟨hΨσ, hF⟩ := (Diffeotopy.isHamiltonian_iff_exists_hasNormalizedHamiltonian (μ := μ)).1 hΨ
  exact ⟨Ψ, hc, hΨσ, hF, hhom.final_eq⟩

end SmoothForm

end TauCeti
