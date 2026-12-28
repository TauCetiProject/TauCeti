/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.Analysis.PDE.SymmetricEnergy
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The whole-space equation with a zero-order shift

Let `ι` be a finite index type and write `ℝ^ι` for `EuclideanSpace ℝ ι`. Let `a` be a
measurable coefficient matrix on `ℝ^ι`, uniformly elliptic with constants
`λ, Λ`, not necessarily symmetric, and let `κ > 0`. This file treats the weak formulation of

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` in `ℝ^ι`,

namely `∫ ⟨a ∇u, ∇φ⟩ + κ ∫ u φ = ∫ f φ + ∫ ⟨G, ∇φ⟩` for every test function `φ`, with
`f, G ∈ L²`.

* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_pos`: the equation has
  exactly one solution in `H¹(ℝ^ι)`. The zero-order term makes the energy form coercive on
  `H¹(ℝ^ι)`, so this is Lax–Milgram. It is the whole-space counterpart of
  `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`.
  `TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_forall_energyFormH1_eq_of_pos` is the same
  statement for coefficients that are uniformly elliptic in the almost-everywhere
  inverse-coercive sense.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_integral`: against a test function `φ`, the shifted
  energy form is `∫ ⟨∇φ, a ∇u⟩ + κ u φ`.
* `TauCeti.PDE.forall_energyFormH1_zero_zero_eq_of_shift`: tested against test functions, the
  shifted equation is the unshifted one with the scalar datum `f - κ u`.
* `TauCeti.PDE.forall_energyFormH1_eq_dirichletForcing_add_divergenceForcing`: a solution against
  test functions solves the equation against all of `H¹(ℝ^ι)`, with the right side written
  as `TauCeti.PDE.dirichletForcing` plus `TauCeti.PDE.divergenceForcing`;
  `TauCeti.PDE.forall_energyFormH1_eq_integral_mul_add_integral_inner` writes it as the integrals
  `∫ f v + ∫ ⟨G, ∇v⟩`.
* `TauCeti.PDE.integral_mul_add_integral_inner_eq_of_forall_transpose`: reciprocity between a
  solution and a solution of the adjoint equation, whose principal coefficient is `aᵀ`. Testing
  each equation with the other solution gives `∫ g u + ∫ ⟨H, ∇u⟩ = ∫ f w + ∫ ⟨G, ∇w⟩`, so bounds
  on adjoint solutions bound the solutions by duality.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sq_add_mul_norm_value_sq_le_of_shift` and
  `TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_two_le`: the energy
  inequality and the energy estimate
  `‖∇u‖_{L²} + √κ ‖u‖_{L²} ≤ 2 / min λ 1 · (‖G‖_{L²} + κ^{-1/2} ‖f‖_{L²})`, for every `κ > 0`.
* `TauCeti.PDE.energyFormH1_top_smul_shift_eq_of_eq`: multiplying `a`, `κ`, `f` and `G` by the same
  scalar preserves the weak solutions of the shifted equation.
* `TauCeti.PDE.IsUniformlyEllipticAE.mul_norm_gradient_sq_add_mul_norm_value_sq_le_of_shift` and
  `TauCeti.PDE.IsUniformlyEllipticAE.eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_two_le`: the same
  energy inequality and an energy estimate for coefficients which are only elliptic in the
  almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`). The energy
  estimate is stated in the normalized form
  `‖∇u‖_{L²} + (κ / λ)^{1/2} ‖u‖_{L²} ≤ 2 (‖G‖_{L²} / λ + (κ λ)^{-1/2} ‖f‖_{L²})`, with an
  absolute constant.

Regularity of the solution on `ℝ^{n+1}`, for coefficients of small mean oscillation and data
also in `Lᵖ`, is in
`TauCeti/Analysis/PDE/Regularity/VanishingMeanOscillation/ZeroOrderShift/Basic.lean`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι]

/-- On the whole space, the shifted energy form of `w ∈ H¹(ℝ^ι)` against a test function `φ` is
`∫ ⟨∇φ, a ∇w⟩ + κ w φ`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_integral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (κ : ℝ)
    (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ)) :
    energyFormH1 a 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x, (matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient w x) +
        κ * W1p.value w x * φ x) := by
  rw [energyFormH1_def]
  simp only [Opens.coe_top, Measure.restrict_univ]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ,
    W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x h1 h2
  simp [energyIntegrand_apply, jetField_apply, massForm_apply, h1, h2]

/-- The shifted equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` on `ℝ^ι`, tested against test
functions, is the unshifted equation with the scalar datum `f - κ u`. -/
theorem forall_energyFormH1_zero_zero_eq_of_shift
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {κ : ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι))))
    {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x in (⊤ : Opens (EuclideanSpace ℝ ι)),
          ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume +
        ∫ x in (⊤ : Opens (EuclideanSpace ℝ ι)),
          (f x - κ * W1p.value u x) * φ x ∂volume := by
  have hu2 := W1p.memLp_value u
  have hφ2 : MemLp (φ : EuclideanSpace ℝ ι → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hsplit := energyFormH1_eq_energyFormH1_zero_add_setIntegral (b := 0) hcoeff
    (memLp_top_const κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hval : ∫ x in (⊤ : Opens (EuclideanSpace ℝ ι)),
      κ * W1p.value u x * W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x =
        ∫ x, κ * W1p.value u x * φ x := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_top_ae φ).mono
      fun x hx => congrArg (κ * W1p.value u x * ·) hx)
  have hsub : ∫ x, (f x - κ * W1p.value u x) * φ x =
      (∫ x, f x * φ x) - ∫ x, κ * W1p.value u x * φ x :=
    (integral_congr_ae (ae_of_all _ fun x => sub_mul _ _ _)).trans
      (integral_sub (hf.integrable_mul hφ2) ((hu2.const_mul κ).integrable_mul hφ2))
  have h := hu φ
  simp only [Opens.coe_top, Measure.restrict_univ] at hsplit hval ⊢
  rw [hsub]
  linarith

/-- The shifted equation tested against test functions holds against all of `H¹(ℝ^ι)`, in
the form of `TauCeti.PDE.UniformlyEllipticOn.eLpNorm_value_le_of_forall_energyFormH1_eq`. -/
theorem forall_energyFormH1_eq_dirichletForcing_add_divergenceForcing
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {κ : ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι))))
    {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hfT : MemLp f 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))))
    (hGT : MemLp G 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))))
    (hu' : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x in (⊤ : Opens (EuclideanSpace ℝ ι)),
            ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume +
          ∫ x in (⊤ : Opens (EuclideanSpace ℝ ι)),
            (f x - κ * W1p.value u x) * φ x ∂volume)
    (v : W1p0 volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2) :
    energyFormH1 a 0 (fun _ => κ) u (v : W1p volume ⊤ 2) =
      dirichletForcing hfT.toLp v + divergenceForcing (-hGT.toLp) v := by
  have hκuT : MemLp (fun x => κ * W1p.value u x) 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (W1p.memLp_value u).const_mul κ
  have hGT0 : MemLp (fun x => G x - 0) 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))) := by
    simpa only [sub_zero] using hGT
  have h1 := forall_energyFormH1_restrictL_eq_inner_add_inner le_rfl hcoeff hu' hGT0
    (hfT.sub hκuT) v
  rw [W1p.restrictL_self, MemLp.toLp_congr hGT0 hGT (ae_of_all _ fun x => sub_zero (G x))] at h1
  have hsubLp : MemLp.toLp (fun x => f x - κ * W1p.value u x) (hfT.sub hκuT) =
      hfT.toLp - hκuT.toLp := MemLp.toLp_sub hfT hκuT
  have hκint : ⟪hκuT.toLp, W1p.value (v : W1p volume ⊤ 2)⟫_ℝ =
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι)),
        κ * W1p.value u x * W1p.value (v : W1p volume ⊤ 2) x := by
    rw [L2.inner_def]
    exact integral_congr_ae (hκuT.coeFn_toLp.mono fun x hx => by
      simp only [hx, RCLike.inner_apply, conj_trivial]
      ring)
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral (b := 0) hcoeff (memLp_top_const κ), h1,
    dirichletForcing_apply, divergenceForcing_apply, inner_neg_left, neg_neg, hsubLp,
    inner_sub_left, hκint]
  ring

/-- A solution of the shifted equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` on `ℝ^ι` against test
functions solves it against every `v ∈ H¹(ℝ^ι)`:

`∫ ⟨a ∇u, ∇v⟩ + κ ∫ u v = ∫ f v + ∫ ⟨G, ∇v⟩`. -/
theorem forall_energyFormH1_eq_integral_mul_add_integral_inner
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {κ : ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι))))
    {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 volume) (hG : MemLp G 2 volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume)
    (v : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2) :
    energyFormH1 a 0 (fun _ => κ) u v =
      ∫ x, f x * W1p.value v x ∂volume + ∫ x, ⟪G x, W1p.gradient v x⟫_ℝ ∂volume := by
  have hfT : MemLp f 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf
  have hGT : MemLp G 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hG
  rw [forall_energyFormH1_eq_dirichletForcing_add_divergenceForcing hcoeff hfT hGT
    (forall_energyFormH1_zero_zero_eq_of_shift hcoeff hf hu)
    ⟨v, W1p.mem_w1p0Submodule_top (by norm_num) v⟩, dirichletForcing_apply_eq_setIntegral,
    divergenceForcing_apply_eq_neg_setIntegral, ← integral_neg]
  have hf1 := hfT.coeFn_toLp
  have hneg := (Lp.coeFn_neg hGT.toLp).trans hGT.coeFn_toLp.neg
  simp only [Opens.coe_top, Measure.restrict_univ] at hf1 hneg ⊢
  congr 1
  · exact integral_congr_ae (hf1.mono fun x hx => by simp only [hx])
  · exact integral_congr_ae (hneg.mono fun x hx => by
      simp only [hx, Pi.neg_apply, inner_neg_left, neg_neg])

open Matrix in
/-- **Reciprocity for the whole-space equation with a zero-order shift.** Let `u ∈ H¹(ℝ^ι)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` and let `w ∈ H¹(ℝ^ι)` solve the adjoint equation
`-∂ᵢ((aᵀ)ⁱʲ ∂ⱼw) + κ w = g - div H`, both weakly, with data in `L²(ℝ^ι)` and essentially bounded
coefficients. Then

`∫ g u + ∫ ⟨H, ∇u⟩ = ∫ f w + ∫ ⟨G, ∇w⟩`,

both sides being `∫ ⟨a ∇u, ∇w⟩ + κ ∫ u w`. Bounds on adjoint solutions in terms of `(g, H)` thus
bound the pairings of `u` and `∇u` by duality. -/
theorem integral_mul_add_integral_inner_eq_of_forall_transpose
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {κ : ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι))))
    {u w : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 volume) (hG : MemLp G 2 volume)
    (hg : MemLp g 2 volume) (hH : MemLp H 2 volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume)
    (hw : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 (fun x => (a x)ᵀ) 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, g x * φ x ∂volume +
          ∫ x, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume) :
    ∫ x, g x * W1p.value u x ∂volume + ∫ x, ⟪H x, W1p.gradient u x⟫_ℝ ∂volume =
      ∫ x, f x * W1p.value w x ∂volume + ∫ x, ⟪G x, W1p.gradient w x⟫_ℝ ∂volume := by
  rw [← forall_energyFormH1_eq_integral_mul_add_integral_inner
      (memLp_energyIntegrand_zero_drift_transpose (c := fun _ => 0) hcoeff) hg hH hw u,
    ← forall_energyFormH1_eq_integral_mul_add_integral_inner hcoeff hf hG hu w, energyFormH1_def,
    energyFormH1_def]
  -- The adjoint form `aᵀ(w, u)` is `a(u, w)`.
  exact integral_congr_ae (ae_of_all _ fun x => by
    simpa only [Pi.zero_apply] using energyIntegrand_zero_drift_transpose_apply (a x) κ
      (jetField w x) (jetField u x))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- On a test function `φ`, the functional `v ↦ ∫ f v + ∫ ⟪G, ∇v⟫` of the shifted equation on
`ℝ^ι`, in the form of
`TauCeti.PDE.UniformlyEllipticOn.eLpNorm_value_le_of_forall_energyFormH1_eq`, is
`∫ f φ + ∫ ⟪G, ∇φ⟫`. -/
private theorem dirichletForcing_add_divergenceForcing_ofTestFunctionₗ
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hfT : MemLp f 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))))
    (hGT : MemLp G 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ)) :
    (dirichletForcing hfT.toLp + divergenceForcing (-hGT.toLp))
        ⟨W1p.ofTestFunctionₗ volume ⊤ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ =
      ∫ x, f x * φ x ∂volume +
        ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume := by
  rw [add_apply, dirichletForcing_apply_eq_setIntegral, divergenceForcing_apply_eq_neg_setIntegral,
    ← integral_neg]
  simp only [Opens.coe_top, Measure.restrict_univ]
  congr 1
  · refine integral_congr_ae ?_
    have hf1 := hfT.coeFn_toLp
    simp only [Opens.coe_top, Measure.restrict_univ] at hf1
    filter_upwards [hf1, W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ]
      with x hx hφx
    rw [hx, hφx]
  · refine integral_congr_ae ?_
    have hneg := (Lp.coeFn_neg hGT.toLp).trans hGT.coeFn_toLp.neg
    simp only [Opens.coe_top, Measure.restrict_univ] at hneg
    filter_upwards [hneg, W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ]
      with x hx hgx
    rw [hx, hgx, Pi.neg_apply, inner_neg_left, neg_neg]

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- **Existence and uniqueness for the whole-space equation with a zero-order shift.** Let `a` be
a measurable coefficient matrix on `ℝ^ι = EuclideanSpace ℝ ι`, uniformly elliptic with constants
`λ, Λ`, not necessarily symmetric, and let `κ > 0`. For all `f ∈ L²(ℝ^ι)` and `G ∈ L²(ℝ^ι; ℝ^ι)`
there is exactly one `u ∈ H¹(ℝ^ι)` solving

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

weakly, that is `∫ ⟨a ∇u, ∇φ⟩ + κ ∫ u φ = ∫ f φ + ∫ ⟨G, ∇φ⟩` for every test function `φ`. The
zero-order term makes the energy form coercive on `H¹(ℝ^ι)`, so this is Lax–Milgram. On
`ℝ^{n+1}`, for coefficients of small mean oscillation and data also in `Lᵖ`, `2 < p < ∞`, the
solution lies in `W^{1,p}(ℝ^{n+1})`
(`TauCeti.PDE.exists_memLp_gradient_and_memLp_value_of_vmoModulus_le`). -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_pos [DecidableEq ι]
    {lam Lam κ : ℝ}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) (ham : AEStronglyMeasurable a volume)
    (hκ : 0 < κ) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hG : MemLp G 2 volume) (hf : MemLp f 2 volume) :
    ∃! u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2,
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
        energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
          ∫ x, f x * φ x ∂volume +
            ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume := by
  set T := (⊤ : Opens (EuclideanSpace ℝ ι))
  have hT : (T : Set (EuclideanSpace ℝ ι)) = univ := Opens.coe_top
  have hfT : MemLp f 2 (volume.restrict (T : Set (EuclideanSpace ℝ ι))) := by
    rwa [hT, Measure.restrict_univ]
  have hGT : MemLp G 2 (volume.restrict (T : Set (EuclideanSpace ℝ ι))) := by
    rwa [hT, Measure.restrict_univ]
  have hellT : UniformlyEllipticOn (T : Set (EuclideanSpace ℝ ι)) a lam Lam :=
    hell.mono_set (subset_univ _)
  have hb : ∀ x ∈ (T : Set (EuclideanSpace ℝ ι)),
      ‖(0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x‖ ≤ 0 :=
    fun _ _ => by simp
  have hc : ∀ x ∈ (T : Set (EuclideanSpace ℝ ι)),
      ‖(fun _ : EuclideanSpace ℝ ι => κ) x‖ ≤ κ :=
    fun _ _ => (Real.norm_of_nonneg hκ.le).le
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := fun _ => κ) hellT.upper_nonneg
    ham.restrict aestronglyMeasurable_zero aestronglyMeasurable_const
    (fun _ hx eta xi => hellT.upper_bound hx eta xi) hb hc
  have hB := hellT.isCoercive_energyFormH1L0_of_mass_lower_bound (b := 0) (c := fun _ => κ)
    ham.restrict aestronglyMeasurable_zero aestronglyMeasurable_const hb hc (fun _ _ => le_rfl)
    (by rw [zero_pow two_ne_zero]; exact mul_pos (mul_pos four_pos hellT.pos) hκ) hcoeff
  obtain ⟨w, hw, hwu⟩ := hB.existsUnique_forall_eq
    (dirichletForcing hfT.toLp + divergenceForcing (-hGT.toLp))
  simp only [energyFormH1L0_apply] at hw hwu
  refine ⟨(w : W1p volume T 2), fun φ => ?_, fun u hu => ?_⟩
  · -- The Lax–Milgram solution solves the equation against test functions.
    rw [← dirichletForcing_add_divergenceForcing_ofTestFunctionₗ hfT hGT φ]
    exact hw ⟨W1p.ofTestFunctionₗ volume ⊤ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  · -- A solution against test functions solves the equation against `H¹(ℝ^ι)`.
    have hcoeff₀ := (hell.mono_set (subset_univ _)).memLp_energyIntegrand_zero_zero
      (Omega := T) ham.restrict
    have h := forall_energyFormH1_eq_dirichletForcing_add_divergenceForcing hcoeff₀ hfT hGT
      (forall_energyFormH1_zero_zero_eq_of_shift hcoeff₀ hf hu)
    exact congrArg Subtype.val (hwu ⟨u, W1p.mem_w1p0Submodule_top (by norm_num) u⟩ fun v => by
      rw [h v, add_apply])

/-- **Existence and uniqueness for the whole-space equation with a zero-order shift under
inverse-coercive ellipticity.** Let `a` be a measurable coefficient matrix on
`ℝ^ι = EuclideanSpace ℝ ι`, uniformly elliptic in the inverse-coercive sense with constants `λ, Λ`,
not necessarily symmetric, and let `κ > 0`. For all `f ∈ L²(ℝ^ι)` and `G ∈ L²(ℝ^ι; ℝ^ι)` there is
exactly one `u ∈ H¹(ℝ^ι)` solving

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

weakly, that is `∫ ⟨a ∇u, ∇φ⟩ + κ ∫ u φ = ∫ f φ + ∫ ⟨G, ∇φ⟩` for every test function `φ`. The
field `a` agrees almost everywhere with one satisfying the operator bounds with the same constants
(`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`), so this is
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_pos` applied to it. -/
theorem IsUniformlyEllipticAE.existsUnique_forall_energyFormH1_eq_of_pos [DecidableEq ι]
    {lam Lam κ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (h : IsUniformlyEllipticAE volume univ a lam Lam) (ha : AEStronglyMeasurable a volume)
    (hκ : 0 < κ) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hG : MemLp G 2 volume) (hf : MemLp f 2 volume) :
    ∃! u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2,
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
        energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
          ∫ x, f x * φ x ∂volume +
            ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume := by
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  rw [Measure.restrict_univ] at hab
  simpa only [energyFormH1_congr_ae (ae_restrict_of_ae hab) .rfl .rfl] using
    hb.existsUnique_forall_energyFormH1_eq_of_pos (ha.congr hab) hκ hG hf

/-- On `ℝ^ι`, the `L²` seminorm of the gradient of `u ∈ H¹(ℝ^ι)` is the `ENNReal` form of its
norm in `L²`. -/
private theorem eLpNorm_gradient_eq_ofReal_norm_of_top
    (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2) :
    eLpNorm (W1p.gradient u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 volume =
      ENNReal.ofReal ‖W1p.gradient u‖ := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (Lp.eNorm_def (W1p.gradient u)).symm.trans (ofReal_norm (W1p.gradient u)).symm

/-- On `ℝ^ι`, the `L²` seminorm of `u ∈ H¹(ℝ^ι)` is the `ENNReal` form of its norm in `L²`. -/
private theorem eLpNorm_value_eq_ofReal_norm_of_top
    (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2) :
    eLpNorm (W1p.value u : EuclideanSpace ℝ ι → ℝ) 2 volume = ENNReal.ofReal ‖W1p.value u‖ := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (Lp.eNorm_def (W1p.value u)).symm.trans (ofReal_norm (W1p.value u)).symm

/-- **The energy inequality for the whole-space equation with a zero-order shift.** Let `a` be
measurable and uniformly elliptic with constants `λ, Λ` on `ℝ^ι`. Testing the shifted equation
`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` with its solution `u ∈ H¹(ℝ^ι)` gives

`λ ‖∇u‖² + κ ‖u‖² ≤ ‖f‖ ‖u‖ + ‖G‖ ‖∇u‖`,

all norms in `L²(ℝ^ι)`. -/
theorem UniformlyEllipticOn.mul_norm_gradient_sq_add_mul_norm_value_sq_le_of_shift [DecidableEq ι]
    {lam Lam κ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) (ham : AEStronglyMeasurable a volume)
    {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hG : MemLp G 2 volume) (hf : MemLp f 2 volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume) :
    lam * ‖W1p.gradient u‖ ^ 2 + κ * ‖W1p.value u‖ ^ 2 ≤
      (eLpNorm f 2 volume).toReal * ‖W1p.value u‖ +
        (eLpNorm G 2 volume).toReal * ‖W1p.gradient u‖ := by
  have hellT : UniformlyEllipticOn ((⊤ : Opens (EuclideanSpace ℝ ι)) :
      Set (EuclideanSpace ℝ ι)) a lam Lam := hell.mono_set (subset_univ _)
  have hcoeff := hellT.memLp_energyIntegrand_zero_zero ham.restrict
  have hsplit := energyFormH1_eq_energyFormH1_zero_add_setIntegral (b := 0) hcoeff
    (memLp_top_const κ) u u
  have hlow := hellT.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0)
    (gamma := 0) ham.restrict aestronglyMeasurable_zero (fun _ _ => rfl) (fun _ _ => by simp)
    (fun _ _ => le_rfl) u
  have hmass : ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)),
      κ * W1p.value u x * W1p.value u x = κ * ‖W1p.value u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      ring)
  -- Hölder's inequality, in real form, for the two terms of the right side.
  have hHolder : ∀ {r : ℝ} {A : ℝ≥0∞} {y : ℝ}, A ≠ ⊤ → 0 ≤ y →
      ‖r‖ₑ ≤ A * ENNReal.ofReal y → r ≤ A.toReal * y := fun hA hy h =>
    (Real.le_norm_self _).trans (by
      rw [← toReal_eNorm, ← ENNReal.toReal_ofReal hy, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) h)
  have hfu : ∫ x, f x * W1p.value u x ∂volume ≤ (eLpNorm f 2 volume).toReal * ‖W1p.value u‖ :=
    hHolder hf.eLpNorm_ne_top (norm_nonneg _)
      (eLpNorm_value_eq_ofReal_norm_of_top u ▸ enorm_integral_mul_le)
  have hGu : ∫ x, ⟪G x, W1p.gradient u x⟫_ℝ ∂volume ≤
      (eLpNorm G 2 volume).toReal * ‖W1p.gradient u‖ :=
    hHolder hG.eLpNorm_ne_top (norm_nonneg _)
      (eLpNorm_gradient_eq_ofReal_norm_of_top u ▸ enorm_integral_inner_le)
  have := forall_energyFormH1_eq_integral_mul_add_integral_inner hcoeff hf hG hu u
  linarith

/-- **The energy estimate for the whole-space equation with a zero-order shift.** Let `a` be
measurable and uniformly elliptic with constants `λ, Λ` on `ℝ^ι` and let `κ > 0`. Every solution
`u ∈ H¹(ℝ^ι)` of `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`, with `f, G ∈ L²`, satisfies

`‖∇u‖_{L²} + √κ ‖u‖_{L²} ≤ 2 / min λ 1 · (‖G‖_{L²} + κ^{-1/2} ‖f‖_{L²})`.

This is the case `p = 2` of
`TauCeti.PDE.exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le`,
which needs no condition on the oscillation of `a` or on the size of `κ`. -/
theorem UniformlyEllipticOn.eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_two_le [DecidableEq ι]
    {lam Lam κ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) (ham : AEStronglyMeasurable a volume)
    (hκ : 0 < κ) {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hG : MemLp G 2 volume) (hf : MemLp f 2 volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume) :
    eLpNorm (W1p.gradient u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 volume +
      ENNReal.ofReal √κ * eLpNorm (W1p.value u : EuclideanSpace ℝ ι → ℝ) 2 volume ≤
      (2 / min lam 1).toNNReal *
        (eLpNorm G 2 volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f 2 volume) := by
  have hen := hell.mul_norm_gradient_sq_add_mul_norm_value_sq_le_of_shift ham hG hf hu
  set X := ‖W1p.gradient u‖
  set Y := √κ * ‖W1p.value u‖
  set F := (eLpNorm f 2 volume).toReal / √κ
  set Gn := (eLpNorm G 2 volume).toReal
  have hs := Real.sqrt_pos.2 hκ
  have hm : 0 < min lam 1 := lt_min hell.pos one_pos
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := by positivity
  have hF : 0 ≤ F := by positivity
  have hGn : 0 ≤ Gn := ENNReal.toReal_nonneg
  -- `min λ 1 · (X² + Y²) ≤ F Y + Gn X`, so `min λ 1 · (X + Y)² ≤ 2 (F + Gn) (X + Y)`.
  have hq : min lam 1 * (X ^ 2 + Y ^ 2) ≤ F * Y + Gn * X := by
    have h1 : min lam 1 * X ^ 2 ≤ lam * X ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min lam 1 * Y ^ 2 ≤ κ * ‖W1p.value u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ.le, ← mul_assoc]
      gcongr
      exact mul_le_of_le_one_left hκ.le (min_le_right _ _)
    have h3 : F * Y = (eLpNorm f 2 volume).toReal * ‖W1p.value u‖ := by
      simp only [F, Y]
      field_simp
    nlinarith
  have hXY : X + Y ≤ 2 / min lam 1 * (Gn + F) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    rcases (_root_.add_nonneg hX hY).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      positivity
    · refine le_of_mul_le_mul_right ?_ h0
      nlinarith [sq_nonneg (X - Y)]
  -- Both sides are `ENNReal.ofReal` of the two sides of `hXY`.
  calc _ = ENNReal.ofReal (X + Y) := by
        rw [eLpNorm_gradient_eq_ofReal_norm_of_top, eLpNorm_value_eq_ofReal_norm_of_top,
          ENNReal.ofReal_add hX hY, ENNReal.ofReal_mul hs.le]
    _ ≤ ENNReal.ofReal (2 / min lam 1 * (Gn + F)) := ENNReal.ofReal_le_ofReal hXY
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hGn hF,
          ENNReal.ofReal_toReal hG.eLpNorm_ne_top]
        simp only [F]
        rw [div_eq_inv_mul _ √κ, ENNReal.ofReal_mul (inv_nonneg.2 hs.le),
          ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ENNReal.ofNNReal_toNNReal]

/-- The right side of the shifted estimate for the data `λ⁻¹ f`, `λ⁻¹ G` and the shift `λ⁻¹ κ` is
`‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ}`: for `λ > 0`,

`‖λ⁻¹ G‖_{Lᵖ} + (λ⁻¹ κ)^{-1/2} ‖λ⁻¹ f‖_{Lᵖ} = λ⁻¹ ‖G‖_{Lᵖ} + (κ λ)^{-1/2} ‖f‖_{Lᵖ}`.

This is the arithmetic that turns the shifted estimates at ellipticity constants `1, Λ / λ` into
their forms normalized by `λ`. -/
theorem eLpNorm_inv_smul_add_mul_eLpNorm_inv_smul_eq {α E F : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {p : ℝ≥0∞} {κ lam : ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hlam : 0 < lam)
    (G : α → E) (f : α → F) :
    eLpNorm (lam⁻¹ • G) p μ + ENNReal.ofReal (√(lam⁻¹ * κ))⁻¹ * eLpNorm (lam⁻¹ • f) p μ =
      ENNReal.ofReal lam⁻¹ * eLpNorm G p μ + ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f p μ := by
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))]
  -- `(κ / λ)^{-1/2} λ⁻¹ = (κ λ)^{-1/2}`.
  rw [← mul_inv, Real.sqrt_mul_eq_mul_sqrt_div κ hlam.le, div_eq_inv_mul, mul_comm lam]

/-- Multiplying the whole-space shifted weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` by `t`
gives the weak equation for the coefficients `t a`, the shift `t κ` and the data `t f`, `t G`.
This is how the shifted estimates are divided by the ellipticity constant. -/
theorem energyFormH1_top_smul_shift_eq_of_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {κ : ℝ}
    {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ} (t : ℝ)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ)) :
    energyFormH1 (t • a) 0 (fun _ => t * κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x, (t • f) x * φ x ∂volume +
        ∫ x, ⟪(t • G) x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume := by
  have h := energyFormH1_smul_coefficients_eq_of_eq (Omega := ⊤) (a := a) (c := fun _ => κ)
    (G := G) (f := f) t (by simpa only [Opens.coe_top, Measure.restrict_univ, add_comm] using hu φ)
  simp only [smul_zero, Opens.coe_top, Measure.restrict_univ] at h
  rw [show (t • fun _ => κ) = fun _ : EuclideanSpace ℝ ι => t * κ from
      funext fun _ => smul_eq_mul _ _] at h
  exact h.trans (add_comm _ _)

namespace IsUniformlyEllipticAE

variable [DecidableEq ι] {lam Lam κ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- **The energy inequality for the whole-space equation with a zero-order shift, under
inverse-coercive ellipticity.** Let `a` be measurable and elliptic almost everywhere in the
inverse-coercive sense with constants `λ, Λ`. A solution `u ∈ H¹(ℝ^ι)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` with `f, G ∈ L²` satisfies

`λ ‖∇u‖² + κ ‖u‖² ≤ ‖f‖ ‖u‖ + ‖G‖ ‖∇u‖`,

all norms in `L²(ℝ^ι)`. -/
theorem mul_norm_gradient_sq_add_mul_norm_value_sq_le_of_shift
    (hell : IsUniformlyEllipticAE volume univ a lam Lam) (ham : AEStronglyMeasurable a volume)
    {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hG : MemLp G 2 volume) (hf : MemLp f 2 volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume) :
    lam * ‖W1p.gradient u‖ ^ 2 + κ * ‖W1p.value u‖ ^ 2 ≤
      (eLpNorm f 2 volume).toReal * ‖W1p.value u‖ +
        (eLpNorm G 2 volume).toReal * ‖W1p.gradient u‖ := by
  obtain ⟨a', haa', hell'⟩ := hell.exists_ae_eq_uniformlyEllipticOn
  refine hell'.mul_norm_gradient_sq_add_mul_norm_value_sq_le_of_shift
    (ham.congr (by simpa only [Measure.restrict_univ] using haa')) hG hf fun φ => ?_
  rw [← Opens.coe_top] at haa'
  rw [← hu φ, energyFormH1_congr_ae haa' .rfl .rfl]

/-- **The energy estimate for the whole-space equation with a zero-order shift, under
inverse-coercive ellipticity, normalized by the ellipticity constant.** Let `a` be measurable and
elliptic almost everywhere in the inverse-coercive sense with constants `λ, Λ`, and let `κ > 0`.
Every solution `u ∈ H¹(ℝ^ι)` of `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`, with `f, G ∈ L²`, satisfies

`‖∇u‖_{L²} + (κ / λ)^{1/2} ‖u‖_{L²} ≤ 2 (‖G‖_{L²} / λ + (κ λ)^{-1/2} ‖f‖_{L²})`.

The constant does not depend on `Λ`, and there is no condition on the oscillation of `a` or on the
size of `κ`. -/
theorem eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_two_le
    (hell : IsUniformlyEllipticAE volume univ a lam Lam) (ham : AEStronglyMeasurable a volume)
    (hκ : 0 < κ) {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hG : MemLp G 2 volume) (hf : MemLp f 2 volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume +
          ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume) :
    eLpNorm (W1p.gradient u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 volume +
        ENNReal.ofReal √(κ / lam) *
          eLpNorm (W1p.value u : EuclideanSpace ℝ ι → ℝ) 2 volume ≤
      2 * (ENNReal.ofReal lam⁻¹ * eLpNorm G 2 volume +
        ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f 2 volume) := by
  have hlam := hell.pos
  obtain ⟨a', haa', hell'⟩ := hell.exists_ae_eq_uniformlyEllipticOn
  have ham' := ham.congr (by simpa only [Measure.restrict_univ] using haa')
  rw [← Opens.coe_top] at haa'
  -- The equation for `a'` divided by `λ`, with shift `κ / λ` and ellipticity constant `1`.
  have key := (hell'.inv_smul_of_le_mul
      (div_mul_cancel₀ Lam hlam.ne').ge).eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_two_le
    (ham'.const_smul lam⁻¹) (mul_pos (inv_pos.2 hlam) hκ) (hG.const_smul lam⁻¹)
    (hf.const_smul lam⁻¹) (energyFormH1_top_smul_shift_eq_of_eq lam⁻¹ fun φ => by
      rw [← hu φ, energyFormH1_congr_ae haa' .rfl .rfl])
  rw [eLpNorm_inv_smul_add_mul_eLpNorm_inv_smul_eq hlam, ← div_eq_inv_mul] at key
  simpa using key

end IsUniformlyEllipticAE

end PDE

end TauCeti
