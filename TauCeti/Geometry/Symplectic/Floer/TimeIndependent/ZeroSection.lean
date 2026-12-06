/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.SmallHamiltonian
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import TauCeti.Geometry.Symplectic.Hamiltonian.Transport

/-!
# Floer strips of a small Hamiltonian on the zero section are gradient lines

Let `V` be a finite-dimensional real inner product space and consider the cotangent model `V × V`
with its standard symplectic form `ω₀ = Σ dqᵢ ∧ dpᵢ` and complex structure `J(q, p) = (-p, q)`.
For a function `h : V → ℝ` put `H(q, p) = h(q)`. A Floer strip of `H` with boundary on the zero
section `p = 0` is a map `u` of the strip `ℝ × [0, 1]` solving `∂s u + J (∂t u - X_H(u)) = 0`
with `u(s, 0)` and `u(s, 1)` on the zero section. These are the strips counted by the Floer
differential of the zero section and its image under the time-one flow of `X_H`, the graph of
`-dh`.

This file shows that when `h` is `C²`-small relative to the derivative of the strip, every such
strip is a reparametrized Morse trajectory of `h`. Let `h` be `C³` with Hessian and third
derivative bounded by `‖d∇h‖ ≤ a < π` and `‖d²∇h‖ ≤ c`, and let `u` be `C³` with
`‖du‖ ≤ M` for the Euclidean norm of `V × V`, where `c M < 2 (π - a)²`. Then:

* `u` does not depend on `t`, `u(s, t) = u(s, 0)`
  (`TauCeti.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`);
* its position `q(s) = (u(s, 0)).1` is an upward gradient line of `h`, `q' = ∇h(q)`
  (`TauCeti.hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`);
* for the negative gradient flow `φ` of `h`, `u(s, t) = (φ₋ₛ(q₀), 0)` with `q₀ = (u(0, 0)).1`
  (`TauCeti.eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv`);
* `u` converges to `(x, 0)` as `s → -∞` and to `(y, 0)` as `s → +∞` exactly when `q₀` lies in
  the stable set of `x` and the unstable set of `y` for `φ`
  (`TauCeti.tendsto_atBot_and_tendsto_atTop_iff_mem_stableSet_inter_unstableSet_of_snd_eq_zero`).

Conversely every map `(s, t) ↦ (φ₋ₛ(q₀), 0)` solves the Floer equation with boundary on the zero
section (`TauCeti.isComplexLinearMap_perturbedFDeriv_comp_fst_and_snd_eq_zero_iff`). So the `C³`
Floer strips of `H` on the zero section with derivative at most `M` are exactly the Morse
trajectories of `h` with these two properties, and those running from `x` to `y` are parametrized
by `W^s(x) ∩ W^u(y)`. For `εh` the bounds `a` and `c` are multiplied by `|ε|`, so for a fixed `M`
the smallness conditions hold once `ε` is small enough.

The analytic statement is
`TauCeti.SymplecticForm.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic`, for
a symplectic vector space whose inner product is `ω(·, J ·)`. The product `V × V` carries the
supremum norm, so that statement is applied on the Euclidean product `WithLp 2 (V × V)`, to which
`ω₀`, `J` and `H` are transported along the identity map. There `ω₀(·, J ·)` is the inner
product, the zero section is isotropic, and the gradient `(∇h(q), 0)` of `H` is tangent to it.
The Hamiltonian vector field `X_H(q, p) = (0, -∇h(q))` has derivatives bounded by those of `∇h`.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 10.
-/

public section

open Real Set Filter Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace TauCeti

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The Euclidean cotangent model -/

/-- The identity map from `V × V` to the Euclidean product `WithLp 2 (V × V)`. -/
private noncomputable abbrev toL2 : (V × V) ≃L[ℝ] WithLp 2 (V × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm

/-- The standard symplectic form, on the Euclidean product. -/
private noncomputable def ωL2 : SymplecticForm (WithLp 2 (V × V)) :=
  stdSymplecticForm.transport (toL2 (V := V)).toLinearEquiv

/-- The standard complex structure, on the Euclidean product. -/
private noncomputable def JL2 : AlmostComplexStructure (WithLp 2 (V × V)) :=
  (AlmostComplexStructure.product V).transport (toL2 (V := V)).toLinearEquiv

/-- The zero section of the Euclidean product. -/
private noncomputable def zeroSectionL2 : Submodule ℝ (WithLp 2 (V × V)) :=
  LinearMap.ker (WithLp.sndₗ 2 ℝ V V)

omit [FiniteDimensional ℝ V] in
private theorem mem_zeroSectionL2 {x : WithLp 2 (V × V)} : x ∈ zeroSectionL2 ↔ x.snd = 0 :=
  LinearMap.mem_ker

omit [FiniteDimensional ℝ V] in
/-- `ω₀(·, J ·)` is the inner product of the Euclidean product. -/
private theorem ωL2_apply_JL2 (v w : WithLp 2 (V × V)) : ωL2 v (JL2 w) = ⟪v, w⟫ := by
  simp [ωL2, JL2, WithLp.prod_inner_apply]

omit [FiniteDimensional ℝ V] in
/-- The zero section is isotropic. -/
private theorem isIsotropic_zeroSectionL2 : ωL2.IsIsotropic (zeroSectionL2 (V := V)) :=
  isIsotropic_iff.2 fun x hx y hy ↦ by
    rw [mem_zeroSectionL2] at hx hy
    simp [ωL2, hx, hy]

omit [FiniteDimensional ℝ V] in
private theorem isSymplectomorphism_toL2 :
    IsSymplectomorphism stdSymplecticForm ωL2 (toL2 (V := V)).toLinearEquiv :=
  isSymplectomorphism_iff_transport_eq.mpr rfl

/-- The Hamiltonian vector field of a Hamiltonian on `V × V`, transported to the Euclidean
product. -/
private theorem hamiltonianVectorField_ωL2 (K : V × V → ℝ) (x : V × V) :
    ωL2.hamiltonianVectorField (fun y ↦ K (WithLp.ofLp y)) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (stdSymplecticForm.hamiltonianVectorField K x) := by
  simpa [Function.comp_def] using (isSymplectomorphism_toL2.map_hamiltonianVectorField K x).symm

/-- The Hamiltonian vector field of `H(q, p) = h(q)` on the Euclidean product is
`(0, -∇h(q))`. -/
private theorem hamiltonianVectorField_ωL2_fst (h : V → ℝ) :
    ωL2.hamiltonianVectorField (fun y : WithLp 2 (V × V) ↦ h y.fst) =
      fun y ↦ WithLp.toLp 2 (0, -∇ h y.fst) := by
  funext y
  rw [← WithLp.toLp_ofLp (p := 2) y]
  exact (hamiltonianVectorField_ωL2 (fun y ↦ h y.1) _).trans
    (congrArg _ stdSymplecticForm_hamiltonianVectorField_comp_fst)

/-- The gradient of `H(q, p) = h(q)` on the Euclidean product is `(∇h(q), 0)`. -/
private theorem gradient_fst (h : V → ℝ) (y : WithLp 2 (V × V)) :
    ∇ (fun y : WithLp 2 (V × V) ↦ h y.fst) y = WithLp.toLp 2 (∇ h y.fst, 0) := by
  rw [← apply_hamiltonianVectorField_eq_gradient ωL2_apply_JL2, hamiltonianVectorField_ωL2_fst]
  simp [JL2]

/-- The perturbed derivative of a map to `V × V`, transported to the Euclidean product. -/
private theorem perturbedFDeriv_ωL2 (Ks Kt : ℝ × ℝ → V × V → ℝ) {u : ℝ × ℝ → V × V}
    (z : ℝ × ℝ) :
    ωL2.perturbedFDeriv (fun w y ↦ Ks w (WithLp.ofLp y)) (fun w y ↦ Kt w (WithLp.ofLp y))
        (fun w ↦ WithLp.toLp 2 (u w)) z =
      (toL2 (V := V) : (V × V) →L[ℝ] WithLp 2 (V × V)).comp
        (stdSymplecticForm.perturbedFDeriv Ks Kt u z) := by
  have hfun : (fun w ↦ WithLp.toLp 2 (u w)) = toL2 ∘ u := funext fun w ↦ by simp
  have hd : fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z =
      (toL2 (V := V) : (V × V) →L[ℝ] WithLp 2 (V × V)).comp (fderiv ℝ u z) := by
    rw [hfun]
    exact (toL2 (V := V)).comp_fderiv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [perturbedFDeriv_apply, hd, hamiltonianVectorField_ωL2, ContinuousLinearMap.comp_apply,
    map_sub, map_smul]
  simp

/-- The Floer equation of a map to `V × V` is the Floer equation of the transported map to the
Euclidean product. -/
private theorem isComplexLinearMap_perturbedFDeriv_ωL2_iff (Ks Kt : ℝ × ℝ → V × V → ℝ)
    (u : ℝ × ℝ → V × V) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) JL2
        (ωL2.perturbedFDeriv (fun w y ↦ Ks w (WithLp.ofLp y)) (fun w y ↦ Kt w (WithLp.ofLp y))
          (fun w ↦ WithLp.toLp 2 (u w)) z : ℝ × ℝ →ₗ[ℝ] WithLp 2 (V × V)) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        (stdSymplecticForm.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V × V) := by
  rw [perturbedFDeriv_ωL2 Ks Kt, JL2, ← (toL2 (V := V)).toLinearEquiv.symm_symm,
    LinearEquiv.isComplexLinearMap_transport_symm_iff]
  convert Iff.rfl using 2
  ext <;> simp

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem toLp_zero_neg (x : V) : WithLp.toLp 2 ((0 : V), -x) = -WithLp.toLp 2 (0, x) := by
  rw [← WithLp.toLp_neg, Prod.neg_mk, neg_zero]

/-- The first two derivatives of the Hamiltonian vector field of `H(q, p) = h(q)` on the
Euclidean product: `dX_H(y) v = (0, -d∇h(q) v_q)` and `d²X_H(y) v w = (0, -d²∇h(q) v_q w_q)`. -/
private theorem fderiv_hamiltonianVectorField_ωL2_fst_apply {h : V → ℝ} (hh : ContDiff ℝ 3 h)
    (y v w : WithLp 2 (V × V)) :
    fderiv ℝ (ωL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst) y v =
        WithLp.toLp 2 (0, -fderiv ℝ (∇ h) y.fst v.fst) ∧
      fderiv ℝ (fderiv ℝ (ωL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst)) y v w =
        WithLp.toLp 2 (0, -fderiv ℝ (fderiv ℝ (∇ h)) y.fst v.fst w.fst) := by
  have hg : ContDiff ℝ 2 (∇ h) := hh.gradient_right (by norm_num)
  -- Shortcut instances: the norm on bilinear maps of `WithLp 2 (V × V)` is not found otherwise.
  let : NormedAddCommGroup (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  let : NormedSpace ℝ (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  -- `X_H = ι ∘ ∇h ∘ π` for the linear maps `π = fst` and `ι = -inr`.
  set π' : WithLp 2 (V × V) →L[ℝ] V := WithLp.fstL 2 ℝ V V
  set ι : V →L[ℝ] WithLp 2 (V × V) :=
    (toL2 (V := V) : (V × V) →L[ℝ] WithLp 2 (V × V)).comp
      ((ContinuousLinearMap.inr ℝ V V).comp (-ContinuousLinearMap.id ℝ V))
  have hX : ωL2.hamiltonianVectorField (fun y : WithLp 2 (V × V) ↦ h y.fst) =
      fun y ↦ ι (∇ h (π' y)) := by
    rw [hamiltonianVectorField_ωL2_fst]
    funext y
    simp [ι, π', toLp_zero_neg]
  -- The derivative of `κ ∘ f ∘ π` is `κ ∘ df ∘ π`.
  have hcomp : ∀ {A B : Type _} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] (κ : A →L[ℝ] B) {f : V → A}, Differentiable ℝ f →
      fderiv ℝ (fun y ↦ κ (f (π' y))) = fun y ↦ (κ.comp (fderiv ℝ f (π' y))).comp π' := by
    intro A B _ _ _ _ κ f hf
    funext y
    exact (κ.hasFDerivAt.comp y ((hf (π' y)).hasFDerivAt.comp y π'.hasFDerivAt)).fderiv
  -- So `dX_H = Φ ∘ d∇h ∘ π` for the linear map `Φ A = ι ∘ A ∘ π`.
  set Φ : (V →L[ℝ] V) →L[ℝ] (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) :=
    (ContinuousLinearMap.compL ℝ (WithLp 2 (V × V)) V (WithLp 2 (V × V)) ι).comp
      ((ContinuousLinearMap.compL ℝ (WithLp 2 (V × V)) V V).flip π')
  have hdX : fderiv ℝ (fun y ↦ ι (∇ h (π' y))) = fun y ↦ Φ (fderiv ℝ (∇ h) (π' y)) :=
    hcomp ι (hg.differentiable (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [hX, hdX]
    simp [Φ, ι, π', toLp_zero_neg]
  · rw [hX, hdX, hcomp Φ ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))]
    simp [Φ, ι, π', toLp_zero_neg]

/-- The first derivative of the Hamiltonian vector field of `H(q, p) = h(q)` on the Euclidean
product is bounded by that of `∇h`. -/
private theorem norm_fderiv_hamiltonianVectorField_ωL2_fst_le {h : V → ℝ} (hh : ContDiff ℝ 3 h)
    (y : WithLp 2 (V × V)) :
    ‖fderiv ℝ (ωL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst) y‖ ≤
      ‖fderiv ℝ (∇ h) y.fst‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    rw [(fderiv_hamiltonianVectorField_ωL2_fst_apply hh y v v).1, WithLp.norm_toLp_snd, norm_neg]
    exact ((fderiv ℝ (∇ h) y.fst).le_opNorm v.fst).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (x := v)) (norm_nonneg _))

/-- The second derivative of the Hamiltonian vector field of `H(q, p) = h(q)` on the Euclidean
product is bounded by that of `∇h`. -/
private theorem norm_fderiv_fderiv_hamiltonianVectorField_ωL2_fst_apply_le {h : V → ℝ}
    (hh : ContDiff ℝ 3 h) (y v w : WithLp 2 (V × V)) :
    ‖fderiv ℝ (fderiv ℝ (ωL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst)) y v w‖ ≤
      ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst‖ * ‖v‖ * ‖w‖ := by
  rw [(fderiv_hamiltonianVectorField_ωL2_fst_apply hh y v w).2, WithLp.norm_toLp_snd, norm_neg]
  calc ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst v.fst w.fst‖
      ≤ ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst‖ * ‖v.fst‖ * ‖w.fst‖ :=
        (fderiv ℝ (fderiv ℝ (∇ h)) y.fst).le_opNorm₂ v.fst w.fst
    _ ≤ ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst‖ * ‖v‖ * ‖w‖ := by
        gcongr
        · exact WithLp.norm_fst_le (x := v)
        · exact WithLp.norm_fst_le (x := w)

/-! ### Small strips on the zero section -/

variable {h : V → ℝ} {u : ℝ × ℝ → V × V} {a c M : ℝ}

/-- The hypotheses of the strip theorem, transported to the Euclidean product: the
time-independence and the gradient equation of the transported strip. -/
private theorem eqOn_and_hasDerivAt_toLp (hh : ContDiff ℝ 3 h)
    (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a) (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c)
    (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M) :
    EqOn (fun w ↦ WithLp.toLp 2 (u w)) (fun z ↦ WithLp.toLp 2 (u (z.1, 0)))
        {z | z.2 ∈ Icc (0 : ℝ) 1} ∧
      ∀ s, HasDerivAt (fun s ↦ WithLp.toLp 2 (u (s, 0)))
        (WithLp.toLp 2 (∇ h (u (s, 0)).1, 0)) s := by
  have hH : ContDiff ℝ 3 (fun y : WithLp 2 (V × V) ↦ h y.fst) :=
    hh.comp (WithLp.fstL 2 ℝ V V).contDiff
  have hu' : ContDiff ℝ 3 (fun w ↦ WithLp.toLp 2 (u w)) := WithLp.contDiff_toLp.comp hu
  have hHL : ∀ x ∈ zeroSectionL2, ∇ (fun y : WithLp 2 (V × V) ↦ h y.fst) x ∈ zeroSectionL2 :=
    fun x _ ↦ by simp [mem_zeroSectionL2, gradient_fst]
  have ha' : ∀ x,
      ‖fderiv ℝ (ωL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst) x‖ ≤ a :=
    fun x ↦ (norm_fderiv_hamiltonianVectorField_ωL2_fst_le hh x).trans (ha _)
  -- Shortcut instances: the norm on bilinear maps of `WithLp 2 (V × V)` is not found otherwise.
  let : NormedAddCommGroup (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  let : NormedSpace ℝ (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  have hc0 : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans (hc 0)
  have hc' : ∀ x, ‖fderiv ℝ (fderiv ℝ
      (ωL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst)) x‖ ≤ c :=
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ hc0 fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
        (norm_fderiv_fderiv_hamiltonianVectorField_ωL2_fst_apply_le hh x v w).trans
          (by gcongr; exact hc _)
  have hfl' : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) JL2
        (ωL2.perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.fst) (fun w ↦ WithLp.toLp 2 (u w)) z :
          ℝ × ℝ →ₗ[ℝ] WithLp 2 (V × V)) :=
    fun z hz ↦ (isComplexLinearMap_perturbedFDeriv_ωL2_iff (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u
      z).mpr (hfl z hz)
  have hb0 : ∀ s, WithLp.toLp 2 (u (s, 0)) ∈ zeroSectionL2 := fun s ↦ by
    simpa [mem_zeroSectionL2] using hu0 s
  have hb1 : ∀ s, WithLp.toLp 2 (u (s, 1)) ∈ zeroSectionL2 := fun s ↦ by
    simpa [mem_zeroSectionL2] using hu1 s
  refine ⟨eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic ωL2_apply_JL2
    isIsotropic_zeroSectionL2 hH hHL ha' hc' haπ hcM hu' hb0 hb1 hfl' hM, fun s ↦ ?_⟩
  have hd := hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic
    ωL2_apply_JL2 isIsotropic_zeroSectionL2 hH hHL ha' hc' haπ hcM hu' hb0 hb1 hfl' hM s
  rwa [gradient_fst] at hd

/-- **Small Floer strips on the zero section are time-independent.** Let `h : V → ℝ` be `C³`
with `‖d∇h‖ ≤ a < π` and `‖d²∇h‖ ≤ c`, and put `H(q, p) = h(q)` on the cotangent model `V × V`.
Let `u` be a `C³` map which on the strip `ℝ × [0, 1]` solves the Floer equation
`∂s u + J (∂t u - X_H(u)) = 0`, with boundary values `u(s, 0)` and `u(s, 1)` on the zero section
and with derivative bounded by `M` for the Euclidean norm of `V × V`. If `c M < 2 (π - a)²`, then
`u(s, t) = u(s, 0)` on the strip. -/
theorem eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero (hh : ContDiff ℝ 3 h)
    (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a) (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c)
    (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M) :
    EqOn u (fun z ↦ u (z.1, 0)) {z | z.2 ∈ Icc (0 : ℝ) 1} := fun _ hz ↦
  congrArg WithLp.ofLp ((eqOn_and_hasDerivAt_toLp hh ha hc haπ hcM hu hu0 hu1 hfl hM).1 hz)

/-- **Small Floer strips on the zero section are gradient lines.** Under the hypotheses of
`TauCeti.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`, the position
`q(s) = (u(s, 0)).1` of the strip is an upward gradient line of `h`, `q' = ∇h(q)`. -/
theorem hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero
    (hh : ContDiff ℝ 3 h) (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a)
    (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c) (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2)
    (hu : ContDiff ℝ 3 u) (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M)
    (s : ℝ) :
    HasDerivAt (fun s ↦ (u (s, 0)).1) (∇ h (u (s, 0)).1) s := by
  have hd := (eqOn_and_hasDerivAt_toLp hh ha hc haπ hcM hu hu0 hu1 hfl hM).2 s
  simpa [Function.comp_def] using (WithLp.fstL 2 ℝ V V).hasFDerivAt.comp_hasDerivAt s hd

/-- **Small Floer strips on the zero section are Morse trajectories.** Under the hypotheses of
`TauCeti.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`, let `φ` be the
negative gradient flow of `h`. Then `u(s, t) = (φ₋ₛ(q₀), 0)` on the strip, where `q₀` is the
position of `u(0, 0)`. The Lipschitz bound `hf` only serves to define `φ`. -/
theorem eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv {K : ℝ≥0}
    (hf : LipschitzWith K (∇ h)) (hh : ContDiff ℝ 3 h) (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a)
    (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c) (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2)
    (hu : ContDiff ℝ 3 u) (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M) :
    EqOn u (fun z ↦ (negativeGradientFlow h hf (-z.1) (u (0, 0)).1, 0))
      {z | z.2 ∈ Icc (0 : ℝ) 1} := by
  -- The boundary curve `γ(s) = u(s, 0)` is a time-independent Floer strip on the zero section.
  have hd : ∀ s, HasDerivAt (fun s ↦ u (s, 0)) (∇ h (u (s, 0)).1, 0) s := fun s ↦ by
    have hq := hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero hh ha hc
      haπ hcM hu hu0 hu1 hfl hM s
    have hp : HasDerivAt (fun s ↦ (u (s, 0)).2) 0 s := by
      simpa [hu0] using hasDerivAt_const s (0 : V)
    exact hq.prodMk hp
  have hγ := (isComplexLinearMap_perturbedFDeriv_comp_fst_and_snd_eq_zero_iff hf).mp
    ⟨fun s ↦ (hd s).differentiableAt,
      fun z ↦ (isComplexLinearMap_perturbedFDeriv_comp_fst_iff_hasDerivAt
        (hd z.1).differentiableAt).mpr (hd z.1), hu0⟩
  intro z hz
  rw [eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero hh ha hc haπ hcM hu hu0
    hu1 hfl hM hz]
  exact hγ z.1

/-- **The ends of a small Floer strip on the zero section.** Under the hypotheses of
`TauCeti.eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv`, for every
`t ∈ [0, 1]` the strip converges to `(x, 0)` as `s → -∞` and to `(y, 0)` as `s → +∞` exactly
when the position `q₀` of `u(0, 0)` lies in the stable set of `x` and in the unstable set of `y`
for the negative gradient flow of `h`. -/
theorem tendsto_atBot_and_tendsto_atTop_iff_mem_stableSet_inter_unstableSet_of_snd_eq_zero
    {K : ℝ≥0} (hf : LipschitzWith K (∇ h)) (hh : ContDiff ℝ 3 h)
    (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a) (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c)
    (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : V) :
    (Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (x, 0)) ∧ Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (y, 0))) ↔
      (u (0, 0)).1 ∈ Flow.stableSet (negativeGradientFlow h hf) x ∩
        Flow.unstableSet (negativeGradientFlow h hf) y := by
  have hu' := eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv hf hh ha hc haπ hcM
    hu hu0 hu1 hfl hM
  set γ : ℝ → V × V := fun s ↦ (negativeGradientFlow h hf (-s) (u (0, 0)).1, 0)
  have hγu : (fun s ↦ u (s, t)) = γ := funext fun s ↦ hu' (x := (s, t)) ht
  have hγ0 : (γ 0).1 = (u (0, 0)).1 := by simp [γ]
  rw [hγu, ← hγ0]
  exact tendsto_atBot_and_tendsto_atTop_iff_mem_stableSet_inter_unstableSet hf
    (fun s ↦ by rw [hγ0]) x y

end TauCeti
