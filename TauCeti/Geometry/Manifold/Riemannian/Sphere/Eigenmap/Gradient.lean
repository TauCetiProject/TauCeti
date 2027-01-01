/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Eigenmap.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# The derivatives of an orthonormal basis of a spherical harmonic subspace

Let `f₁, …, f_N` be an orthonormal basis of the degree-`d` spherical harmonics on `Sᵐ`, with
eigenvalue `λ = d (d + m - 1)`. By `TauCeti.Geometry.Manifold.Riemannian.Sphere.Eigenmap.Basic`,
the `fᵢ` are smooth, `Δ fᵢ = -λ fᵢ`, and `Σᵢ fᵢ² = N / Vol(Sᵐ)` is constant. Applying the
Laplacian to this constant gives `Σᵢ ‖∇fᵢ‖² = λ Σᵢ fᵢ² = λ N / Vol(Sᵐ)`.

The symmetric bilinear form `B_x(v, w) = Σᵢ dfᵢ(v) dfᵢ(w)` on `T_x Sᵐ` does not depend on the
basis, so it is invariant under the linear isometries of `ℝᵐ⁺¹`. Let `m ≥ 1`. The stabilizer of
`x` acts transitively on the tangent vectors of a given length, so `B_x(v, v) = c_x ‖v‖²`, and by
polarization `B_x = c_x g`. Taking the trace, `m c_x = Σᵢ ‖∇fᵢ‖²`. Hence

`Σᵢ dfᵢ ⊗ dfᵢ = (λ N / (m Vol(Sᵐ))) g`.

This identity also holds for `m = 0`: the tangent spaces of `S⁰` are zero, so both sides vanish.

## Main results

* `TauCeti.Manifold.Eigenmap.sum_mvfderiv_mul_mvfderiv_smul`: the form `B` is invariant under
  the linear isometries.
* `TauCeti.Manifold.Eigenmap.sum_inner_mgradient`: `Σᵢ ‖∇fᵢ‖² = λ N / Vol(Sᵐ)`.
* `TauCeti.Manifold.Eigenmap.sum_mvfderiv_mul_mvfderiv`: `Σᵢ dfᵢ ⊗ dfᵢ = (λ N / (m Vol)) g`.

Adapted from Giada Franz’s formalization in
`riccardobrasca/ColdingMinicozziTheory`,
`ForTauCeti/Geometry/Manifold/Riemannian/Sphere/Eigenmap/Gradient.lean`,
revision `3b38ea5c0d5957adecd615e1d7f87605d1a4ee1f`.

## References

* T. Takahashi, *Minimal immersions of Riemannian manifolds*, J. Math. Soc. Japan 18 (1966),
  380–385.
-/

public section

open Bundle Function Manifold MeasureTheory Metric Module MvPolynomial Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold.Eigenmap

variable (m d : ℕ)

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))
local notation "Sₘ" => sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
local notation "volₘ" => riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The derivative in the direction `v` at `x`, as a linear functional on the harmonics. -/
private def derivFunctional (x : Sₘ) (v : TangentSpace (𝓡 m) x) :
    harmonicsL2 m d →ₗ[ℝ] ℝ where
  toFun w := mvfderiv (𝓡 m) (toContinuousMap m d w) x v
  map_add' w w' := by
    rw [map_add, FunLike.coe_add, mvfderiv_add
      ((contMDiff_toContinuousMap m d w (k := 1)).mdifferentiableAt one_ne_zero)
      ((contMDiff_toContinuousMap m d w' (k := 1)).mdifferentiableAt one_ne_zero),
      FunLike.coe_add, Pi.add_apply]
  map_smul' c w := by
    rw [map_smul, FunLike.coe_smul, mvfderiv_const_smul_field]
    simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]

private theorem derivFunctional_apply (x : Sₘ) (v : TangentSpace (𝓡 m) x)
    (w : harmonicsL2 m d) :
    derivFunctional m d x v w = mvfderiv (𝓡 m) (toContinuousMap m d w) x v :=
  (rfl)

/-- The derivative of a transformed representative: `d(f ∘ e)_x v = df_(e x)(de v)`. -/
private theorem derivFunctional_act (e : Eₘ ≃ₗᵢ[ℝ] Eₘ) (x : Sₘ) (v : TangentSpace (𝓡 m) x)
    (w : harmonicsL2 m d) :
    derivFunctional m d x v (act m d e w) =
      derivFunctional m d (e • x) (mfderiv (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x v) w := by
  have hfun : ⇑(toContinuousMap m d (act m d e w)) =
      toContinuousMap m d w ∘ fun y : Sₘ ↦ e • y :=
    funext (toContinuousMap_act m d e w)
  have he : MDifferentiableAt (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x := by
    rw [← e.coe_unitSphereEquiv_eq_smul]
    exact (e.contMDiff_unitSphereEquiv (n := m) (k := m) (m := 1)).mdifferentiableAt one_ne_zero
  rw [derivFunctional_apply, derivFunctional_apply, hfun, mvfderiv_comp_apply x
    ((contMDiff_toContinuousMap m d w (k := 1)).mdifferentiableAt one_ne_zero) he]

/-- For an orthonormal basis `f₁, …, f_N` of the degree-`d` spherical harmonics on `Sᵐ`, **the form
`Σᵢ dfᵢ ⊗ dfᵢ` is invariant under the linear isometries** of `ℝᵐ⁺¹`. -/
theorem sum_mvfderiv_mul_mvfderiv_smul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (e : Eₘ ≃ₗᵢ[ℝ] Eₘ) (x : Sₘ)
    (v w : TangentSpace (𝓡 m) x) :
    ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) (e • x)
          (mfderiv (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x v) *
        mvfderiv (𝓡 m) (toContinuousMap m d (b i)) (e • x)
          (mfderiv (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x w) =
      ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v *
        mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x w := by
  let B := LinearMap.BilinForm.linMulLin (derivFunctional m d x v) (derivFunctional m d x w)
  have h := (LinearMap.BilinMap.metricTrace_eq_sum B (b.map (actEquiv m d e))).symm.trans
    (LinearMap.BilinMap.metricTrace_eq_sum B b)
  simp only [B, LinearMap.BilinForm.linMulLin_apply, OrthonormalBasis.map_apply, actEquiv_apply,
    derivFunctional_act] at h
  simpa only [derivFunctional_apply] using h

/-- For an orthonormal basis `f₁, …, f_N` of the degree-`d` spherical harmonics on `Sᵐ`, the sum of
the squared gradient norms is constant: `Σᵢ ‖∇fᵢ‖² = λ N / Vol(Sᵐ)`, where `λ = d (d + m - 1)`. -/
theorem sum_inner_mgradient {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (harmonicsL2 m d))
    (x : Sₘ) :
    ∑ i, ⟪mgradient (𝓡 m) (toContinuousMap m d (b i)) x,
        mgradient (𝓡 m) (toContinuousMap m d (b i)) x⟫_ℝ =
      (d : ℝ) * (d + m - 1) * Fintype.card ι / (volₘ).real univ := by
  have hs (i : ι) : ContMDiff (𝓡 m) 𝓘(ℝ) 2 (toContinuousMap m d (b i)) :=
    contMDiff_toContinuousMap m d (b i)
  have hconst : (∑ i, (⇑(toContinuousMap m d (b i)) * ⇑(toContinuousMap m d (b i))) :
      Sₘ → ℝ) = fun _ ↦ (Fintype.card ι : ℝ) / (volₘ).real univ := by
    funext y
    rw [Finset.sum_apply, ← sum_toContinuousMap_sq_eq_card_div_volume m d b y]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.mul_apply, sq]
  have h := (𝓡 m).laplaceBeltrami_sum Finset.univ (fun i _ ↦ (hs i).mul (hs i)) x
  rw [hconst, laplaceBeltrami_const] at h
  simp only [laplaceBeltrami_mul _ (hs _) (hs _), laplaceBeltrami_toContinuousMap] at h
  rw [mul_div_assoc, ← sum_toContinuousMap_sq_eq_card_div_volume m d b x, Finset.mul_sum]
  have h' : ∑ i, (⟪mgradient (𝓡 m) (toContinuousMap m d (b i)) x,
      mgradient (𝓡 m) (toContinuousMap m d (b i)) x⟫_ℝ -
      (d : ℝ) * (d + m - 1) * toContinuousMap m d (b i) x ^ 2) = 0 := by
    rw [← mul_right_inj' (two_ne_zero (α := ℝ)), mul_zero, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans h.symm
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h'
  rw [h']

section Form

variable {m d} {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (harmonicsL2 m d))

/-- The symmetric bilinear form `B_x(v, w) = Σᵢ dfᵢ(v) dfᵢ(w)`. -/
private def form (x : Sₘ) : LinearMap.BilinForm ℝ (TangentSpace (𝓡 m) x) :=
  ∑ i, let L := innerₗ (TangentSpace (𝓡 m) x) (mgradient (𝓡 m) (toContinuousMap m d (b i)) x)
       L.smulRight L

private theorem form_apply (x : Sₘ) (v w : TangentSpace (𝓡 m) x) :
    form b x v w = ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v *
      mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x w := by
  simp only [form, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_eq_mul, innerₗ_apply_apply, inner_mgradient]

/-- The form takes the same value on tangent vectors of the same length. -/
private theorem form_self_eq_of_norm_eq (x : Sₘ) {u u' : TangentSpace (𝓡 m) x}
    (h : ‖u‖ = ‖u'‖) : form b x u u = form b x u' u' := by
  obtain ⟨e, hx, -, hu⟩ :=
    TauCeti.exists_linearIsometryEquiv_unitSphereEquiv_apply_eq_self_and_mfderiv_eq x h
  let v : TangentSpace (𝓡 m) (e.unitSphereEquiv x) :=
    mfderiv (𝓡 m) (𝓡 m) e.unitSphereEquiv x u
  have hinv : form b (e.unitSphereEquiv x) v v = form b x u u := by
    have hinv := sum_mvfderiv_mul_mvfderiv_smul m d b e x u u
    rw [← e.coe_unitSphereEquiv_eq_smul, ← e.unitSphereEquiv_apply_eq_smul] at hinv
    simpa only [form_apply, v] using hinv
  suffices ∀ (y : Sₘ) (hy : y = x) (w : TangentSpace (𝓡 m) y), (hy ▸ w) = u' →
      form b y w w = form b x u' u' from
    hinv.symm.trans (this _ hx v hu)
  rintro y rfl w rfl
  rfl

/-- The form is a multiple of the round metric. -/
private theorem exists_form_eq (hm : 1 ≤ m) (x : Sₘ) :
    ∃ c : ℝ, form b x = c • innerₗ (TangentSpace (𝓡 m) x) := by
  have : Nontrivial (TangentSpace (𝓡 m) x) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [TauCeti.finrank_tangentSpace]; simp; omega)
  obtain ⟨u, hu⟩ := exists_norm_eq (TangentSpace (𝓡 m) x) zero_le_one
  have hform : (form b x).IsSymm := ⟨fun v w ↦ by
    rw [form_apply, form_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
  let c := form b x u u
  have hc : LinearMap.BilinForm.IsSymm (c • innerₗ (TangentSpace (𝓡 m) x)) := ⟨fun v w ↦ by
    simp only [LinearMap.smul_apply, innerₗ_apply_apply]
    rw [real_inner_comm v w]⟩
  refine ⟨c, LinearMap.BilinForm.ext_of_isSymm hform hc fun v ↦ ?_⟩
  rw [form_self_eq_of_norm_eq b x (u' := ‖v‖ • u) (by simp [norm_smul, hu]),
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, c]
  ring

/-- **`Σᵢ dfᵢ ⊗ dfᵢ = (λ N / (m Vol(Sᵐ))) g`** for an orthonormal basis `f₁, …, f_N` of the
degree-`d` spherical harmonics, with `λ = d (d + m - 1)`. For `m = 0` both sides vanish, since
the tangent spaces of `S⁰` are zero. -/
theorem sum_mvfderiv_mul_mvfderiv (x : Sₘ) (v w : TangentSpace (𝓡 m) x) :
    ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v *
        mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x w =
      (d : ℝ) * (d + m - 1) * Fintype.card ι / (m * (volₘ).real univ) * ⟪v, w⟫_ℝ := by
  have hdim : finrank ℝ (TangentSpace (𝓡 m) x) = m := by
    rw [TauCeti.finrank_tangentSpace]
    simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : v = 0 := finrank_zero_iff_forall_zero.mp hdim v
    simp
  obtain ⟨c, hc⟩ := exists_form_eq b hm x
  have htrace : c * m = (d : ℝ) * (d + m - 1) * Fintype.card ι / (volₘ).real univ := by
    have hh := congrArg (LinearMap.BilinMap.metricTrace (W := TangentSpace (𝓡 m) x) (N := ℝ)) hc
    simp only [map_smul, smul_eq_mul, LinearMap.BilinMap.metricTrace_inner, hdim] at hh
    rw [← hh, ← sum_inner_mgradient m d b x]
    simp only [form, map_sum, LinearMap.BilinMap.metricTrace_innerₗ_smulRight, innerₗ_apply_apply]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hc' : c = (d : ℝ) * (d + m - 1) * Fintype.card ι / (m * (volₘ).real univ) := by
    rw [div_mul_eq_div_div_swap, ← htrace, mul_div_cancel_right₀ _ hm0]
  rw [← form_apply, hc, hc']
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]

end Form

end TauCeti.Manifold.Eigenmap
