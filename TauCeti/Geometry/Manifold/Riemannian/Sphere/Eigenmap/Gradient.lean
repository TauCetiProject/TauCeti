/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Eigenmap.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# The derivatives of an orthonormal basis of a spherical harmonic subspace

Let `f₁, …, f_N` be an orthonormal basis of the degree-`d` spherical harmonics on `Sᵐ`, `m ≥ 1`,
with eigenvalue `λ = d (d + m - 1)`. The symmetric bilinear form `B_x(v, w) = Σᵢ dfᵢ(v) dfᵢ(w)`
on `T_x Sᵐ` does not depend on the basis, so it is invariant under the linear isometries of
`ℝᵐ⁺¹`. The stabilizer of `x` acts transitively on the tangent vectors of a given length, so
`B_x(v, v) = c_x ‖v‖²`, and by polarization `B_x = c_x g`. Taking the trace,
`m c_x = Σᵢ ‖∇fᵢ‖²`, and since `Σᵢ fᵢ² = N / Vol(Sᵐ)` is constant, the Laplacian gives
`Σᵢ ‖∇fᵢ‖² = λ Σᵢ fᵢ² = λ N / Vol(Sᵐ)`. Hence

`Σᵢ dfᵢ ⊗ dfᵢ = (λ N / (m Vol(Sᵐ))) g`.

## Main results

* `TauCeti.Manifold.Eigenmap.contMDiff_toContinuousMap`,
  `TauCeti.Manifold.Eigenmap.laplaceBeltrami_toContinuousMap`: the continuous representatives
  are smooth eigenfunctions of the Laplace–Beltrami operator, `Δ f = -λ f`.
* `TauCeti.Manifold.Eigenmap.sum_mvfderiv_mul_mvfderiv_smul`: the form `B` is invariant under
  the linear isometries.
* `TauCeti.Manifold.Eigenmap.sum_inner_mgradient`: `Σᵢ ‖∇fᵢ‖² = λ N / Vol(Sᵐ)`.
* `TauCeti.Manifold.Eigenmap.sum_mvfderiv_mul_mvfderiv`: `Σᵢ dfᵢ ⊗ dfᵢ = (λ N / (m Vol)) g`.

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

/-- The continuous representatives of the spherical harmonics are smooth. -/
theorem contMDiff_toContinuousMap (w : harmonicsL2 m d) {k : ℕ∞ω} :
    ContMDiff (𝓡 m) 𝓘(ℝ) k (toContinuousMap m d w) := by
  have hmem := toContinuousMap_mem m d w
  rw [harmonics_def] at hmem
  obtain ⟨p, hp⟩ := hmem
  rw [← hp]
  exact TauCeti.contMDiff_harmonicSphereRestriction d p

/-- The continuous representatives are eigenfunctions: `Δ f = -λ f` with `λ = d (d + m - 1)`. -/
theorem laplaceBeltrami_toContinuousMap (w : harmonicsL2 m d) (x : Sₘ) :
    laplaceBeltrami (𝓡 m) (toContinuousMap m d w) x =
      -((d : ℝ) * (d + m - 1)) * toContinuousMap m d w x := by
  have hmem := toContinuousMap_mem m d w
  rw [harmonics_def] at hmem
  obtain ⟨p, hp⟩ := hmem
  rw [← hp, TauCeti.laplaceBeltrami_harmonicSphereRestriction]
  ring

/-- The derivative in the direction `v` at `x`, as a linear functional on the harmonics. -/
private def derivFunctional (x : Sₘ) (v : TangentSpace (𝓡 m) x) :
    harmonicsL2 m d →ₗ[ℝ] ℝ where
  toFun w := mvfderiv (𝓡 m) (toContinuousMap m d w) x v
  map_add' w w' := by
    rw [map_add, FunLike.coe_add, mvfderiv_add
      ((contMDiff_toContinuousMap m d w (k := 1)).mdifferentiableAt one_ne_zero)
      ((contMDiff_toContinuousMap m d w' (k := 1)).mdifferentiableAt one_ne_zero)]
    rfl
  map_smul' c w := by
    rw [map_smul, FunLike.coe_smul]
    change mvfderiv (𝓡 m) (fun y ↦ c • toContinuousMap m d w y) x v = _
    rw [mvfderiv_const_smul
      ((contMDiff_toContinuousMap m d w (k := 1)).mdifferentiableAt one_ne_zero)]
    rfl

private theorem derivFunctional_apply (x : Sₘ) (v : TangentSpace (𝓡 m) x)
    (w : harmonicsL2 m d) :
    derivFunctional m d x v w = mvfderiv (𝓡 m) (toContinuousMap m d w) x v :=
  (rfl)

/-- For linear functionals `α`, `β` on a finite-dimensional inner product space,
`Σᵢ α(bᵢ) β(bᵢ)` does not depend on the orthonormal basis `b`. -/
private theorem sum_mul_eq_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (α β : V →ₗ[ℝ] ℝ) :
    ∑ i, α (b i) * β (b i) =
      ⟪(InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap α),
        (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap β)⟫_ℝ := by
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The derivative of a transformed representative: `d(f ∘ e)_x v = df_(e x)(de v)`. -/
private theorem derivFunctional_act (e : Eₘ ≃ₗᵢ[ℝ] Eₘ) (x : Sₘ) (v : TangentSpace (𝓡 m) x)
    (w : harmonicsL2 m d) :
    derivFunctional m d x v (act m d e w) =
      derivFunctional m d (e • x) (mfderiv (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x v) w := by
  have hfun : ⇑(toContinuousMap m d (act m d e w)) =
      toContinuousMap m d w ∘ fun y : Sₘ ↦ e • y :=
    funext (toContinuousMap_act m d e w)
  have he : MDifferentiableAt (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x :=
    (e.contMDiff_unitSphereEquiv (n := m) (k := m) (m := 1)).mdifferentiableAt one_ne_zero
  change mvfderiv (𝓡 m) (toContinuousMap m d (act m d e w)) x v = _
  rw [hfun, mvfderiv_comp_apply x
    ((contMDiff_toContinuousMap m d w (k := 1)).mdifferentiableAt one_ne_zero) he]
  rfl

/-- **The form `Σᵢ dfᵢ ⊗ dfᵢ` is invariant under the linear isometries.** -/
theorem sum_mvfderiv_mul_mvfderiv_smul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (e : Eₘ ≃ₗᵢ[ℝ] Eₘ) (x : Sₘ)
    (v w : TangentSpace (𝓡 m) x) :
    ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) (e • x)
          (mfderiv (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x v) *
        mvfderiv (𝓡 m) (toContinuousMap m d (b i)) (e • x)
          (mfderiv (𝓡 m) (𝓡 m) (fun y : Sₘ ↦ e • y) x w) =
      ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v *
        mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x w := by
  have h := (sum_mul_eq_inner (b.map (actEquiv m d e)) (derivFunctional m d x v)
    (derivFunctional m d x w)).trans
      (sum_mul_eq_inner b (derivFunctional m d x v) (derivFunctional m d x w)).symm
  simp only [OrthonormalBasis.map_apply, actEquiv_apply, derivFunctional_act] at h
  simpa only [derivFunctional_apply] using h

/-- `Σᵢ ‖∇fᵢ‖² = λ N / Vol(Sᵐ)`, by applying the Laplacian to the constant `Σᵢ fᵢ²`. -/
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
  have h := laplaceBeltrami_sum (𝓡 m) Finset.univ (fun i _ ↦ (hs i).mul (hs i)) x
  rw [hconst, laplaceBeltrami_const] at h
  simp only [laplaceBeltrami_mul _ (hs _) (hs _), laplaceBeltrami_toContinuousMap] at h
  rw [mul_div_assoc, ← sum_toContinuousMap_sq_eq_card_div_volume m d b x, Finset.mul_sum]
  have h' : ∑ i, (⟪mgradient (𝓡 m) (toContinuousMap m d (b i)) x,
      mgradient (𝓡 m) (toContinuousMap m d (b i)) x⟫_ℝ -
      (d : ℝ) * (d + m - 1) * toContinuousMap m d (b i) x ^ 2) = 0 := by
    rw [← mul_right_inj' (two_ne_zero (α := ℝ)), mul_zero, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h'
  rw [h']

section Form

variable {m d} {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (harmonicsL2 m d))

/-- The symmetric bilinear form `B_x(v, w) = Σᵢ dfᵢ(v) dfᵢ(w)`. -/
private def form (x : Sₘ) (v w : TangentSpace (𝓡 m) x) : ℝ :=
  ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v *
    mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x w

/-- The form takes the same value on tangent vectors of the same length. -/
private theorem form_self_eq_of_norm_eq (x : Sₘ) {u u' : TangentSpace (𝓡 m) x}
    (h : ‖u‖ = ‖u'‖) : form b x u u = form b x u' u' := by
  obtain ⟨e, hx, -, hu⟩ :=
    TauCeti.exists_linearIsometryEquiv_unitSphereEquiv_apply_eq_self_and_mfderiv_eq x h
  have hinv := sum_mvfderiv_mul_mvfderiv_smul m d b e x u u
  suffices ∀ (y : Sₘ) (hy : y = x) (v : TangentSpace (𝓡 m) y), (hy ▸ v) = u' →
      form b y v v = form b x u' u' from
    hinv.symm.trans (this _ hx _ hu)
  rintro y rfl v rfl
  rfl

private theorem form_smul_smul (x : Sₘ) (c : ℝ) (v : TangentSpace (𝓡 m) x) :
    form b x (c • v) (c • v) = c ^ 2 * form b x v v := by
  simp only [form, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem form_polarization (x : Sₘ) (v w : TangentSpace (𝓡 m) x) :
    form b x v w = (form b x (v + w) (v + w) - form b x (v - w) (v - w)) / 4 := by
  simp only [form, map_add, map_sub, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The form is a multiple of the round metric. -/
private theorem exists_form_eq (hm : 1 ≤ m) (x : Sₘ) :
    ∃ c : ℝ, ∀ v w : TangentSpace (𝓡 m) x, form b x v w = c * ⟪v, w⟫_ℝ := by
  have : Nontrivial (TangentSpace (𝓡 m) x) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [TauCeti.finrank_tangentSpace]; simp; omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace (𝓡 m) x)
  have hunit {v : TangentSpace (𝓡 m) x} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨c, hc⟩ : ∃ c, c = form b x (‖v₀‖⁻¹ • v₀) (‖v₀‖⁻¹ • v₀) := ⟨_, rfl⟩
  have hdiag (v : TangentSpace (𝓡 m) x) : form b x v v = c * ‖v‖ ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [form, map_zero, mul_zero, Finset.sum_const_zero, norm_zero]
      ring
    · have hu : ‖‖v‖⁻¹ • v‖ = ‖‖v₀‖⁻¹ • v₀‖ := by rw [hunit hv, hunit hv₀]
      have hvv : v = ‖v‖ • (‖v‖⁻¹ • v) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      conv_lhs => rw [hvv]
      rw [form_smul_smul, form_self_eq_of_norm_eq b x hu, ← hc]
      ring
  refine ⟨c, fun v w ↦ ?_⟩
  rw [form_polarization, hdiag (v + w), hdiag (v - w), norm_add_sq_real, norm_sub_sq_real]
  ring

/-- **`Σᵢ dfᵢ ⊗ dfᵢ = (λ N / (m Vol(Sᵐ))) g`** for an orthonormal basis `f₁, …, f_N` of the
degree-`d` spherical harmonics, with `λ = d (d + m - 1)`. For `m = 0` both sides vanish, since
the tangent spaces of `S⁰` are zero. -/
theorem sum_mvfderiv_mul_mvfderiv (x : Sₘ) (v w : TangentSpace (𝓡 m) x) :
    ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v *
        mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x w =
      (d : ℝ) * (d + m - 1) * Fintype.card ι / (m * (volₘ).real univ) * ⟪v, w⟫_ℝ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0
    simp
  obtain ⟨c, hc⟩ := exists_form_eq b hm x
  let t := stdOrthonormalBasis ℝ (TangentSpace (𝓡 m) x)
  have hdim : finrank ℝ (TangentSpace (𝓡 m) x) = m := by
    rw [TauCeti.finrank_tangentSpace]
    simp
  have htrace : c * m = (d : ℝ) * (d + m - 1) * Fintype.card ι / (volₘ).real univ := by
    rw [← sum_inner_mgradient m d b x]
    have h1 : ∑ j, form b x (t j) (t j) = c * m := by
      simp only [hc, real_inner_self_eq_norm_sq, t.orthonormal.1, one_pow, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
      ring
    rw [← h1]
    simp only [form]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← t.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_mgradient, real_inner_comm, inner_mgradient]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hc' : c = (d : ℝ) * (d + m - 1) * Fintype.card ι / (m * (volₘ).real univ) := by
    rw [mul_comm (m : ℝ), ← div_div, ← htrace, mul_div_cancel_right₀ _ hm0]
  rw [← hc', ← hc]
  rfl

end Form

end TauCeti.Manifold.Eigenmap
