/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Isometry

/-!
# The Levi-Civita connection commutes with the Hodge star

On an oriented Riemannian manifold the metric and the orientation determine the volume form and the
Hodge star. The Levi-Civita connection preserves the metric, and parallel transport preserves the
orientation, so it preserves both: the volume form is parallel, and for every smooth form `β` and
tangent vector `u`

`∇_u (⋆β) = ⋆(∇_u β)`.

Tracing the second covariant derivative, the rough Laplacian `∇*∇` commutes with `⋆`. In the middle
degree the operators `∇_u` and `∇*∇` therefore preserve self-dual and anti-self-dual forms, which is
what makes a Bochner formula for a two-form on a four-manifold split into its two parts.

The volume form `vol` is parallel because it is coclosed: a top form is determined by its value on
an orthonormal basis `(eᵢ)`, and in the trace `∑ᵢ (∇_{eᵢ} vol)(eᵢ, ·) = -d*vol = 0`, evaluated on
all basis vectors but `eⱼ`, only the term `i = j` survives. The commutation with `⋆` follows by
induction on the degree of `β`. For a function `f` it says that `∇(f vol) = df ⊗ vol`. In higher
degree, a form is determined by its contractions with gradients, the star exchanges the contraction
with `grad g` and the exterior product with `dg`, and the Leibniz rules for these two operations
reduce the statement for `β` to the one for the contraction of `β` with `grad g`.

## Main results

* `TauCeti.leviCivitaConnection_riemannianVolumeForm`: the volume form is parallel.
* `TauCeti.SmoothForm.leviCivitaConnection_hodgeStar`: `∇_u (⋆β) = ⋆(∇_u β)`.
* `TauCeti.SmoothForm.roughLaplacian_hodgeStar`: `∇*∇(⋆β) = ⋆(∇*∇β)`.

## References

* P. Petersen, *Riemannian Geometry*, 3rd ed., Chapter 9.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6.
-/

public section

noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The Riemannian volume form is parallel** for the Levi-Civita connection. -/
@[simp]
theorem _root_.TauCeti.leviCivitaConnection_riemannianVolumeForm [T2Space M] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (x : M) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin m) (trivial ℝ)
      (riemannianVolumeForm o) x = 0 := by
  have hfin := (o.fact_finrank_tangentSpace x).out
  rw [← coe_hodgeStar_ofFunction_one o (zero_add m)]
  set vol := hodgeStar o (zero_add m) (ofFunction (ContMDiffMap.const 1 : C^∞⟮I, M; ℝ⟯))
  ext1 u
  cases m with
  | zero =>
    have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.1 hfin
    rw [Subsingleton.elim u 0, map_zero, map_zero]
  | succ k =>
    -- A top form is determined by its value on an orthonormal basis `b`. As `d*vol = 0`, the trace
    -- `∑ᵢ (∇_{bᵢ} vol)(bᵢ, ·)` vanishes, and on the vectors `bᵢ`, `i ≠ j`, only `i = j` survives.
    let b : OrthonormalBasis (Fin (k + 1)) ℝ (TangentSpace I x) :=
      (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hfin)
    set D := (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ)
      vol.val x
    suffices h : ∀ j, D (b j) = 0 by
      have : D = 0 := ContinuousLinearMap.coe_injective (b.toBasis.ext fun j ↦ by simpa using h j)
      rw [this]
    intro j
    have hsum := codifferential_apply_eq_neg_sum_leviCivitaConnection o (l := 0) rfl vol x b
      fun i ↦ b (j.succAbove i)
    rw [codifferential_hodgeStar_ofFunction_const, eq_comm, neg_eq_iff_eq_neg,
      Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)] at hsum
    · refine ContinuousAlternatingMap.toAlternatingMap_injective
        (Module.Basis.ext_alternating b.toBasis fun v hv ↦ ?_)
      -- The vectors `bⱼ, (bᵢ)_{i ≠ j}` are `b` permuted by `τ`.
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective (Fin.cons j j.succAbove)
        (Finite.injective_iff_bijective.1
          (Fin.cons_injective_iff.2 ⟨by simp, Fin.succAbove_right_injective⟩))
      have hτ : (Matrix.vecCons (b j) fun i ↦ b (j.succAbove i)) = fun i ↦ b (τ i) := by
        funext i
        cases i using Fin.cases <;> simp [τ]
      let ρ : Equiv.Perm (Fin (k + 1)) := (Equiv.ofBijective v
        (Finite.injective_iff_bijective.1 hv)).trans τ.symm
      have hv' : (fun i ↦ b.toBasis (v i)) = (fun i ↦ b (τ i)) ∘ ρ := by
        funext i
        simp [ρ]
      have hzero : D (b j) (Matrix.vecCons (b j) fun i ↦ b (j.succAbove i)) = 0 := by
        simpa using hsum
      rw [hv', AlternatingMap.map_perm, ← hτ, ContinuousAlternatingMap.coe_toAlternatingMap, hzero,
        smul_zero]
      simp
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
      exact (D _).map_eq_zero_of_eq _ (i := 0) (j := i'.succ) (by simp) (Fin.succ_ne_zero _).symm

/-- `∇_u (⋆β) = ⋆(∇_u β)` for a zero-form `β`: if `β` is the function `f`, both sides are
`df(u) vol`, since the volume form is parallel. -/
private theorem leviCivitaConnection_hodgeStar_zero [T2Space M] {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + l = m) (β : SmoothForm I M ℝ 0) (x : M)
    (u : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin l) (trivial ℝ)
        (hodgeStar o hkl β).val x u =
      formHodgeStarCLM o hkl x
        ((leviCivitaConnection I M).continuousAlternatingMap (Fin 0) (trivial ℝ) β.val x u) := by
  obtain rfl : m = l := by omega
  -- A zero-form is a function `f`, and `⋆f = f vol` with `vol` parallel.
  have hβ := RoughForm.eq_ofFunction β.val
  let f : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ β.val y 0, isSmoothForm_ofFunction_iff.1 (hβ ▸ β.isSmoothForm)⟩
  have hβf : β = funSMulₗ f (ofFunction (ContMDiffMap.const 1)) := by
    rw [← ofFunction_eq_funSMulₗ_one]
    exact Subtype.ext (by rw [coe_ofFunction]; exact hβ)
  have hone : (leviCivitaConnection I M).continuousAlternatingMap (Fin 0) (trivial ℝ)
      (ofFunction (ContMDiffMap.const 1 : C^∞⟮I, M; ℝ⟯)).val x = 0 := by
    ext v w
    rw [continuousAlternatingMap_apply_eq_extend _ _
      ((ofFunction (ContMDiffMap.const 1 : C^∞⟮I, M; ℝ⟯)).mdifferentiableAt x)]
    have hconst : (fun y : M ↦ (ContMDiffMap.const 1 : C^∞⟮I, M; ℝ⟯) y) = fun _ ↦ 1 := rfl
    rw [trivial_apply]
    simp only [coe_ofFunction, RoughForm.ofFunction_apply, hconst, mvfderiv_const]
    simp
  have hL {j : ℕ} (γ : SmoothForm I M ℝ j)
      (hγ : (leviCivitaConnection I M).continuousAlternatingMap (Fin j) (trivial ℝ) γ.val x = 0) :
      (leviCivitaConnection I M).continuousAlternatingMap (Fin j) (trivial ℝ)
        (funSMulₗ f γ).val x u = mvfderiv I f x u • γ.val x := by
    have hf : MDiffAt f x := f.contMDiff.mdifferentiableAt (by simp)
    have := ((leviCivitaConnection I M).continuousAlternatingMap (Fin j)
      (trivial ℝ)).isCovariantDerivativeOnUniv.leibniz (γ.mdifferentiableAt x) hf
    rw [coe_funSMulₗ]
    -- `funSMulₗ` multiplies by `f` pointwise.
    change (leviCivitaConnection I M).continuousAlternatingMap (Fin j) (trivial ℝ)
      (⇑f • γ.val) x u = _
    rw [this, hγ]
    simp
  rw [hβf, hodgeStar_funSMulₗ, hL _ (by
    rw [coe_hodgeStar_ofFunction_one, leviCivitaConnection_riemannianVolumeForm]),
    hL _ hone, map_smul, coe_hodgeStar, RoughForm.hodgeStar_eq_formHodgeStarCLM]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- At every point the Hodge star carries the contraction with `w` to the exterior product with
the covector of `w`, up to the sign `(-1) ^ k`. -/
private theorem formHodgeStarCLM_curryLeft {m k l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (y : M) (w : TangentSpace I y)
    (α : TangentSpace I y [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    formHodgeStarCLM o hkl' y (α.curryLeft w) =
      (-1 : ℝ) ^ k • wedgeCovector w l (formHodgeStarCLM o hkl y α) := by
  let := o.fact_finrank_tangentSpace y
  have h := (o.orientationAt y).formHodgeStar_curryLeftFlipL w
    (hkl.trans (o.fact_finrank_tangentSpace y).out.symm)
    (hkl'.trans (o.fact_finrank_tangentSpace y).out.symm) α
  simpa [formHodgeStarCLM_apply] using h

/-- **The Levi-Civita connection commutes with the Hodge star.** On an oriented Riemannian
manifold, `∇_u (⋆β) = ⋆(∇_u β)` for every smooth form `β` and every tangent vector `u`. -/
theorem leviCivitaConnection_hodgeStar [T2Space M] {m k l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (β : SmoothForm I M ℝ k) (x : M)
    (u : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin l) (trivial ℝ)
        (hodgeStar o hkl β).val x u =
      formHodgeStarCLM o hkl x
        ((leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ) β.val x u) := by
  induction k generalizing l with
  | zero => exact leviCivitaConnection_hodgeStar_zero o hkl β x u
  | succ k ih =>
    have hkl' : k + (l + 1) = m := by omega
    set A := (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val x u
    set B := (leviCivitaConnection I M).continuousAlternatingMap (Fin l) (trivial ℝ)
      (hodgeStar o hkl β).val x u
    have hstar (y : M) (w : TangentSpace I y) := formHodgeStarCLM_curryLeft o hkl hkl' y w
    have hform (g : C^∞⟮I, M; ℝ⟯) : hodgeStar o hkl' (gradInteriorₗ g k β) =
        (-1 : ℝ) ^ k • extDerivWedgeₗ g l (hodgeStar o hkl β) := by
      refine Subtype.ext (funext fun y ↦ ?_)
      rw [coe_hodgeStar, RoughForm.hodgeStar_eq_formHodgeStarCLM, gradInteriorₗ_apply, hstar,
        Submodule.coe_smul, Pi.smul_apply, extDerivWedgeₗ_apply_eq_wedgeCovector, coe_hodgeStar,
        RoughForm.hodgeStar_eq_formHodgeStarCLM]
    -- So the difference of the two sides has vanishing exterior product with every gradient.
    have key (g : C^∞⟮I, M; ℝ⟯) : wedgeCovector (Manifold.mgradient I g x) l B =
        wedgeCovector (Manifold.mgradient I g x) l (formHodgeStarCLM o hkl x A) := by
      have h := ih hkl' (gradInteriorₗ g k β)
      rw [hform, Submodule.coe_smul, ((leviCivitaConnection I M).continuousAlternatingMap
          (Fin (l + 1)) (trivial ℝ)).isCovariantDerivativeOnUniv.smul_const _
          ((extDerivWedgeₗ g l (hodgeStar o hkl β)).mdifferentiableAt x), smul_apply,
        leviCivitaConnection_extDerivWedgeₗ, leviCivitaConnection_gradInteriorₗ, map_add, hstar,
        hstar, ← smul_add] at h
      have h' := smul_right_injective _ (pow_ne_zero k (neg_ne_zero.2 (one_ne_zero (α := ℝ)))) h
      have hx : (hodgeStar o hkl β).val x = formHodgeStarCLM o hkl x (β.val x) := by
        rw [coe_hodgeStar, RoughForm.hodgeStar_eq_formHodgeStarCLM]
      rw [hx] at h'
      exact add_left_cancel (h'.trans (add_comm _ _))
    have hcle {i j : ℕ} (h : i + j = m) (α : TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ) :
        formHodgeStarCLE o h x α = formHodgeStarCLM o h x α := by
      rw [formHodgeStarCLE_apply, formHodgeStarCLM_apply]
    -- Writing `B = ⋆C`, all contractions of `C` and `A` agree, so `C = A`.
    obtain ⟨C, hC⟩ := (formHodgeStarCLE o hkl x).surjective B
    rw [← hC, hcle]
    congr 1
    refine (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ)).injective
      (ContinuousLinearMap.ext fun w ↦ ?_)
    refine (formHodgeStarCLE o hkl' x).injective ?_
    obtain ⟨g, rfl⟩ := Manifold.exists_contMDiffMap_mgradient_eq x w
    have hk := key g
    rw [← hC, hcle] at hk
    rw [hcle, hcle, ContinuousAlternatingMap.curryLeftLI_apply,
      ContinuousAlternatingMap.curryLeftLI_apply, hstar, hstar, hk]

/-- **The rough Laplacian commutes with the Hodge star.** For the connections induced by the
Levi-Civita connection on forms, `∇*∇(⋆β) = ⋆(∇*∇β)` for every smooth form `β` on an oriented
Riemannian manifold. -/
theorem roughLaplacian_hodgeStar [T2Space M] {m k l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (β : SmoothForm I M ℝ k) (x : M) :
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin l) (trivial ℝ)).roughLaplacian
        (leviCivitaConnection I M) (hodgeStar o hkl β).val x =
      formHodgeStarCLM o hkl x
        (((leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ)).roughLaplacian
          (leviCivitaConnection I M) β.val x) := by
  have hstar (γ : SmoothForm I M ℝ k) :
      (fun y ↦ formHodgeStarCLM o hkl y (γ.val y)) = (hodgeStar o hkl γ).val := by
    funext y
    rw [coe_hodgeStar, RoughForm.hodgeStar_eq_formHodgeStarCLM]
  have h := (IsLocalRiemannianIsometry.id I M).roughLaplacian_comp
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin l) (trivial ℝ))
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ))
    (formHodgeStarCLM o hkl) (fun τ hτ y ↦ ?_) (σ := β.val) (β.isSmoothForm.contMDiff) ?_ x
  · simpa only [id_eq, hstar] using h
  · ext1 u
    have := leviCivitaConnection_hodgeStar o hkl
      ⟨τ, ((isSmoothForm_def ∞ τ).2 hτ).mem_smoothBundleForms⟩ y u
    rw [← hstar] at this
    simpa using this
  · have hs : (fun y ↦ TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z [⋀^Fin l]→L[ℝ] ℝ) y
          (formHodgeStarCLM o hkl y (β.val y))) =
        fun y ↦ TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] ℝ) y ((hodgeStar o hkl β).val y) :=
      funext fun y ↦ congrArg _ (congrFun (hstar β) y)
    exact hs ▸ (hodgeStar o hkl β).isSmoothForm.contMDiff

end TauCeti.SmoothForm
