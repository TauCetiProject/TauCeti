/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic.Reduction
public import TauCeti.Geometry.Symplectic.Hamiltonian.SingularPoint.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Darboux
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic.Symplectomorphism
import TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate

/-!
# Singular points of Poisson-commuting maps on symplectic manifolds

Let `σ` be a nondegenerate two-form on a finite-dimensional boundaryless manifold `M` and let
`F : M → G` be a `C²` map into a normed space whose components Poisson-commute near a point `x`,
in the sense that the functions `ℓ ∘ F`, for `ℓ` a continuous linear functional on `G`, pairwise
Poisson-commute near `x`. This holds for the momentum map `F = (F₁, …, Fₙ)` of an integrable
system, whose components Poisson-commute everywhere
(`TauCeti.SmoothTwoForm.IsIntegrableSystem.poissonBracket_comp_eq_zero`). Write `U = ker dF_x`.
This file proves, on the manifold, what `TauCeti.Geometry.Symplectic.Hamiltonian.SingularPoint`
proves for a constant symplectic form on a vector space: the transversal Hessians of `F` at `x`
exist and Poisson-commute.

* **The symplectic complement of `U`** is spanned by the Hamiltonian vectors `X_{ℓ ∘ F}(x)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.orthogonal_ker_mvfderiv`), so `U` is coisotropic exactly
  when the functions `ℓ ∘ F` Poisson-commute at `x`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isCoisotropic_ker_mvfderiv_iff`).
* **The Hessians descend.** If `f` is critical at `x` and `g` Poisson-commutes with `f` near `x`,
  then `X_g(x)` lies in the radical of the critical Hessian of `f`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.criticalHessian_hamiltonianVectorField_eq_zero`): the
  function `df(X_g) = {f, g}` vanishes near `x`, and its derivative at `x` is
  `v ↦ Hess f(v, X_g(x))` because `df_x = 0`. Hence, for `ℓ` vanishing on the image of `dF_x`, the
  critical Hessian of `ℓ ∘ F` vanishes on `U^σ` and descends to the transversal space
  `U ⧸ U^σ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.polar_criticalHessian_eq_zero_of_mem_orthogonal`). So
  `x` is a nondegenerate point exactly when the transversal Hessians form a nondegenerate family
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isNondegeneratePoint_iff_of_poissonBracket`), and a
  point at which `dF_x` has rank `n` on a manifold of dimension `2 n` is nondegenerate
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isNondegeneratePoint_of_two_mul_finrank_range`).
* **The Hessians Poisson-commute.** For a symplectic form, if `f` and `g` are critical at `x` and
  Poisson-commute near `x`, their critical Hessians Poisson-commute for `σ_x`
  (`TauCeti.SmoothTwoForm.IsSymplectic.quadraticPoissonBracket_criticalHessian_eq_zero`), so their
  Hamiltonian endomorphisms in `sp(T_x M, σ_x)` commute
  (`TauCeti.SmoothTwoForm.IsSymplectic.commute_hamiltonianEnd_criticalHessian`). The proof reads
  `f` and `g` in a Darboux chart `κ` at `x`: there the Poisson bracket is that of the constant form
  `ω₀` of the chart, the linear statement
  `TauCeti.SymplecticForm.quadraticPoissonBracket_hessianQuadraticForm_eq_zero` applies, and the
  differential of `κ` at `x` is a linear symplectomorphism carrying the critical Hessians to the
  coordinate Hessians, along which the quadratic Poisson bracket is natural
  (`TauCeti.SymplecticForm.IsSymplectomorphism.quadraticPoissonBracket_comp`). Since `U` is
  coisotropic and reduction commutes with the Poisson bracket, the transversal Hessians
  Poisson-commute for the reduced form and their Hamiltonian endomorphisms commute
  (`IsSymplectic.commute_hamiltonianEnd_reducedQuadraticForm_criticalHessian`, in the namespace
  `TauCeti.SmoothTwoForm`). Closedness of `σ` enters only through the Darboux chart.
  The span of the transversal Hessians is then a Lie subalgebra, and `x` is nondegenerate exactly
  when it is self-normalizing
  (`TauCeti.SmoothTwoForm.IsSymplectic.isNondegeneratePoint_iff_forall_mem_span`).

For an integrable system these give the descent and commutation of the transversal Hessians at
every point (`TauCeti.SmoothTwoForm.IsIntegrableSystem.isNondegeneratePoint_iff` and
`IsIntegrableSystem.commute_hamiltonianEnd_reducedQuadraticForm_criticalHessian`, in the namespace
`TauCeti.SmoothTwoForm`), and every regular point is nondegenerate
(`TauCeti.SmoothTwoForm.IsIntegrableSystem.isNondegeneratePoint_of_isRegularPoint`).

## References

* L. H. Eliasson, *Normal forms for Hamiltonian systems with Poisson commuting integrals —
  elliptic case*, Commentarii Mathematici Helvetici 65 (1990), 4–35.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Chapter 1.
* E. Miranda and N. T. Zung, *Equivariant normal form for nondegenerate singular orbits of
  integrable Hamiltonian systems*, Annales scientifiques de l'École Normale Supérieure 37 (2004),
  819–839, Section 2.
-/

public section

noncomputable section

open Bundle Filter Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : M → G} {x : M}

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate)

/-! ### The symplectic complement of `ker dF_x` -/

/-- The Hamiltonian vector `X_{ℓ ∘ F}(x)` pairs with `v` to `ℓ (dF_x v)`. -/
theorem symplecticFormAt_hamiltonianVectorField_comp (ℓ : G →L[ℝ] ℝ)
    (hF : MDifferentiableAt I 𝓘(ℝ, G) F x) (v : TangentSpace I x) :
    hσ.symplecticFormAt x (σ.hamiltonianVectorField (ℓ ∘ F) x) v = ℓ (mvfderiv I F x v) := by
  rw [symplecticFormAt_apply, hσ.eval₂_hamiltonianVectorField, ℓ.mvfderiv_comp_apply hF]

/-- **The symplectic complement of `ker dF_x`** is spanned by the Hamiltonian vectors
`X_{ℓ ∘ F}(x)` of the functions `ℓ ∘ F`, for `ℓ` a continuous linear functional on `G`. -/
theorem orthogonal_ker_mvfderiv (hF : MDifferentiableAt I 𝓘(ℝ, G) F x) :
    (hσ.symplecticFormAt x).orthogonal (mvfderiv I F x).ker =
      Submodule.span ℝ (Set.range fun ℓ : G →L[ℝ] ℝ ↦ σ.hamiltonianVectorField (ℓ ∘ F) x) := by
  -- The symplectic complement of the span is `ker dF_x`; take complements again.
  have h : (hσ.symplecticFormAt x).orthogonal (Submodule.span ℝ
      (Set.range fun ℓ : G →L[ℝ] ℝ ↦ σ.hamiltonianVectorField (ℓ ∘ F) x)) =
        (mvfderiv I F x).ker := by
    ext v
    rw [SymplecticForm.mem_orthogonal_span_iff, Set.forall_mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    simp only [hσ.symplecticFormAt_hamiltonianVectorField_comp _ hF]
    exact ⟨SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ), fun h ℓ ↦ by rw [h, map_zero]⟩
  rw [← h, SymplecticForm.orthogonal_orthogonal]

/-- **`ker dF_x` is coisotropic exactly when the functions `ℓ ∘ F` Poisson-commute at `x`.** -/
theorem isCoisotropic_ker_mvfderiv_iff (hF : MDifferentiableAt I 𝓘(ℝ, G) F x) :
    (hσ.symplecticFormAt x).IsCoisotropic (mvfderiv I F x).ker ↔
      ∀ ℓ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) x = 0 := by
  rw [SymplecticForm.isCoisotropic_iff_le, hσ.orthogonal_ker_mvfderiv hF, Submodule.span_le,
    Set.range_subset_iff, forall_comm]
  refine forall_congr' fun ℓ' ↦ ?_
  -- `{ℓ ∘ F, ℓ' ∘ F}(x) = ℓ (dF_x X_{ℓ' ∘ F}(x))`.
  simp only [poissonBracket_eq_mvfderiv, ContinuousLinearMap.mvfderiv_comp_apply _ hF,
    SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨fun h ℓ ↦ by rw [h, map_zero], SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)⟩

/-! ### Hessians of critical functions along Hamiltonian vectors -/

section Boundaryless

variable [I.Boundaryless]

include hσ in
/-- **The Hamiltonian vector of a commuting function lies in the radical of the critical
Hessian.** If `f` is `C²` and critical at `x`, and `g` is `C²` at `x` and Poisson-commutes with `f`
on a neighbourhood of `x`, then the critical Hessian of `f` at `x` pairs every vector with
`X_g(x)` to zero. Indeed `df(X_g) = {f, g}` vanishes near `x`, and its derivative at `x` is
`v ↦ Hess f(v, X_g(x))` because `df_x = 0`. -/
theorem criticalHessian_hamiltonianVectorField_eq_zero {f g : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfx : mvfderiv I f x = 0) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hfg : σ.poissonBracket f g =ᶠ[𝓝 x] 0) (v : TangentSpace I x) :
    criticalHessian I f x v (σ.hamiltonianVectorField g x) = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hg' : ContMDiffAt I 𝓘(ℝ) (1 + 1) g x := by norm_num [hg]
  -- The Hamiltonian vector field of a `C²` function is `C¹`.
  have hX : MDifferentiableAt I I.tangent
      (fun y ↦ (σ.hamiltonianVectorField g y : TangentBundle I M)) x := by
    simp only [hamiltonianVectorField_def]
    exact (((contMDiffAt_inverse_flat (hσ.isInvertible_flat x)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).clm_bundle_apply
        hg'.contMDiffAt_totalSpaceMk_mvfderiv).mdifferentiableAt one_ne_zero
  rw [criticalHessian_apply_eq_mvfderiv hf hfx hX v]
  -- The function `df(X_g) = {f, g}` vanishes near `x`.
  have h0 : (fun y ↦ mvfderiv I f y (σ.hamiltonianVectorField g y)) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hfg] with y hy
    rw [← poissonBracket_eq_mvfderiv, hy, Pi.zero_apply]
  rw [h0.mvfderiv_eq, mvfderiv_const]
  rfl

/-- **Critical Hessians of the components vanish on `(ker dF_x)^σ`.** Let `F` be `C²` at `x` and let
`ℓ` vanish on the image of `dF_x`. If every function `ℓ' ∘ F` Poisson-commutes with `ℓ ∘ F` on a
neighbourhood of `x`, then the critical Hessian of `ℓ ∘ F` at `x` pairs every vector of the
symplectic complement of `ker dF_x` with every vector to zero. -/
theorem polar_criticalHessian_eq_zero_of_mem_orthogonal (hF : ContMDiffAt I 𝓘(ℝ, G) 2 F x)
    {ℓ : G →L[ℝ] ℝ} (hℓ : ℓ.comp (mvfderiv I F x) = 0)
    (hcomm : ∀ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0)
    {w : TangentSpace I x} (hw : w ∈ (hσ.symplecticFormAt x).orthogonal (mvfderiv I F x).ker)
    (v : TangentSpace I x) :
    QuadraticMap.polar (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap w v = 0 := by
  have hd : MDifferentiableAt I 𝓘(ℝ, G) F x := hF.mdifferentiableAt two_ne_zero
  have hf : ContMDiffAt I 𝓘(ℝ) 2 (ℓ ∘ F) x := ℓ.contMDiff.contMDiffAt.comp x hF
  have hfx : mvfderiv I (ℓ ∘ F) x = 0 := ContinuousLinearMap.ext fun u ↦ by
    rw [ℓ.mvfderiv_comp_apply hd]
    exact congr($hℓ u)
  rw [hσ.orthogonal_ker_mvfderiv hd] at hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ℓ', rfl⟩ := hy
    have h := hσ.criticalHessian_hamiltonianVectorField_eq_zero hf hfx
      (ℓ'.contMDiff.contMDiffAt.comp x hF) (hcomm ℓ')
    simp only [LinearMap.BilinMap.polar_toQuadraticMap, ContinuousLinearMap.toBilinForm_apply]
    rw [criticalHessian_apply_swap hf, h, add_zero]
  | zero => simp
  | add y z _ _ hy hz => rw [QuadraticMap.polar_add_left, hy, hz, add_zero]
  | smul c y _ hy => rw [QuadraticMap.polar_smul_left, hy, smul_zero]

/-- **Nondegeneracy for Poisson-commuting components.** When the functions `ℓ ∘ F` pairwise
Poisson-commute near `x`, the transversal Hessians descend automatically, and `x` is a
nondegenerate point exactly when they form a nondegenerate family on the transversal space. -/
theorem isNondegeneratePoint_iff_of_poissonBracket (hF : ContMDiffAt I 𝓘(ℝ, G) 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0) :
    hσ.IsNondegeneratePoint F x ↔
      ((hσ.symplecticFormAt x).reduction (mvfderiv I F x).ker).IsNondegenerateQuadraticFamily
        fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0} ↦
          (hσ.symplecticFormAt x).reducedQuadraticForm _
            (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
            fun _ hw _ _ ↦ hσ.polar_criticalHessian_eq_zero_of_mem_orthogonal hF ℓ.property
              (hcomm ℓ.val) hw.2 _ :=
  ⟨fun h ↦ h.isNondegenerateQuadraticFamily, fun h ↦ ⟨hF, fun ℓ hℓ _ hw _ _ ↦
    hσ.polar_criticalHessian_eq_zero_of_mem_orthogonal hF hℓ (hcomm ℓ) hw.2 _, h⟩⟩

/-- **Regular points of maximal rank are nondegenerate.** If the functions `ℓ ∘ F` Poisson-commute
near `x` and `dF_x` has rank `n` on a manifold of dimension `2 n`, the transversal space is zero
and `x` is a nondegenerate point. -/
theorem isNondegeneratePoint_of_two_mul_finrank_range (hF : ContMDiffAt I 𝓘(ℝ, G) 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0)
    (h : 2 * finrank ℝ (mvfderiv I F x).range = finrank ℝ E) : hσ.IsNondegeneratePoint F x := by
  have hU := (hσ.isCoisotropic_ker_mvfderiv_iff (hF.mdifferentiableAt two_ne_zero)).2
    fun ℓ ℓ' ↦ (hcomm ℓ ℓ').self_of_nhds
  have hd : finrank ℝ ((hσ.symplecticFormAt x).ReducedSpace (mvfderiv I F x).ker) +
      finrank ℝ E = 2 * finrank ℝ (mvfderiv I F x).ker := hU.finrank_reducedSpace_add_finrank
  have hr : finrank ℝ (mvfderiv I F x).range + finrank ℝ (mvfderiv I F x).ker = finrank ℝ E :=
    LinearMap.finrank_range_add_finrank_ker (mvfderiv I F x : TangentSpace I x →ₗ[ℝ] G)
  have : Subsingleton ((hσ.symplecticFormAt x).ReducedSpace (mvfderiv I F x).ker) :=
    Module.finrank_zero_iff (R := ℝ).1 (by omega)
  exact (hσ.isNondegeneratePoint_iff_of_poissonBracket hF hcomm).2
    (SymplecticForm.isNondegenerateQuadraticFamily_of_subsingleton _)

end Boundaryless

end IsNondegenerate

/-! ### Poisson-commuting critical Hessians -/

omit [FiniteDimensional ℝ E] in
/-- In a Darboux chart `κ` pulling a constant symplectic form `ω₀` back to `σ`, the Poisson
bracket of two functions at a point of the target is the Poisson bracket for `ω₀` of their
coordinate expressions. -/
private theorem poissonBracket_comp_symm_of_darbouxChart [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {ω₀ : SymplecticForm E}
    (hκσ : ∀ y ∈ κ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = ω₀ (mvfderiv I κ y v) (mvfderiv I κ y w))
    {f g : M → ℝ} {z : E} (hz : z ∈ κ.target) (hf : MDifferentiableAt I 𝓘(ℝ) f (κ.symm z))
    (hg : MDifferentiableAt I 𝓘(ℝ) g (κ.symm z)) :
    ω₀.poissonBracket (f ∘ κ.symm) (g ∘ κ.symm) z = σ.poissonBracket f g (κ.symm z) := by
  have hy : κ.symm z ∈ κ.source := κ.map_target hz
  have hφ : MDifferentiableAt 𝓘(ℝ, E) I κ.symm z := κ.symm.mdifferentiableAt (by simp) hz
  -- The differential of `κ⁻¹` carries the Hamiltonian vector of `g ∘ κ⁻¹` to that of `g`.
  have hX : mfderiv 𝓘(ℝ, E) I κ.symm z (ω₀.constSmooth.hamiltonianVectorField (g ∘ κ.symm) z) =
      σ.hamiltonianVectorField g (κ.symm z) := by
    refine (SymplecticForm.isNondegenerate_constSmooth ω₀).map_hamiltonianVectorField_of_eval₂ hσ
      (LinearMap.mem_range.2 ((κ.symm.isInvertible_mfderiv (by simp) hz).surjective _))
      (fun u v ↦ ?_) fun u ↦ (mvfderiv_comp_apply z hg hφ u).symm
    rw [hκσ _ hy, SymplecticForm.fromTangentSpace_constSmooth_apply,
      mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      κ.mfderiv_apply_mfderiv_symm_apply (by simp) hz,
      κ.mfderiv_apply_mfderiv_symm_apply (by simp) hz]
    rfl
  rw [← SymplecticForm.poissonBracket_constSmooth, poissonBracket_eq_mvfderiv,
    mvfderiv_comp_apply z hf hφ, hX, poissonBracket_eq_mvfderiv]

omit [FiniteDimensional ℝ E] in
/-- In a Darboux chart `κ` at `x`, a function `k` which is `C²` and critical at `x` has a `C²`
coordinate expression `k ∘ κ⁻¹`, critical at `κ x`, whose Hessian read through `dκ_x` is the
critical Hessian of `k`. -/
private theorem coordinate_of_darbouxChart [I.Boundaryless] {κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞}
    (hxs : x ∈ κ.source) {k : M → ℝ} (hk : ContMDiffAt I 𝓘(ℝ) 2 k x)
    (hkx : mvfderiv I k x = 0) :
    ContDiffAt ℝ 2 (k ∘ κ.symm) (κ x) ∧ fderiv ℝ (k ∘ κ.symm) (κ x) = 0 ∧
      (criticalHessian I k x).toBilinForm.toQuadraticMap =
        (hessianQuadraticForm (k ∘ κ.symm) (κ x)).comp
          (mfderiv I 𝓘(ℝ, E) κ x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (κ x)) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hzx : κ.symm (κ x) = x := κ.left_inv hxs
  have hφ : ContMDiffAt 𝓘(ℝ, E) I 2 κ.symm (κ x) :=
    (κ.symm.contMDiffOn.contMDiffAt (κ.open_target.mem_nhds (κ.map_source hxs))).of_le (by simp)
  have hκ : ContMDiffAt I 𝓘(ℝ, E) 2 κ x :=
    (κ.contMDiffOn.contMDiffAt (κ.open_source.mem_nhds hxs)).of_le (by simp)
  have hk' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (k ∘ κ.symm) (κ x) := hk.comp_of_eq hφ hzx
  have hk0 : mvfderiv 𝓘(ℝ, E) (k ∘ κ.symm) (κ x) = 0 := ContinuousLinearMap.ext fun u ↦ by
    rw [mvfderiv_comp_apply_of_eq (κ x) (hk.mdifferentiableAt two_ne_zero)
      (hφ.mdifferentiableAt two_ne_zero) hzx, hkx]
    rfl
  refine ⟨contMDiffAt_iff_contDiffAt.1 hk', ContinuousLinearMap.ext fun u ↦
    (mvfderiv_eq_fderiv_apply _ _ u).symm.trans congr($hk0 u), ?_⟩
  -- Near `x`, `k` is its coordinate expression read through `κ`.
  have hke : k =ᶠ[𝓝 x] (k ∘ κ.symm) ∘ κ :=
    eventually_of_mem (κ.open_source.mem_nhds hxs) fun y hy ↦ by simp [κ.left_inv hy]
  rw [criticalHessian_congr_of_eventuallyEq hke,
    toQuadraticMap_toBilinForm_criticalHessian_comp hk' hκ (mem_criticalPoints.2 hk0),
    toQuadraticMap_toBilinForm_criticalHessian_modelSpace]
  -- The two sides differ only in the coercions of `dκ_x` to a linear map.
  rfl

omit [FiniteDimensional ℝ E] in
/-- In a Darboux chart `κ` at `x` pulling a constant form `ω₀` back to `σ`, the coordinate
expressions of two `C²` functions which Poisson-commute near `x` Poisson-commute for `ω₀` near
`κ x`. -/
private theorem poissonBracket_comp_symm_eventuallyEq_zero [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {ω₀ : SymplecticForm E}
    (hκσ : ∀ y ∈ κ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = ω₀ (mvfderiv I κ y v) (mvfderiv I κ y w))
    (hxs : x ∈ κ.source) {f g : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hfg : σ.poissonBracket f g =ᶠ[𝓝 x] 0) :
    ω₀.poissonBracket (f ∘ κ.symm) (g ∘ κ.symm) =ᶠ[𝓝 (κ x)] 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hz : κ x ∈ κ.target := κ.map_source hxs
  have hd {k : M → ℝ} (hk : ContMDiffAt I 𝓘(ℝ) 2 k x) :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) k y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hk).mono fun _ h ↦
      h.mdifferentiableAt two_ne_zero
  -- Pull the conditions at points near `x` back along `κ⁻¹`, continuous at `κ x`.
  have hev := (κ.symm.contMDiffOn.contMDiffAt (κ.open_target.mem_nhds hz)).continuousAt.eventually
    ((κ.left_inv hxs).symm ▸ (hfg.and ((hd hf).and (hd hg))))
  filter_upwards [hev, κ.open_target.mem_nhds hz] with z ⟨h0, hfz, hgz⟩ hz'
  rw [poissonBracket_comp_symm_of_darbouxChart hσ hκσ hz' hfz hgz, h0, Pi.zero_apply,
    Pi.zero_apply]

namespace IsSymplectic

variable [I.Boundaryless] (hσ : σ.IsSymplectic)

/-- **Critical Hessians of Poisson-commuting functions Poisson-commute.** For a symplectic form
`σ`, if `f` and `g` are `C²` and critical at `x` and Poisson-commute on a neighbourhood of `x`,
then their critical Hessians at `x` Poisson-commute for the symplectic form `σ_x` of the tangent
space. -/
theorem quadraticPoissonBracket_criticalHessian_eq_zero {f g : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hfx : mvfderiv I f x = 0)
    (hgx : mvfderiv I g x = 0) (hfg : σ.poissonBracket f g =ᶠ[𝓝 x] 0) :
    (hσ.isNondegenerate.symplecticFormAt x).quadraticPoissonBracket
      (criticalHessian I f x).toBilinForm.toQuadraticMap
      (criticalHessian I g x).toBilinForm.toQuadraticMap = 0 := by
  -- Read `f` and `g` in a Darboux chart `κ` at `x`, with constant form `ω₀`, where the linear
  -- statement applies to their coordinate expressions.
  obtain ⟨κ, ω₀, hxs, -, hκσ⟩ := hσ.exists_darbouxChart x
  obtain ⟨hf', hf0, hHf⟩ := coordinate_of_darbouxChart hxs hf hfx
  obtain ⟨hg', hg0, hHg⟩ := coordinate_of_darbouxChart hxs hg hgx
  have h := ω₀.quadraticPoissonBracket_hessianQuadraticForm_eq_zero hf' hg' hf0 hg0
    (poissonBracket_comp_symm_eventuallyEq_zero hσ.isNondegenerate hκσ hxs hf hg hfg)
  rw [SymplecticForm.quadraticPoissonBracket_smul_left,
    SymplecticForm.quadraticPoissonBracket_smul_right, smul_smul, smul_eq_zero] at h
  -- The differential of `κ` at `x` is a linear symplectomorphism from `σ_x` to `ω₀`, along which
  -- the quadratic Poisson bracket is natural.
  obtain ⟨e, he⟩ := κ.isInvertible_mfderiv (by simp) hxs
  have hsymp : SymplecticForm.IsSymplectomorphism (hσ.isNondegenerate.symplecticFormAt x) ω₀
      e.toLinearEquiv := SymplecticForm.isSymplectomorphism_iff.2 fun u w ↦ by
    rw [IsNondegenerate.symplecticFormAt_apply, hκσ x hxs, mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_apply_eq_mfderiv_apply, ← he]
    rfl
  rw [hHf, hHg, ← he, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    hsymp.quadraticPoissonBracket_comp, h.resolve_left (by norm_num)]
  ext v
  simp

/-- **Hamiltonian endomorphisms of Poisson-commuting critical Hessians commute.** For a symplectic
form, if `f` and `g` are `C²` and critical at `x` and Poisson-commute on a neighbourhood of `x`,
then the Hamiltonian endomorphisms in `sp(T_x M, σ_x)` of their critical Hessians commute. -/
theorem commute_hamiltonianEnd_criticalHessian {f g : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hfx : mvfderiv I f x = 0) (hgx : mvfderiv I g x = 0)
    (hfg : σ.poissonBracket f g =ᶠ[𝓝 x] 0) :
    Commute
      ((hσ.isNondegenerate.symplecticFormAt x).hamiltonianEnd
        (criticalHessian I f x).toBilinForm.toQuadraticMap)
      ((hσ.isNondegenerate.symplecticFormAt x).hamiltonianEnd
        (criticalHessian I g x).toBilinForm.toQuadraticMap) :=
  (SymplecticForm.quadraticPoissonBracket_eq_zero_iff _).1
    (hσ.quadraticPoissonBracket_criticalHessian_eq_zero hf hg hfx hgx hfg)

/-- **The transversal Hessians Poisson-commute.** For a symplectic form, let the functions `ℓ ∘ F`
pairwise Poisson-commute near `x`, and let `ℓ` and `ℓ'` vanish on the image of `dF_x`. Then the
transversal Hessians of `ℓ ∘ F` and `ℓ' ∘ F`, their critical Hessians at `x` descended to the
transversal space `U ⧸ U^σ` of `U = ker dF_x`, Poisson-commute for the reduced symplectic form. -/
theorem quadraticPoissonBracket_reducedQuadraticForm_criticalHessian_eq_zero
    (hF : ContMDiffAt I 𝓘(ℝ, G) 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0)
    {ℓ ℓ' : G →L[ℝ] ℝ} (hℓ : ℓ.comp (mvfderiv I F x) = 0) (hℓ' : ℓ'.comp (mvfderiv I F x) = 0)
    (hQ : ∀ w ∈ (mvfderiv I F x).ker ⊓
        (hσ.isNondegenerate.symplecticFormAt x).orthogonal (mvfderiv I F x).ker,
      ∀ u ∈ (mvfderiv I F x).ker,
        QuadraticMap.polar (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap w u = 0)
    (hQ' : ∀ w ∈ (mvfderiv I F x).ker ⊓
        (hσ.isNondegenerate.symplecticFormAt x).orthogonal (mvfderiv I F x).ker,
      ∀ u ∈ (mvfderiv I F x).ker,
        QuadraticMap.polar (criticalHessian I (ℓ' ∘ F) x).toBilinForm.toQuadraticMap w u = 0) :
    ((hσ.isNondegenerate.symplecticFormAt x).reduction
        (mvfderiv I F x).ker).quadraticPoissonBracket
      ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
        (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap hQ)
      ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
        (criticalHessian I (ℓ' ∘ F) x).toBilinForm.toQuadraticMap hQ') = 0 := by
  have hd : MDifferentiableAt I 𝓘(ℝ, G) F x := hF.mdifferentiableAt two_ne_zero
  have hU := (hσ.isNondegenerate.isCoisotropic_ker_mvfderiv_iff hd).2
    fun ℓ ℓ' ↦ (hcomm ℓ ℓ').self_of_nhds
  have hcrit {ℓ : G →L[ℝ] ℝ} (hℓ : ℓ.comp (mvfderiv I F x) = 0) :
      mvfderiv I (ℓ ∘ F) x = 0 := ContinuousLinearMap.ext fun u ↦ by
    rw [ℓ.mvfderiv_comp_apply hd]
    exact congr($hℓ u)
  exact (hσ.isNondegenerate.symplecticFormAt x).quadraticPoissonBracket_reducedQuadraticForm_eq_zero
    hU hQ hQ' (hσ.quadraticPoissonBracket_criticalHessian_eq_zero
      (ℓ.contMDiff.contMDiffAt.comp x hF) (ℓ'.contMDiff.contMDiffAt.comp x hF) (hcrit hℓ)
      (hcrit hℓ') (hcomm ℓ ℓ'))

/-- **The transversal Hamiltonian endomorphisms commute.** For a symplectic form, let the functions
`ℓ ∘ F` pairwise Poisson-commute near `x`, and let `ℓ` and `ℓ'` vanish on the image of `dF_x`.
Then the Hamiltonian endomorphisms of the transversal Hessians of `ℓ ∘ F` and `ℓ' ∘ F`,
endomorphisms of the transversal space `U ⧸ U^σ` of `U = ker dF_x` lying in its symplectic Lie
algebra, commute. -/
theorem commute_hamiltonianEnd_reducedQuadraticForm_criticalHessian
    (hF : ContMDiffAt I 𝓘(ℝ, G) 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0)
    {ℓ ℓ' : G →L[ℝ] ℝ} (hℓ : ℓ.comp (mvfderiv I F x) = 0) (hℓ' : ℓ'.comp (mvfderiv I F x) = 0)
    (hQ : ∀ w ∈ (mvfderiv I F x).ker ⊓
        (hσ.isNondegenerate.symplecticFormAt x).orthogonal (mvfderiv I F x).ker,
      ∀ u ∈ (mvfderiv I F x).ker,
        QuadraticMap.polar (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap w u = 0)
    (hQ' : ∀ w ∈ (mvfderiv I F x).ker ⊓
        (hσ.isNondegenerate.symplecticFormAt x).orthogonal (mvfderiv I F x).ker,
      ∀ u ∈ (mvfderiv I F x).ker,
        QuadraticMap.polar (criticalHessian I (ℓ' ∘ F) x).toBilinForm.toQuadraticMap w u = 0) :
    Commute
      (((hσ.isNondegenerate.symplecticFormAt x).reduction (mvfderiv I F x).ker).hamiltonianEnd
        ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
          (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap hQ))
      (((hσ.isNondegenerate.symplecticFormAt x).reduction (mvfderiv I F x).ker).hamiltonianEnd
        ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
          (criticalHessian I (ℓ' ∘ F) x).toBilinForm.toQuadraticMap hQ')) :=
  (SymplecticForm.quadraticPoissonBracket_eq_zero_iff _).1
    (hσ.quadraticPoissonBracket_reducedQuadraticForm_criticalHessian_eq_zero hF hcomm hℓ hℓ' hQ hQ')

/-- **Nondegeneracy through the normalizer.** For a symplectic form, when the functions `ℓ ∘ F`
pairwise Poisson-commute near `x`, the transversal Hessians Poisson-commute, so the Lie subalgebra
their Hamiltonian endomorphisms generate is their linear span. Hence `x` is a nondegenerate point
exactly when every quadratic form `R` on the transversal space whose Poisson brackets with the
transversal Hessians lie in their span lies in that span itself. -/
theorem isNondegeneratePoint_iff_forall_mem_span (hF : ContMDiffAt I 𝓘(ℝ, G) 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0) :
    hσ.isNondegenerate.IsNondegeneratePoint F x ↔
      ∀ R : QuadraticForm ℝ ((hσ.isNondegenerate.symplecticFormAt x).ReducedSpace
          (mvfderiv I F x).ker),
        (∀ ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0},
          ((hσ.isNondegenerate.symplecticFormAt x).reduction
              (mvfderiv I F x).ker).quadraticPoissonBracket R
              ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
                (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
                fun _ hw _ _ ↦ hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_mem_orthogonal
                  hF ℓ.property (hcomm ℓ.val) hw.2 _) ∈
            Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0} ↦
              (hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
                (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
                fun _ hw _ _ ↦ hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_mem_orthogonal
                  hF ℓ.property (hcomm ℓ.val) hw.2 _)) →
          R ∈ Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0} ↦
            (hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
              (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
              fun _ hw _ _ ↦ hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_mem_orthogonal
                hF ℓ.property (hcomm ℓ.val) hw.2 _) := by
  rw [hσ.isNondegenerate.isNondegeneratePoint_iff_of_poissonBracket hF hcomm]
  exact SymplecticForm.isNondegenerateQuadraticFamily_iff_forall_mem_span fun ℓ ℓ' ↦
    hσ.quadraticPoissonBracket_reducedQuadraticForm_criticalHessian_eq_zero hF hcomm
      ℓ.property ℓ'.property _ _

end IsSymplectic

/-! ### Integrable systems -/

namespace IsIntegrableSystem

variable {ι : Type*} [Fintype ι] {F : M → ι → ℝ}

/-- **Functions of the integrals of an integrable system Poisson-commute**: for continuous linear
functionals `ℓ` and `ℓ'` on `ℝ^ι`, the functions `ℓ ∘ F` and `ℓ' ∘ F` Poisson-commute everywhere,
since their differentials vanish on `ker dF`. -/
theorem poissonBracket_comp_eq_zero (h : σ.IsIntegrableSystem F) (hσ : σ.IsNondegenerate)
    (ℓ ℓ' : (ι → ℝ) →L[ℝ] ℝ) (x : M) : σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) x = 0 := by
  have hF : MDifferentiableAt I 𝓘(ℝ, ι → ℝ) F x := (h.contMDiff x).mdifferentiableAt (by simp)
  have hker (ℓ : (ι → ℝ) →L[ℝ] ℝ) :
      (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker ≤ (mvfderiv I (ℓ ∘ F) x).ker := fun v hv ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ℓ.mvfderiv_comp_apply hF,
      mvfderiv_apply_eq_mfderiv_apply]
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    rw [hv]
    exact ℓ.map_zero
  exact hσ.poissonBracket_eq_zero_of_ker_le (h.poissonBracket_eq_zero · · x) (hker ℓ) (hker ℓ')

variable [I.Boundaryless]

/-- **Nondegenerate points of an integrable system.** At every point `x` of an integrable system,
the critical Hessians of the functions `ℓ ∘ F` with `ℓ ∘ dF_x = 0` descend to the transversal
space, and `x` is a nondegenerate point exactly when they form a nondegenerate family there. -/
theorem isNondegeneratePoint_iff (h : σ.IsIntegrableSystem F) (hσ : σ.IsNondegenerate) (x : M) :
    hσ.IsNondegeneratePoint F x ↔
      ((hσ.symplecticFormAt x).reduction (mvfderiv I F x).ker).IsNondegenerateQuadraticFamily
        fun ℓ : {ℓ : (ι → ℝ) →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0} ↦
          (hσ.symplecticFormAt x).reducedQuadraticForm _
            (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
            fun _ hw _ _ ↦ hσ.polar_criticalHessian_eq_zero_of_mem_orthogonal
              ((h.contMDiff x).of_le (by simp)) ℓ.property
              (fun ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero hσ ℓ.val ℓ')) hw.2 _ :=
  hσ.isNondegeneratePoint_iff_of_poissonBracket ((h.contMDiff x).of_le (by simp))
    fun ℓ ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero hσ ℓ ℓ')

/-- **Regular points of an integrable system are nondegenerate.** -/
theorem isNondegeneratePoint_of_isRegularPoint (h : σ.IsIntegrableSystem F)
    (hσ : σ.IsNondegenerate) {x : M} (hx : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x) :
    hσ.IsNondegeneratePoint F x := by
  refine hσ.isNondegeneratePoint_of_two_mul_finrank_range ((h.contMDiff x).of_le (by simp))
    (fun ℓ ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero hσ ℓ ℓ')) ?_
  -- At a regular point `dF_x` is onto `ℝ^ι`, of dimension half that of `M`.
  have hr : (mvfderiv I F x).range = ⊤ :=
    LinearMap.range_eq_top.2 (isRegularPoint_iff_surjective_mvfderiv.1 hx)
  rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card, h.two_mul_card_eq_finrank]

/-- **The transversal Hamiltonian endomorphisms of an integrable system commute.** At every point
`x` of an integrable system on a symplectic manifold, for `ℓ` and `ℓ'` vanishing on the image of
`dF_x`, the Hamiltonian endomorphisms of the transversal Hessians of `ℓ ∘ F` and `ℓ' ∘ F` commute.
-/
theorem commute_hamiltonianEnd_reducedQuadraticForm_criticalHessian
    (h : σ.IsIntegrableSystem F) (hσ : σ.IsSymplectic) (x : M) {ℓ ℓ' : (ι → ℝ) →L[ℝ] ℝ}
    (hℓ : ℓ.comp (mvfderiv I F x) = 0) (hℓ' : ℓ'.comp (mvfderiv I F x) = 0) :
    Commute
      (((hσ.isNondegenerate.symplecticFormAt x).reduction (mvfderiv I F x).ker).hamiltonianEnd
        ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
          (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap
          fun _ hw _ _ ↦ hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_mem_orthogonal
            ((h.contMDiff x).of_le (by simp)) hℓ
            (fun ℓ'' ↦ Eventually.of_forall
              (h.poissonBracket_comp_eq_zero hσ.isNondegenerate ℓ ℓ'')) hw.2 _))
      (((hσ.isNondegenerate.symplecticFormAt x).reduction (mvfderiv I F x).ker).hamiltonianEnd
        ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
          (criticalHessian I (ℓ' ∘ F) x).toBilinForm.toQuadraticMap
          fun _ hw _ _ ↦ hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_mem_orthogonal
            ((h.contMDiff x).of_le (by simp)) hℓ'
            (fun ℓ'' ↦ Eventually.of_forall
              (h.poissonBracket_comp_eq_zero hσ.isNondegenerate ℓ' ℓ'')) hw.2 _)) :=
  hσ.commute_hamiltonianEnd_reducedQuadraticForm_criticalHessian
    ((h.contMDiff x).of_le (by simp))
    (fun ℓ ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero hσ.isNondegenerate ℓ ℓ'))
    hℓ hℓ' _ _

end IsIntegrableSystem

end SmoothTwoForm

end TauCeti
