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
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.CanonicalTransformation
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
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
  (`TauCeti.SmoothTwoForm.IsNondegenerate.orthogonal_ker_mvfderiv`, in
  `TauCeti.Geometry.Symplectic.Hamiltonian.Involutive`), so `U` is coisotropic exactly when the
  functions `ℓ ∘ F` Poisson-commute at `x`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isCoisotropic_ker_mvfderiv_iff`).
* **The Hessians descend.** If `f` is critical at `x` and `g` Poisson-commutes with `f` near `x`,
  then `X_g(x)` lies in the radical of the critical Hessian of `f`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.criticalHessian_hamiltonianVectorField_eq_zero`): the
  function `df(X_g) = {f, g}` vanishes near `x`, and its derivative at `x` is
  `v ↦ Hess f(v, X_g(x))` because `df_x = 0`. Hence, for `ℓ` vanishing on the image of `dF_x`, the
  critical Hessian of `ℓ ∘ F` vanishes on `U^σ` and descends to the transversal space
  `U ⧸ U^σ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.polar_criticalHessian_eq_zero_of_mem_orthogonal`), in
  the form required of a nondegenerate point when the functions `ℓ ∘ F` Poisson-commute
  (`TauCeti.SmoothTwoForm.IsNondegenerate.polar_criticalHessian_eq_zero_of_poissonBracket`). So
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
  `ω₀` of the chart (`TauCeti.SmoothTwoForm.IsSymplecticMapOn.poissonBracket_comp_symm`), the linear
  statement `TauCeti.SymplecticForm.quadraticPoissonBracket_hessianQuadraticForm_eq_zero` applies,
  and the differential of `κ` at `x` is a linear symplectomorphism carrying the critical Hessians
  to the coordinate Hessians
  (`TauCeti.toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph`), along which
  the quadratic Poisson bracket is natural
  (`TauCeti.SymplecticForm.IsSymplectomorphism.quadraticPoissonBracket_comp`). Since `U` is
  coisotropic and reduction commutes with the Poisson bracket, the transversal Hessians
  Poisson-commute for the reduced form and their Hamiltonian endomorphisms commute
  (`IsSymplectic.commute_hamiltonianEnd_reducedQuadraticForm_criticalHessian`, in the namespace
  `TauCeti.SmoothTwoForm`). Closedness of `σ` enters only through the Darboux chart.
  The span of the transversal Hessians is then a Lie subalgebra, and `x` is nondegenerate exactly
  when it is self-normalizing
  (`TauCeti.SmoothTwoForm.IsSymplectic.isNondegeneratePoint_iff_forall_mem_span`).

For an integrable system these give the descent and commutation of the transversal Hessians at
every point (`TauCeti.SmoothTwoForm.IsIntegrableSystem.polar_criticalHessian_eq_zero`,
`TauCeti.SmoothTwoForm.IsIntegrableSystem.isNondegeneratePoint_iff` and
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

/-! ### Hessians of critical functions along Hamiltonian vectors -/

section Boundaryless

variable [I.Boundaryless]

include hσ in
/-- **The Hamiltonian vector of a commuting function lies in the radical of the critical
Hessian.** If `f` is `C²` and critical at `x`, and `g` is `C²` at `x` and Poisson-commutes with `f`
on a neighbourhood of `x`, then the critical Hessian of `f` at `x` pairs every vector with
`X_g(x)` to zero. -/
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
  rw [h0.mvfderiv_eq, mvfderiv_const, zero_apply]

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
  have hfx : mvfderiv I (ℓ ∘ F) x = 0 := (ℓ.mvfderiv_comp hd).trans hℓ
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

/-- **The transversal Hessians of Poisson-commuting components descend.** When the functions
`ℓ ∘ F` pairwise Poisson-commute near `x`, the critical Hessian of every `ℓ ∘ F` with
`ℓ ∘ dF_x = 0` vanishes on `(U ∩ U^σ) × U` for `U = ker dF_x`, so it descends to the transversal
space. This is the descent condition of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsNondegeneratePoint`. -/
theorem polar_criticalHessian_eq_zero_of_poissonBracket (hF : ContMDiffAt I 𝓘(ℝ, G) 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0)
    (ℓ : G →L[ℝ] ℝ) (hℓ : ℓ.comp (mvfderiv I F x) = 0) :
    ∀ w ∈ (mvfderiv I F x).ker ⊓ (hσ.symplecticFormAt x).orthogonal (mvfderiv I F x).ker,
      ∀ u ∈ (mvfderiv I F x).ker,
        QuadraticMap.polar (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap w u = 0 :=
  fun _ hw _ _ ↦ hσ.polar_criticalHessian_eq_zero_of_mem_orthogonal hF hℓ (hcomm ℓ) hw.2 _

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
            (hσ.polar_criticalHessian_eq_zero_of_poissonBracket hF hcomm ℓ.val ℓ.property) :=
  ⟨fun h ↦ h.isNondegenerateQuadraticFamily, fun h ↦
    ⟨hF, hσ.polar_criticalHessian_eq_zero_of_poissonBracket hF hcomm, h⟩⟩

/-- **Points where `dF_x` has half-maximal rank are nondegenerate.** If the functions `ℓ ∘ F`
Poisson-commute near `x` and `dF_x` has rank `n` on a manifold of dimension `2 n`, the transversal
space is zero and `x` is a nondegenerate point. -/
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
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hκ : σ.IsSymplecticMapOn ω₀.constSmooth κ κ.source := isSymplecticMapOn_iff.2
    fun y hy v w ↦ (ω₀.eval₂_constSmooth_mfderiv_eq κ y v w).trans (hκσ y hy v w).symm
  have h := ω₀.quadraticPoissonBracket_hessianQuadraticForm_eq_zero
    (κ.contDiffAt_comp_symm (by simp) hxs hf) (κ.contDiffAt_comp_symm (by simp) hxs hg)
    (κ.fderiv_comp_symm_eq_zero (by simp) hxs (hf.mdifferentiableAt two_ne_zero) hfx)
    (κ.fderiv_comp_symm_eq_zero (by simp) hxs (hg.mdifferentiableAt two_ne_zero) hgx)
    (SymplecticForm.poissonBracket_constSmooth ω₀ (f ∘ κ.symm) (g ∘ κ.symm) ▸
      hκ.poissonBracket_comp_symm_eventuallyEq_zero (by simp) hxs hfg)
  rw [SymplecticForm.quadraticPoissonBracket_smul_left,
    SymplecticForm.quadraticPoissonBracket_smul_right, smul_smul, smul_eq_zero] at h
  -- The differential of `κ` at `x` is a linear symplectomorphism from `σ_x` to `ω₀`, along which
  -- the quadratic Poisson bracket is natural.
  obtain ⟨e, he⟩ := κ.isInvertible_mfderiv (by simp) hxs
  have hsymp : SymplecticForm.IsSymplectomorphism (hσ.isNondegenerate.symplecticFormAt x) ω₀
      e.toLinearEquiv := SymplecticForm.isSymplectomorphism_iff.2 fun u w ↦ by
    rw [IsNondegenerate.symplecticFormAt_apply, hκσ x hxs,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, ← he]
    -- Both sides apply `ω₀` to `e u` and `e w`, read once in `E` and once in the tangent space
    -- `TangentSpace 𝓘(ℝ, E) (κ x)`, which is `E` by definition.
    rfl
  rw [toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph (by simp) hxs hf hfx,
    toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph (by simp) hxs hg hgx,
    ← he, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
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
  exact (hσ.isNondegenerate.symplecticFormAt x).quadraticPoissonBracket_reducedQuadraticForm_eq_zero
    hU hQ hQ' (hσ.quadraticPoissonBracket_criticalHessian_eq_zero
      (ℓ.contMDiff.contMDiffAt.comp x hF) (ℓ'.contMDiff.contMDiffAt.comp x hF)
      ((ℓ.mvfderiv_comp hd).trans hℓ) ((ℓ'.mvfderiv_comp hd).trans hℓ') (hcomm ℓ ℓ'))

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
                (hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_poissonBracket hF hcomm ℓ.val
                  ℓ.property)) ∈
            Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0} ↦
              (hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
                (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
                (hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_poissonBracket hF hcomm ℓ.val
                  ℓ.property))) →
          R ∈ Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0} ↦
            (hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
              (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
              (hσ.isNondegenerate.polar_criticalHessian_eq_zero_of_poissonBracket hF hcomm ℓ.val
                ℓ.property)) := by
  rw [hσ.isNondegenerate.isNondegeneratePoint_iff_of_poissonBracket hF hcomm]
  exact SymplecticForm.isNondegenerateQuadraticFamily_iff_forall_mem_span fun ℓ ℓ' ↦
    hσ.quadraticPoissonBracket_reducedQuadraticForm_criticalHessian_eq_zero hF hcomm
      ℓ.property ℓ'.property _ _

end IsSymplectic

/-! ### Integrable systems -/

namespace IsIntegrableSystem

variable {ι : Type*} [Fintype ι] {F : M → ι → ℝ}

variable [I.Boundaryless]

/-- **The transversal Hessians of an integrable system descend.** At every point `x` of an
integrable system, the critical Hessian of every `ℓ ∘ F` with `ℓ ∘ dF_x = 0` vanishes on
`(U ∩ U^σ) × U` for `U = ker dF_x`, so it descends to the transversal space. -/
theorem polar_criticalHessian_eq_zero (h : σ.IsIntegrableSystem F) (hσ : σ.IsNondegenerate)
    (x : M) (ℓ : (ι → ℝ) →L[ℝ] ℝ) (hℓ : ℓ.comp (mvfderiv I F x) = 0) :
    ∀ w ∈ (mvfderiv I F x).ker ⊓ (hσ.symplecticFormAt x).orthogonal (mvfderiv I F x).ker,
      ∀ u ∈ (mvfderiv I F x).ker,
        QuadraticMap.polar (criticalHessian I (ℓ ∘ F) x).toBilinForm.toQuadraticMap w u = 0 :=
  hσ.polar_criticalHessian_eq_zero_of_poissonBracket ((h.contMDiff x).of_le (by simp))
    (fun ℓ ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero ℓ ℓ')) ℓ hℓ

/-- **Nondegenerate points of an integrable system.** At every point `x` of an integrable system,
the critical Hessians of the functions `ℓ ∘ F` with `ℓ ∘ dF_x = 0` descend to the transversal
space, and `x` is a nondegenerate point exactly when they form a nondegenerate family there. -/
theorem isNondegeneratePoint_iff (h : σ.IsIntegrableSystem F) (hσ : σ.IsNondegenerate) (x : M) :
    hσ.IsNondegeneratePoint F x ↔
      ((hσ.symplecticFormAt x).reduction (mvfderiv I F x).ker).IsNondegenerateQuadraticFamily
        fun ℓ : {ℓ : (ι → ℝ) →L[ℝ] ℝ // ℓ.comp (mvfderiv I F x) = 0} ↦
          (hσ.symplecticFormAt x).reducedQuadraticForm _
            (criticalHessian I (ℓ.val ∘ F) x).toBilinForm.toQuadraticMap
            (h.polar_criticalHessian_eq_zero hσ x ℓ.val ℓ.property) :=
  hσ.isNondegeneratePoint_iff_of_poissonBracket ((h.contMDiff x).of_le (by simp))
    fun ℓ ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero ℓ ℓ')

/-- **Regular points of an integrable system are nondegenerate.** -/
theorem isNondegeneratePoint_of_isRegularPoint (h : σ.IsIntegrableSystem F)
    (hσ : σ.IsNondegenerate) {x : M} (hx : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x) :
    hσ.IsNondegeneratePoint F x := by
  refine hσ.isNondegeneratePoint_of_two_mul_finrank_range ((h.contMDiff x).of_le (by simp))
    (fun ℓ ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero ℓ ℓ')) ?_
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
          (h.polar_criticalHessian_eq_zero hσ.isNondegenerate x ℓ hℓ)))
      (((hσ.isNondegenerate.symplecticFormAt x).reduction (mvfderiv I F x).ker).hamiltonianEnd
        ((hσ.isNondegenerate.symplecticFormAt x).reducedQuadraticForm _
          (criticalHessian I (ℓ' ∘ F) x).toBilinForm.toQuadraticMap
          (h.polar_criticalHessian_eq_zero hσ.isNondegenerate x ℓ' hℓ'))) :=
  hσ.commute_hamiltonianEnd_reducedQuadraticForm_criticalHessian
    ((h.contMDiff x).of_le (by simp))
    (fun ℓ ℓ' ↦ Eventually.of_forall (h.poissonBracket_comp_eq_zero ℓ ℓ'))
    hℓ hℓ' _ _

end IsIntegrableSystem

end SmoothTwoForm

end TauCeti
