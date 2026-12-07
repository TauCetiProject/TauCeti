/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.NondegenerateRankZero
public import TauCeti.Geometry.Symplectic.LinearReduction
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic.Reduction
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Comp
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Nondegenerate points of positive rank

Let `F : E → G` be a `C²` map on a finite-dimensional symplectic vector space `(E, ω)`, the local
model of an integrable system near a point `x`. Write `U = ker dF_x` and `W = U^ω` for its
symplectic complement. The Hamiltonian vectors `X_{ℓ ∘ F}(x)`, for linear functionals `ℓ` on `G`,
span `W` (`TauCeti.SymplecticForm.orthogonal_ker_fderiv`), so `U` is coisotropic, `W ⊆ U`,
exactly when the functions `ℓ ∘ F` Poisson-commute at `x`
(`TauCeti.SymplecticForm.isCoisotropic_ker_fderiv_iff`). The **transversal space** at `x` is then
the reduced space `U ⧸ W` of linear symplectic reduction (`TauCeti.SymplecticForm.ReducedSpace`).
If `dF_x` has rank `r` and `dim E = 2 n`, it is a symplectic vector space of dimension
`2 (n - r)` (`TauCeti.SymplecticForm.finrank_reducedSpace_ker_fderiv`).

For `ℓ` vanishing on the image of `dF_x`, the function `ℓ ∘ F` is critical at `x`, so its Hessian
is a well-defined quadratic form on `E`. When the functions `ℓ' ∘ F` Poisson-commute with `ℓ ∘ F`
on a neighbourhood of `x`, the derivative of `d(ℓ ∘ F)(X_{ℓ' ∘ F}) = 0` at `x` shows that the
vectors `X_{ℓ' ∘ F}(x)` lie in the radical of that Hessian
(`TauCeti.SymplecticForm.polar_hessianQuadraticForm_hamiltonianVectorField_eq_zero`). Hence the
whole of `W` does (`TauCeti.SymplecticForm.polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal`),
and the restriction of the Hessian to `U` descends to a quadratic form on the transversal space
(`TauCeti.SymplecticForm.reducedQuadraticForm`). These transversal Hessians are the rank-zero data
of the singular point in the directions transverse to the orbit of the local Hamiltonian action.
Like the Hessians at a critical point, they Poisson-commute, now for the reduced symplectic form
(`quadraticPoissonBracket_reducedQuadraticForm_hessianQuadraticForm_eq_zero`, in the namespace
`TauCeti.SymplecticForm`): the Hessians Poisson-commute on `E`, the Hamiltonian endomorphism of
each preserves `U` and `W` and induces that of its transversal Hessian, and reduction commutes
with the Poisson bracket. So their Hamiltonian endomorphisms commute
(`TauCeti.SymplecticForm.commute_hamiltonianEnd_reducedQuadraticForm_hessianQuadraticForm`), with
no nondegeneracy assumed.

Following Eliasson and Bolsinov–Fomenko, `x` is a **nondegenerate point** of `F`
(`TauCeti.SymplecticForm.IsNondegeneratePoint`) when the transversal Hessians form a nondegenerate
family on the transversal space, that is, their Hamiltonian endomorphisms generate a Cartan
subalgebra of `sp(U ⧸ W)`. The definition records the descent of the Hessians as a field, which
holds automatically for Poisson-commuting components
(`TauCeti.SymplecticForm.isNondegeneratePoint_iff_of_poissonBracket`). It extends the rank-zero
notion: at a critical point the transversal space is `E` itself and the definition agrees with
`TauCeti.SymplecticForm.IsNondegenerateRankZeroPoint`
(`TauCeti.SymplecticForm.isNondegeneratePoint_iff_isNondegenerateRankZeroPoint`). At a regular
point of a Poisson-commuting family of maximal rank `n` the transversal space is zero and the
point is nondegenerate (`TauCeti.SymplecticForm.isNondegeneratePoint_of_two_mul_finrank_range`).
Williamson's classification of the rank-zero data on the transversal space into elliptic,
hyperbolic and focus-focus blocks is thereby the classification of nondegenerate points of rank
`r`.

Nondegeneracy is a property of the singular point, not of the chosen coordinates on the source
or target. Composing `F` with a `C²` map `g` whose differential at `F x` has a continuous linear
left inverse changes neither `ker dF_x` nor, on it, the Hessians of the critical functions
(`ContinuousLinearMap.hessianQuadraticForm_comp_comp_apply_of_fderiv_apply_eq_zero`), so `x` is a
nondegenerate point of `g ∘ F` exactly when it is one of `F`
(`TauCeti.SymplecticForm.isNondegeneratePoint_comp_iff`), and at a critical point the same holds
for nondegenerate rank-zero points
(`TauCeti.SymplecticForm.isNondegenerateRankZeroPoint_comp_iff`). Precomposing with a `C²` map
`φ` whose differential at `y` is a linear symplectomorphism, for instance a canonical
transformation, pulls the Hessians of the critical functions back along `dφ_y`, and `dφ_y`
induces a symplectomorphism of transversal spaces carrying one family of transversal Hessians to
the other (`TauCeti.SymplecticForm.isTransversallyNondegenerate_comp_iff`). So `y` is a
nondegenerate point of `F ∘ φ` exactly when `φ y` is one of `F`
(`TauCeti.SymplecticForm.isNondegeneratePoint_comp_right_iff_of_isSymplectomorphism`). Since
`dφ_y` is invertible, `y` is a critical point of `F ∘ φ` exactly when `φ y` is one of `F`, so the
rank-zero version follows
(`TauCeti.SymplecticForm.isNondegenerateRankZeroPoint_comp_right_iff_of_isSymplectomorphism`).

## Main definitions

* `TauCeti.SymplecticForm.IsNondegeneratePoint ω F x`: the transversal Hessians of `F` at `x`
  form a nondegenerate family on the transversal space.
* `TauCeti.SymplecticForm.IsTransversallyNondegenerate ω T Q`: the unbundled content of this
  notion for a linear map `T` and a family of quadratic forms `Q`, shared with the manifold notion.

## Main results

* `TauCeti.SymplecticForm.orthogonal_ker_fderiv`: `(ker dF_x)^ω` is spanned by the vectors
  `X_{ℓ ∘ F}(x)`.
* `TauCeti.SymplecticForm.isCoisotropic_ker_fderiv_iff`: `ker dF_x` is coisotropic exactly when
  the functions `ℓ ∘ F` Poisson-commute at `x`.
* `TauCeti.SymplecticForm.poissonBracket_comp_eq_zero`,
  `TauCeti.SymplecticForm.poissonBracket_comp_eventuallyEq_zero`: if the components of
  `F : E → (ι → ℝ)` Poisson-commute, so do all functions `ℓ ∘ F`.
* `TauCeti.SymplecticForm.finrank_reducedSpace_ker_fderiv`: the transversal space has dimension
  `dim E - 2 rank dF_x`.
* `TauCeti.SymplecticForm.polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal`: the Hessians of
  critical functions `ℓ ∘ F` vanish on `(ker dF_x)^ω` for Poisson-commuting components.
* `SymplecticForm.quadraticPoissonBracket_reducedQuadraticForm_hessianQuadraticForm_eq_zero`,
  `TauCeti.SymplecticForm.commute_hamiltonianEnd_reducedQuadraticForm_hessianQuadraticForm`: for
  Poisson-commuting components the transversal Hessians Poisson-commute, and their Hamiltonian
  endomorphisms commute.
* `TauCeti.SymplecticForm.isNondegeneratePoint_iff_forall_mem_span`: for Poisson-commuting
  components, nondegeneracy is self-normalization of the span of the transversal Hessians.
* `TauCeti.SymplecticForm.span_range_hessianQuadraticForm_of_fderiv_eq_zero`: at a critical point
  the Hessians of the critical functions `ℓ ∘ F` span the same space as those of all `ℓ ∘ F`.
* `TauCeti.SymplecticForm.isNondegeneratePoint_iff_isNondegenerateRankZeroPoint`: at a critical
  point, nondegeneracy is rank-zero nondegeneracy.
* `TauCeti.SymplecticForm.isNondegeneratePoint_quadraticForm_iff`: a critical point of a quadratic
  form `Q` is nondegenerate exactly when the line of `Q` is a nondegenerate family.
* `TauCeti.SymplecticForm.isNondegeneratePoint_of_two_mul_finrank_range`: regular points of
  maximal rank are nondegenerate.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism_range_reducedQuadraticForm_eq`,
  `TauCeti.SymplecticForm.isTransversallyNondegenerate_comp_iff`: along a linear
  symplectomorphism the transversal forms correspond through a symplectomorphism of reduced
  spaces, so transversal nondegeneracy is invariant under linear symplectomorphisms.
* `TauCeti.SymplecticForm.forall_polar_hessianQuadraticForm_comp_eq_zero_iff`,
  `TauCeti.SymplecticForm.span_range_reducedQuadraticForm_hessianQuadraticForm_comp_eq`: under
  reparametrization of the values, the transversal Hessians of `g ∘ F` descend exactly when those
  of `F` do, and then span the same space.
* `TauCeti.SymplecticForm.isNondegeneratePoint_comp_iff`,
  `TauCeti.SymplecticForm.isNondegenerateRankZeroPoint_comp_iff`: invariance under
  reparametrization of the values.
* `TauCeti.SymplecticForm.isNondegeneratePoint_comp_right_iff_of_isSymplectomorphism`: invariance
  under maps whose differential is a linear symplectomorphism, such as canonical transformations.
* `TauCeti.SymplecticForm.isNondegenerateRankZeroPoint_comp_right_iff_of_isSymplectomorphism`: the
  same invariance for nondegenerate rank-zero points.

## References

* L. H. Eliasson, *Normal forms for Hamiltonian systems with Poisson commuting integrals —
  elliptic case*, Commentarii Mathematici Helvetici 65 (1990), 4–35.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Chapter 1.
-/

public section

noncomputable section

open Module Filter Topology

namespace TauCeti.SymplecticForm

/-! ### The symplectic complement of `ker dF_x` -/

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] (ω : SymplecticForm E) {F : E → G} {x : E}

/-- The Hamiltonian vector `X_{ℓ ∘ F}(x)` pairs with `v` to `ℓ (dF_x v)`. -/
theorem apply_hamiltonianVectorField_comp (ℓ : G →L[ℝ] ℝ) (hF : DifferentiableAt ℝ F x) (v : E) :
    ω (ω.hamiltonianVectorField (ℓ ∘ F) x) v = ℓ (fderiv ℝ F x v) := by
  rw [apply_hamiltonianVectorField, fderiv_comp x ℓ.differentiableAt hF, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]

/-- The symplectic complement of the span of the Hamiltonian vectors `X_{ℓ ∘ F}(x)` is the kernel
of `dF_x`. -/
theorem orthogonal_span_hamiltonianVectorField_comp (hF : DifferentiableAt ℝ F x) :
    ω.orthogonal (Submodule.span ℝ
        (Set.range fun ℓ : G →L[ℝ] ℝ ↦ ω.hamiltonianVectorField (ℓ ∘ F) x)) =
      (fderiv ℝ F x).ker := by
  ext v
  rw [mem_orthogonal_span_iff, Set.forall_mem_range, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  simp only [apply_hamiltonianVectorField_comp ω _ hF]
  exact ⟨SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ), fun h ℓ ↦ by rw [h, map_zero]⟩

/-- **The symplectic complement of `ker dF_x`** is spanned by the Hamiltonian vectors
`X_{ℓ ∘ F}(x)` of the functions `ℓ ∘ F`, for `ℓ` a continuous linear functional on `G`. -/
theorem orthogonal_ker_fderiv (hF : DifferentiableAt ℝ F x) :
    ω.orthogonal ((fderiv ℝ F x).ker) =
      Submodule.span ℝ (Set.range fun ℓ : G →L[ℝ] ℝ ↦ ω.hamiltonianVectorField (ℓ ∘ F) x) := by
  rw [← orthogonal_span_hamiltonianVectorField_comp ω hF, orthogonal_orthogonal]

/-- **`ker dF_x` is coisotropic exactly when the functions `ℓ ∘ F` Poisson-commute at `x`.** -/
theorem isCoisotropic_ker_fderiv_iff (hF : DifferentiableAt ℝ F x) :
    ω.IsCoisotropic ((fderiv ℝ F x).ker) ↔
      ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) x = 0 := by
  rw [isCoisotropic_iff_le, orthogonal_ker_fderiv ω hF, Submodule.span_le, Set.range_subset_iff]
  refine forall_congr' fun ℓ' ↦ ?_
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  -- `{ℓ' ∘ F, ℓ ∘ F}(x) = -ℓ (dF_x X_{ℓ' ∘ F}(x))`.
  have hbr : ∀ ℓ : G →L[ℝ] ℝ, ω.poissonBracket (ℓ' ∘ F) (ℓ ∘ F) x =
      -ℓ (fderiv ℝ F x (ω.hamiltonianVectorField (ℓ' ∘ F) x)) := fun ℓ ↦ by
    rw [poissonBracket_def, ← apply_hamiltonianVectorField_comp ω ℓ hF, ω.neg_eq]
  simp only [hbr, neg_eq_zero]
  exact ⟨fun h ℓ ↦ by rw [h, map_zero], SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)⟩

/-- **Functions of Poisson-commuting components Poisson-commute.** If the components `F_i` of
`F : E → (ι → ℝ)` pairwise Poisson-commute at a point where `F` is differentiable, then so do all
functions `ℓ ∘ F`, for `ℓ` a continuous linear functional on `ι → ℝ`. -/
theorem poissonBracket_comp_eq_zero {ι : Type*} [Finite ι] {F : E → ι → ℝ}
    (hF : DifferentiableAt ℝ F x) (hcomm : ∀ i j, ω.poissonBracket (F · i) (F · j) x = 0)
    (ℓ ℓ' : (ι → ℝ) →L[ℝ] ℝ) : ω.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) x = 0 := by
  have := Fintype.ofFinite ι
  have hproj (i : ι) : ContinuousLinearMap.proj (R := ℝ) i ∘ F = (F · i) :=
    funext fun y ↦ ContinuousLinearMap.proj_apply i (F y)
  -- `dF_x X_{ℓ' ∘ F}(x)` has components `{F_i, ℓ' ∘ F}(x)`.
  have hcomp (ℓ' : (ι → ℝ) →L[ℝ] ℝ) (i : ι) :
      fderiv ℝ F x (ω.hamiltonianVectorField (ℓ' ∘ F) x) i =
        ω.poissonBracket (F · i) (ℓ' ∘ F) x := by
    rw [poissonBracket_def, ← hproj, apply_hamiltonianVectorField_comp ω _ hF,
      ContinuousLinearMap.proj_apply]
  -- Each `X_{F_j}(x)` lies in `ker dF_x`, hence so does each `X_{ℓ' ∘ F}(x)`.
  have hX (ℓ' : (ι → ℝ) →L[ℝ] ℝ) : fderiv ℝ F x (ω.hamiltonianVectorField (ℓ' ∘ F) x) = 0 := by
    have hXj (j : ι) : fderiv ℝ F x (ω.hamiltonianVectorField (F · j) x) = 0 :=
      funext fun i ↦ by rw [← hproj j, hcomp, hproj, hcomm, Pi.zero_apply]
    funext i
    rw [hcomp, ← neg_poissonBracket, poissonBracket_def,
      apply_hamiltonianVectorField_comp ω _ hF, hXj, map_zero, neg_zero, Pi.zero_apply]
  rw [poissonBracket_def, apply_hamiltonianVectorField_comp ω _ hF, hX, map_zero]

/-- **Functions of Poisson-commuting components Poisson-commute near a point.** If `F : E → (ι → ℝ)`
is differentiable near `x` and its components `F_i` pairwise Poisson-commute near `x`, then so do
all functions `ℓ ∘ F`, for `ℓ` a continuous linear functional on `ι → ℝ`. -/
theorem poissonBracket_comp_eventuallyEq_zero {ι : Type*} [Finite ι] {F : E → ι → ℝ}
    (hF : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y)
    (hcomm : ∀ i j, ω.poissonBracket (F · i) (F · j) =ᶠ[𝓝 x] 0) (ℓ ℓ' : (ι → ℝ) →L[ℝ] ℝ) :
    ω.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) =ᶠ[𝓝 x] 0 := by
  filter_upwards [hF, eventually_all.2 fun i ↦ eventually_all.2 (hcomm i)] with y hy hc
  exact ω.poissonBracket_comp_eq_zero hy hc ℓ ℓ'

/-- **The dimension of the transversal space.** If the functions `ℓ ∘ F` Poisson-commute at `x`,
the reduced space of `ker dF_x` has dimension `dim E - 2 rank dF_x`; for `dim E = 2 n` and rank
`r` this is `2 (n - r)`. -/
theorem finrank_reducedSpace_ker_fderiv (hF : DifferentiableAt ℝ F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) x = 0) :
    finrank ℝ (ω.ReducedSpace ((fderiv ℝ F x).ker)) +
        2 * finrank ℝ ((fderiv ℝ F x).range) = finrank ℝ E := by
  have h := ((isCoisotropic_ker_fderiv_iff ω hF).2 hcomm).finrank_reducedSpace_add_finrank
  have h' := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F x : E →ₗ[ℝ] G)
  omega

end Kernel

/-! ### Hessians of critical functions along Hamiltonian vectors -/

section Hessian

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] (ω : SymplecticForm E) {F : E → G} {x : E}

/-- **Hessians of critical components vanish on `(ker dF_x)^ω`.** Let `F` be `C²` at `x` and let
`ℓ` vanish on the image of `dF_x`. If every function `ℓ' ∘ F` Poisson-commutes with `ℓ ∘ F` on a
neighbourhood of `x`, then the Hessian of `ℓ ∘ F` at `x` pairs every vector of the symplectic
complement of `ker dF_x` with every vector to zero. -/
theorem polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal (hF : ContDiffAt ℝ 2 F x)
    {ℓ : G →L[ℝ] ℝ} (hℓ : ℓ.comp (fderiv ℝ F x) = 0)
    (hcomm : ∀ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ' ∘ F) (ℓ ∘ F) =ᶠ[𝓝 x] 0) {w : E}
    (hw : w ∈ ω.orthogonal ((fderiv ℝ F x).ker)) (v : E) :
    QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w v = 0 := by
  have hd := hF.differentiableAt (by norm_num)
  rw [orthogonal_ker_fderiv ω hd] at hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ℓ', rfl⟩ := hy
    exact ω.polar_hessianQuadraticForm_hamiltonianVectorField_eq_zero
      (ℓ.contDiff.contDiffAt.comp x hF)
      (by rw [fderiv_comp x ℓ.differentiableAt hd, ContinuousLinearMap.fderiv, hℓ])
      (ℓ'.contDiff.contDiffAt.comp x hF) (hcomm ℓ') v
  | zero => simp
  | add y z _ _ hy hz => rw [QuadraticMap.polar_add_left, hy, hz, add_zero]
  | smul c y _ hy => rw [QuadraticMap.polar_smul_left, hy, smul_zero]

end Hessian

/-! ### Transversal nondegeneracy -/

section Transversal

variable {V V' G : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  [FiniteDimensional ℝ V'] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The common content of the linear and the manifold notion of a nondegenerate point, for the
differential `T` of the map and the Hessians `Q ℓ` of the functions `ℓ ∘ F`: the forms `Q ℓ` with
`ℓ ∘ T = 0` descend to the reduced space of `ker T` and form a nondegenerate family there. -/
structure IsTransversallyNondegenerate (ω₁ : SymplecticForm V) (T : V →L[ℝ] G)
    (Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V) : Prop where
  /-- The forms `Q ℓ` with `ℓ ∘ T = 0` vanish on `(U ∩ U^ω₁) × U` for `U = ker T`, so they
  descend to the reduced space of `U`. -/
  polar_eq_zero : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → ∀ w ∈ T.ker ⊓ ω₁.orthogonal T.ker,
    ∀ u ∈ T.ker, QuadraticMap.polar (Q ℓ) w u = 0
  /-- The descended forms form a nondegenerate family on the reduced space of `ker T`. -/
  isNondegenerateQuadraticFamily : (ω₁.reduction T.ker).IsNondegenerateQuadraticFamily
    fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ↦
      ω₁.reducedQuadraticForm _ (Q ℓ.val) (polar_eq_zero ℓ.val ℓ.property)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- **The transversal forms along a linear symplectomorphism.** Let `e : V ≃ V'` carry `ω₁` to
`ω₂`, let `T : V' → G` be linear, and let the forms `Q' ℓ` on `V` be the pullbacks along `e` of the
forms `Q ℓ` on `V'` whenever `ℓ ∘ T = 0`. If both families descend, to the reduced spaces of
`ker (T ∘ e)` and of `ker T`, then some linear symplectomorphism `c` between these reduced spaces
(the one induced by `e`, `TauCeti.SymplecticForm.reducedSpaceCongr`) carries the descended forms
`Q ℓ` to the descended forms `Q' ℓ`: both families have the same range up to `c`. -/
theorem exists_isSymplectomorphism_range_reducedQuadraticForm_eq {ω₁ : SymplecticForm V}
    {ω₂ : SymplecticForm V'} (e : V ≃L[ℝ] V') (he : IsSymplectomorphism ω₁ ω₂ e.toLinearEquiv)
    (T : V' →L[ℝ] G) {Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V'}
    {Q' : (G →L[ℝ] ℝ) → QuadraticForm ℝ V}
    (hQ : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → Q' ℓ = (Q ℓ).comp (e.toLinearEquiv : V →ₗ[ℝ] V'))
    (hD : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → ∀ w ∈ T.ker ⊓ ω₂.orthogonal T.ker, ∀ u ∈ T.ker,
      QuadraticMap.polar (Q ℓ) w u = 0)
    (hD' : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp (T.comp (e : V →L[ℝ] V')) = 0 →
      ∀ w ∈ (T.comp (e : V →L[ℝ] V')).ker ⊓ ω₁.orthogonal (T.comp (e : V →L[ℝ] V')).ker,
        ∀ u ∈ (T.comp (e : V →L[ℝ] V')).ker, QuadraticMap.polar (Q' ℓ) w u = 0) :
    ∃ c : ω₁.ReducedSpace (T.comp (e : V →L[ℝ] V')).ker ≃ₗ[ℝ] ω₂.ReducedSpace T.ker,
      IsSymplectomorphism (ω₁.reduction _) (ω₂.reduction _) c ∧
        Set.range (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (T.comp (e : V →L[ℝ] V')) = 0} ↦
            ω₁.reducedQuadraticForm _ (Q' ℓ.val) (hD' ℓ.val ℓ.property)) =
          Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ↦
            (ω₂.reducedQuadraticForm _ (Q ℓ.val) (hD ℓ.val ℓ.property)).comp (c : _ →ₗ[ℝ] _) := by
  -- `e` carries `ker (T ∘ e)` onto `ker T`.
  have hU : (T.comp (e : V →L[ℝ] V')).ker.map (e.toLinearEquiv : V →ₗ[ℝ] V') = T.ker :=
    Submodule.map_comap_eq_of_surjective e.surjective T.ker
  refine ⟨reducedSpaceCongr ω₁ ω₂ e.toLinearEquiv he hU,
    isSymplectomorphism_reducedSpaceCongr e.toLinearEquiv he hU, ?_⟩
  -- Reindexing the functionals killing the image of `T ∘ e` by those killing the image of `T`.
  let r : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ≃
      {ℓ : G →L[ℝ] ℝ // ℓ.comp (T.comp (e : V →L[ℝ] V')) = 0} :=
    Equiv.subtypeEquivRight fun ℓ ↦ by
      rw [← ContinuousLinearMap.comp_assoc]
      exact (ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ e).symm
  -- The reduced forms of the `Q' ℓ` are those of the `Q ℓ`, read through the induced map.
  refine (r.surjective.range_comp _).symm.trans (congrArg Set.range (funext fun ℓ ↦ ?_))
  rw [Function.comp_apply, reducedQuadraticForm_comp_reducedSpaceCongr
    (hQe := (forall_polar_comp_eq_zero_iff _ he hU _).2 (hD ℓ.val ℓ.property))]
  congr 1
  exact hQ ℓ.val ℓ.property

/-- **Transport of transversal nondegeneracy along a linear symplectomorphism.** Let
`e : V ≃ V'` carry `ω₁` to `ω₂` and let `T : V' → G` be linear. If the forms `Q' ℓ` on `V` are the
pullbacks along `e` of the forms `Q ℓ` on `V'` whenever `ℓ ∘ T = 0`, then `(T ∘ e, Q')` is
transversally nondegenerate for `ω₁` exactly when `(T, Q)` is for `ω₂`: `e` carries `ker (T ∘ e)`
onto `ker T` and induces a symplectomorphism of the reduced spaces through which the reduced
forms correspond. -/
theorem isTransversallyNondegenerate_comp_iff {ω₁ : SymplecticForm V}
    {ω₂ : SymplecticForm V'} (e : V ≃L[ℝ] V') (he : IsSymplectomorphism ω₁ ω₂ e.toLinearEquiv)
    (T : V' →L[ℝ] G) {Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V'}
    {Q' : (G →L[ℝ] ℝ) → QuadraticForm ℝ V}
    (hQ : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → Q' ℓ = (Q ℓ).comp (e.toLinearEquiv : V →ₗ[ℝ] V')) :
    IsTransversallyNondegenerate ω₁ (T.comp (e : V →L[ℝ] V')) Q' ↔
      IsTransversallyNondegenerate ω₂ T Q := by
  -- `e` carries `ker (T ∘ e)` onto `ker T`.
  have hU : (T.comp (e : V →L[ℝ] V')).ker.map (e.toLinearEquiv : V →ₗ[ℝ] V') = T.ker :=
    Submodule.map_comap_eq_of_surjective e.surjective T.ker
  have hdesc : (∀ ℓ : G →L[ℝ] ℝ, ℓ.comp (T.comp (e : V →L[ℝ] V')) = 0 →
        ∀ w ∈ (T.comp (e : V →L[ℝ] V')).ker ⊓ ω₁.orthogonal (T.comp (e : V →L[ℝ] V')).ker,
          ∀ u ∈ (T.comp (e : V →L[ℝ] V')).ker, QuadraticMap.polar (Q' ℓ) w u = 0) ↔
      ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → ∀ w ∈ T.ker ⊓ ω₂.orthogonal T.ker, ∀ u ∈ T.ker,
        QuadraticMap.polar (Q ℓ) w u = 0 := by
    refine forall_congr' fun ℓ ↦ ?_
    rw [← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ e]
    refine imp_congr_right fun hℓT ↦ ?_
    rw [hQ ℓ hℓT]
    exact forall_polar_comp_eq_zero_iff _ he hU (Q ℓ)
  -- Once the forms descend, the two reduced families agree up to a symplectomorphism.
  have key (hD : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → ∀ w ∈ T.ker ⊓ ω₂.orthogonal T.ker,
      ∀ u ∈ T.ker, QuadraticMap.polar (Q ℓ) w u = 0) :
      (ω₁.reduction (T.comp (e : V →L[ℝ] V')).ker).IsNondegenerateQuadraticFamily
          (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (T.comp (e : V →L[ℝ] V')) = 0} ↦
            ω₁.reducedQuadraticForm _ (Q' ℓ.val) (hdesc.2 hD ℓ.val ℓ.property)) ↔
        (ω₂.reduction T.ker).IsNondegenerateQuadraticFamily
          fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ↦
            ω₂.reducedQuadraticForm _ (Q ℓ.val) (hD ℓ.val ℓ.property) := by
    obtain ⟨c, hc, hr⟩ :=
      exists_isSymplectomorphism_range_reducedQuadraticForm_eq e he T hQ hD (hdesc.2 hD)
    rw [← isNondegenerateQuadraticFamily_comp_iff hc]
    exact isNondegenerateQuadraticFamily_iff_of_span_eq (congrArg _ hr)
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hdesc.1 h₁, (key (hdesc.1 h₁)).1 h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨hdesc.2 h₁, (key h₁).2 h₂⟩⟩

/-- Unbundled form of `IsTransversallyNondegenerate`, with the kernel of `T` replaced by any `U`
equal to it. -/
private theorem isTransversallyNondegenerate_iff_of_ker_eq {ω₁ : SymplecticForm V}
    {T : V →L[ℝ] G} {Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V} {U : Submodule ℝ V} (hU : T.ker = U) :
    IsTransversallyNondegenerate ω₁ T Q ↔
      ∃ hQ : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → ∀ w ∈ U ⊓ ω₁.orthogonal U, ∀ u ∈ U,
          QuadraticMap.polar (Q ℓ) w u = 0,
        (ω₁.reduction U).IsNondegenerateQuadraticFamily
          fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ↦
            ω₁.reducedQuadraticForm _ (Q ℓ.val) (hQ ℓ.val ℓ.property) := by
  subst hU
  exact ⟨fun h ↦ ⟨h.polar_eq_zero, h.isNondegenerateQuadraticFamily⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end Transversal

/-! ### Nondegenerate points -/

section Nondegenerate

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] (ω : SymplecticForm E)

/-- A point `x` is a **nondegenerate point** of a `C²` map `F : E → G` on a symplectic vector space
`(E, ω)` when, writing `U = ker dF_x`, the Hessians at `x` of the critical functions `ℓ ∘ F`, for
`ℓ` vanishing on the image of `dF_x`, descend to the transversal space `U ⧸ (U ∩ U^ω)` and form a
nondegenerate family there: their Hamiltonian endomorphisms generate a Cartan subalgebra of its
symplectic Lie algebra. The descent holds automatically when the functions `ℓ ∘ F`
Poisson-commute near `x` (`TauCeti.SymplecticForm.isNondegeneratePoint_iff_of_poissonBracket`).
At a critical point of `F` this is `TauCeti.SymplecticForm.IsNondegenerateRankZeroPoint`. -/
structure IsNondegeneratePoint (F : E → G) (x : E) : Prop where
  /-- The map is `C²` at the point. -/
  contDiffAt : ContDiffAt ℝ 2 F x
  /-- The Hessians of the critical functions `ℓ ∘ F` vanish on
  `(U ∩ U^ω) × U` for `U = ker dF_x`, so they descend to the transversal space. -/
  polar_hessianQuadraticForm_eq_zero : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp (fderiv ℝ F x) = 0 →
    ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal ((fderiv ℝ F x).ker),
      ∀ u ∈ (fderiv ℝ F x).ker,
        QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w u = 0
  /-- The transversal Hessians form a nondegenerate family on the transversal space. -/
  isNondegenerateQuadraticFamily :
    (ω.reduction ((fderiv ℝ F x).ker)).IsNondegenerateQuadraticFamily
      fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
        ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x)
          (polar_hessianQuadraticForm_eq_zero ℓ.val ℓ.property)

variable {ω} {F : E → G} {x : E}

/-- Unbundled form of `IsNondegeneratePoint`, with the derivative `dF_x` replaced by any `T`
equal to it: `F` is `C²` at `x` and `(T, Q)` is transversally nondegenerate for the Hessians
`Q ℓ` of the functions `ℓ ∘ F`. -/
theorem isNondegeneratePoint_iff_of_fderiv_eq {T : E →L[ℝ] G} (hT : fderiv ℝ F x = T) :
    ω.IsNondegeneratePoint F x ↔ ContDiffAt ℝ 2 F x ∧
      IsTransversallyNondegenerate ω T fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F) x := by
  subst hT
  exact ⟨fun h ↦ ⟨h.contDiffAt, h.polar_hessianQuadraticForm_eq_zero,
      h.isNondegenerateQuadraticFamily⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Being a nondegenerate point depends only on the germ of the map at the point. -/
theorem IsNondegeneratePoint.congr_of_eventuallyEq {F' : E → G}
    (h : ω.IsNondegeneratePoint F x) (hF : F =ᶠ[𝓝 x] F') : ω.IsNondegeneratePoint F' x := by
  have hH : (fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F) x) =
      fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F') x :=
    funext fun ℓ ↦ hessianQuadraticForm_congr_of_eventuallyEq (hF.fun_comp ℓ)
  obtain ⟨h₁, h₂⟩ := (isNondegeneratePoint_iff_of_fderiv_eq rfl).1 h
  rw [hH] at h₂
  exact (isNondegeneratePoint_iff_of_fderiv_eq hF.fderiv_eq.symm).2
    ⟨h₁.congr_of_eventuallyEq hF.symm, h₂⟩

/-- **Nondegeneracy for Poisson-commuting components.** When the functions `ℓ ∘ F` pairwise
Poisson-commute near `x`, the transversal Hessians descend automatically, and `x` is a
nondegenerate point exactly when they form a nondegenerate family on the transversal space. -/
theorem isNondegeneratePoint_iff_of_poissonBracket (hF : ContDiffAt ℝ 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ' ∘ F) (ℓ ∘ F) =ᶠ[𝓝 x] 0) :
    ω.IsNondegeneratePoint F x ↔
      (ω.reduction ((fderiv ℝ F x).ker)).IsNondegenerateQuadraticFamily
        fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
          ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x)
            fun _ hw _ _ ↦ ω.polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal hF ℓ.property
              (hcomm ℓ.val) hw.2 _ :=
  ⟨fun h ↦ h.isNondegenerateQuadraticFamily, fun h ↦ ⟨hF, fun ℓ hℓ _ hw _ _ ↦
    ω.polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal hF hℓ (hcomm ℓ) hw.2 _, h⟩⟩

/-- **The transversal Hessians Poisson-commute.** Let the functions `ℓ ∘ F` pairwise
Poisson-commute near `x`, and let `ℓ` and `ℓ'` vanish on the image of `dF_x`. Then the
transversal Hessians of `ℓ ∘ F` and `ℓ' ∘ F`, their Hessians at `x` descended to the transversal
space `U ⧸ U^ω` of `U = ker dF_x`, Poisson-commute for the reduced symplectic form. Indeed `U` is
coisotropic, the Hessians themselves Poisson-commute on `E`
(`TauCeti.SymplecticForm.quadraticPoissonBracket_hessianQuadraticForm_eq_zero`), and reduction
commutes with the Poisson bracket
(`TauCeti.SymplecticForm.quadraticPoissonBracket_reducedQuadraticForm`). No nondegeneracy is
assumed. -/
theorem quadraticPoissonBracket_reducedQuadraticForm_hessianQuadraticForm_eq_zero
    (hF : ContDiffAt ℝ 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ' ∘ F) (ℓ ∘ F) =ᶠ[𝓝 x] 0)
    {ℓ ℓ' : G →L[ℝ] ℝ} (hℓ : ℓ.comp (fderiv ℝ F x) = 0) (hℓ' : ℓ'.comp (fderiv ℝ F x) = 0)
    (hQ : ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal ((fderiv ℝ F x).ker),
      ∀ u ∈ (fderiv ℝ F x).ker, QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w u = 0)
    (hQ' : ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal ((fderiv ℝ F x).ker),
      ∀ u ∈ (fderiv ℝ F x).ker, QuadraticMap.polar (hessianQuadraticForm (ℓ' ∘ F) x) w u = 0) :
    (ω.reduction (fderiv ℝ F x).ker).quadraticPoissonBracket
        (ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ ∘ F) x) hQ)
        (ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ' ∘ F) x) hQ') = 0 := by
  have hd := hF.differentiableAt (by norm_num)
  have hU : ω.IsCoisotropic (fderiv ℝ F x).ker :=
    (ω.isCoisotropic_ker_fderiv_iff hd).2 fun ℓ ℓ' ↦ (hcomm ℓ' ℓ).self_of_nhds
  have hcrit {ℓ : G →L[ℝ] ℝ} (hℓ : ℓ.comp (fderiv ℝ F x) = 0) : fderiv ℝ (ℓ ∘ F) x = 0 := by
    rw [fderiv_comp x ℓ.differentiableAt hd, ContinuousLinearMap.fderiv, hℓ]
  -- The Hessians at `x` themselves Poisson-commute.
  have h := ω.quadraticPoissonBracket_hessianQuadraticForm_eq_zero
    (ℓ.contDiff.contDiffAt.comp x hF) (ℓ'.contDiff.contDiffAt.comp x hF) (hcrit hℓ) (hcrit hℓ')
    (hcomm ℓ' ℓ)
  rw [quadraticPoissonBracket_smul_left, quadraticPoissonBracket_smul_right, smul_smul,
    smul_eq_zero] at h
  exact ω.quadraticPoissonBracket_reducedQuadraticForm_eq_zero hU hQ hQ'
    (h.resolve_left (by norm_num))

/-- **The transversal Hamiltonian endomorphisms commute.** Let the functions `ℓ ∘ F` pairwise
Poisson-commute near `x`, and let `ℓ` and `ℓ'` vanish on the image of `dF_x`. Then the
Hamiltonian endomorphisms of the transversal Hessians of `ℓ ∘ F` and `ℓ' ∘ F`, endomorphisms of the
transversal space `U ⧸ U^ω` of `U = ker dF_x` lying in its symplectic Lie algebra, commute. So the
transversal Hessians at any point of rank `r` generate an abelian subalgebra, which a
nondegenerate point requires to be a Cartan subalgebra. -/
theorem commute_hamiltonianEnd_reducedQuadraticForm_hessianQuadraticForm
    (hF : ContDiffAt ℝ 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ' ∘ F) (ℓ ∘ F) =ᶠ[𝓝 x] 0)
    {ℓ ℓ' : G →L[ℝ] ℝ} (hℓ : ℓ.comp (fderiv ℝ F x) = 0) (hℓ' : ℓ'.comp (fderiv ℝ F x) = 0)
    (hQ : ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal ((fderiv ℝ F x).ker),
      ∀ u ∈ (fderiv ℝ F x).ker, QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w u = 0)
    (hQ' : ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal ((fderiv ℝ F x).ker),
      ∀ u ∈ (fderiv ℝ F x).ker, QuadraticMap.polar (hessianQuadraticForm (ℓ' ∘ F) x) w u = 0) :
    Commute
      ((ω.reduction (fderiv ℝ F x).ker).hamiltonianEnd
        (ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ ∘ F) x) hQ))
      ((ω.reduction (fderiv ℝ F x).ker).hamiltonianEnd
        (ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ' ∘ F) x) hQ')) :=
  (quadraticPoissonBracket_eq_zero_iff _).1
    (quadraticPoissonBracket_reducedQuadraticForm_hessianQuadraticForm_eq_zero hF hcomm hℓ hℓ'
      hQ hQ')

/-- **Nondegeneracy at positive rank through the normalizer.** When the functions `ℓ ∘ F`
pairwise Poisson-commute near `x`, the transversal Hessians Poisson-commute, so the Lie
subalgebra their Hamiltonian endomorphisms generate is their linear span. Hence `x` is a
nondegenerate point exactly when every quadratic form `R` on the transversal space whose Poisson
brackets with the transversal Hessians lie in their span lies in that span itself. -/
theorem isNondegeneratePoint_iff_forall_mem_span (hF : ContDiffAt ℝ 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ' ∘ F) (ℓ ∘ F) =ᶠ[𝓝 x] 0) :
    ω.IsNondegeneratePoint F x ↔
      ∀ R : QuadraticForm ℝ (ω.ReducedSpace (fderiv ℝ F x).ker),
        (∀ ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0},
          (ω.reduction (fderiv ℝ F x).ker).quadraticPoissonBracket R
              (ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x)
                fun _ hw _ _ ↦ ω.polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal hF
                  ℓ.property (hcomm ℓ.val) hw.2 _) ∈
            Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
              ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x)
                fun _ hw _ _ ↦ ω.polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal hF
                  ℓ.property (hcomm ℓ.val) hw.2 _)) →
          R ∈ Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
            ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x)
              fun _ hw _ _ ↦ ω.polar_hessianQuadraticForm_eq_zero_of_mem_orthogonal hF
                ℓ.property (hcomm ℓ.val) hw.2 _) := by
  rw [isNondegeneratePoint_iff_of_poissonBracket hF hcomm]
  exact isNondegenerateQuadraticFamily_iff_forall_mem_span fun ℓ ℓ' ↦
    quadraticPoissonBracket_reducedQuadraticForm_hessianQuadraticForm_eq_zero hF hcomm
      ℓ.property ℓ'.property _ _

/-- **Regular points of maximal rank are nondegenerate.** If the functions `ℓ ∘ F` Poisson-commute
near `x` and `dF_x` has rank `n` on a `2 n`-dimensional space, the transversal space is zero and
`x` is a nondegenerate point. -/
theorem isNondegeneratePoint_of_two_mul_finrank_range (hF : ContDiffAt ℝ 2 F x)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ' ∘ F) (ℓ ∘ F) =ᶠ[𝓝 x] 0)
    (h : 2 * finrank ℝ (fderiv ℝ F x).range = finrank ℝ E) : ω.IsNondegeneratePoint F x := by
  have hd := ω.finrank_reducedSpace_ker_fderiv (hF.differentiableAt (by norm_num))
    fun ℓ ℓ' ↦ (hcomm ℓ' ℓ).self_of_nhds
  have : Subsingleton (ω.ReducedSpace (fderiv ℝ F x).ker) :=
    Module.finrank_zero_iff (R := ℝ).1 (by omega)
  exact (isNondegeneratePoint_iff_of_poissonBracket hF hcomm).2
    (isNondegenerateQuadraticFamily_of_subsingleton _)

omit [FiniteDimensional ℝ E] in
/-- At a critical point of `F` every functional `ℓ` on `G` vanishes on the image of `dF_x`, so the
Hessians of the critical functions `ℓ ∘ F` are those of all functions `ℓ ∘ F`, and both families
span the same space. -/
theorem span_range_hessianQuadraticForm_of_fderiv_eq_zero (h : fderiv ℝ F x = 0) :
    Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
      hessianQuadraticForm (ℓ.val ∘ F) x) =
      Submodule.span ℝ (Set.range fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F) x) := by
  congr 1
  ext Q
  exact ⟨fun ⟨ℓ, hℓ⟩ ↦ ⟨ℓ.val, hℓ⟩,
    fun ⟨ℓ, hℓ⟩ ↦ ⟨⟨ℓ, by rw [h, ContinuousLinearMap.comp_zero]⟩, hℓ⟩⟩

/-- **Comparison with rank zero.** At a critical point of `F`, the transversal space is the whole
space and `x` is a nondegenerate point exactly when it is a nondegenerate rank-zero point. -/
theorem isNondegeneratePoint_iff_isNondegenerateRankZeroPoint (h : fderiv ℝ F x = 0) :
    ω.IsNondegeneratePoint F x ↔ ω.IsNondegenerateRankZeroPoint F x := by
  have hker : (fderiv ℝ F x).ker = ⊤ := by
    rw [h]
    exact LinearMap.ker_zero
  -- The descent condition is vacuous since `⊤ ∩ ⊤^ω = 0`.
  have hpolar : ∀ ℓ : G →L[ℝ] ℝ, ∀ w ∈ (fderiv ℝ F x).ker ⊓
      ω.orthogonal ((fderiv ℝ F x).ker), ∀ u ∈ (fderiv ℝ F x).ker,
        QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w u = 0 := by
    intro ℓ w hw u _
    rw [hker, orthogonal_top, inf_bot_eq, Submodule.mem_bot] at hw
    rw [hw, QuadraticMap.polar_zero_left]
  have key := (isNondegenerateQuadraticFamily_reduction_iff_of_eq_top hker _
    fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦ hpolar ℓ.val).trans
      (isNondegenerateQuadraticFamily_iff_of_span_eq
        (span_range_hessianQuadraticForm_of_fderiv_eq_zero h))
  exact ⟨fun hx ↦ ⟨hx.contDiffAt, h, key.1 hx.isNondegenerateQuadraticFamily⟩,
    fun hx ↦ ⟨hx.contDiffAt, fun ℓ _ ↦ hpolar ℓ, key.2 hx.isNondegenerateQuadraticFamily⟩⟩

/-- **Quadratic forms.** A critical point `x` of a quadratic form `Q` is a nondegenerate point of
`Q` exactly when the line of `Q` is a nondegenerate family, since the Hessian of `Q` is `2 Q` at
every point. -/
theorem isNondegeneratePoint_quadraticForm_iff {Q : QuadraticForm ℝ E} (h : fderiv ℝ Q x = 0) :
    ω.IsNondegeneratePoint Q x ↔ ω.IsNondegenerateQuadraticFamily fun _ : Unit ↦ Q := by
  have hspan : Submodule.span ℝ (Set.range fun ℓ : ℝ →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ Q) x) =
      Submodule.span ℝ (Set.range fun _ : Unit ↦ Q) := by
    rw [Set.range_const, span_range_hessianQuadraticForm_comp_quadraticForm]
  rw [isNondegeneratePoint_iff_isNondegenerateRankZeroPoint h,
    ← isNondegenerateQuadraticFamily_iff_of_span_eq hspan]
  exact ⟨fun hx ↦ hx.isNondegenerateQuadraticFamily, fun hQ ↦ ⟨Q.contDiff.contDiffAt, h, hQ⟩⟩

omit [FiniteDimensional ℝ E] in
/-- **Descent of the transversal Hessians under reparametrization of the values.** Let `g` be `C²`
at `F x` with differential `Dg` having a continuous linear left inverse, and `U = ker dF_x`. The
Hessians of the critical functions `ℓ' ∘ g ∘ F` vanish on `(U ∩ U^ω) × U` exactly when those of
the critical functions `ℓ ∘ F` do: on `U` the former are the latter for `ℓ = ℓ' ∘ Dg`, and every
`ℓ` is of this form. -/
theorem forall_polar_hessianQuadraticForm_comp_eq_zero_iff {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {g : G → G'} (hg : ContDiffAt ℝ 2 g (F x))
    (hD : (fderiv ℝ g (F x)).HasLeftInverse) (hF : ContDiffAt ℝ 2 F x) :
    (∀ ℓ' : G' →L[ℝ] ℝ, ℓ'.comp (fderiv ℝ (g ∘ F) x) = 0 →
      ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal (fderiv ℝ F x).ker, ∀ u ∈ (fderiv ℝ F x).ker,
        QuadraticMap.polar (hessianQuadraticForm (ℓ' ∘ g ∘ F) x) w u = 0) ↔
      ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp (fderiv ℝ F x) = 0 →
        ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal (fderiv ℝ F x).ker, ∀ u ∈ (fderiv ℝ F x).ker,
          QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w u = 0 := by
  rw [fderiv_comp x (hg.differentiableAt two_ne_zero) (hF.differentiableAt two_ne_zero)]
  -- On `ker dF_x` the Hessian of `ℓ' ∘ g ∘ F` is the Hessian of `(ℓ' ∘ Dg) ∘ F`.
  have hpolar (ℓ' : G' →L[ℝ] ℝ) {w u : E} (hw : w ∈ (fderiv ℝ F x).ker)
      (hu : u ∈ (fderiv ℝ F x).ker) :
      QuadraticMap.polar (hessianQuadraticForm (ℓ' ∘ g ∘ F) x) w u =
        QuadraticMap.polar (hessianQuadraticForm (ℓ'.comp (fderiv ℝ g (F x)) ∘ F) x) w u := by
    simp only [QuadraticMap.polar,
      ℓ'.hessianQuadraticForm_comp_comp_apply_of_fderiv_apply_eq_zero hg hF (add_mem hw hu),
      ℓ'.hessianQuadraticForm_comp_comp_apply_of_fderiv_apply_eq_zero hg hF hw,
      ℓ'.hessianQuadraticForm_comp_comp_apply_of_fderiv_apply_eq_zero hg hF hu]
  refine ⟨fun hQ ℓ hℓ w hw u hu ↦ ?_, fun hQ ℓ' hℓ' w hw u hu ↦ ?_⟩
  · rw [← hD.comp_leftInverse_comp ℓ, ← hpolar _ hw.1 hu]
    exact hQ _ (by rwa [← ContinuousLinearMap.comp_assoc, hD.comp_leftInverse_comp]) w hw u hu
  · rw [hpolar ℓ' hw.1 hu]
    exact hQ _ (by rwa [ContinuousLinearMap.comp_assoc]) w hw u hu

omit [FiniteDimensional ℝ E] in
/-- **The transversal Hessians under reparametrization of the values.** Let `g` be `C²` at `F x`
with differential `Dg` having a continuous linear left inverse, and `U = ker dF_x`. Descended to
the reduced space of `U`, the Hessians of the critical functions `ℓ' ∘ g ∘ F` span the same space
as those of the critical functions `ℓ ∘ F`: they are the latter reindexed along the surjection
`ℓ' ↦ ℓ' ∘ Dg`. -/
theorem span_range_reducedQuadraticForm_hessianQuadraticForm_comp_eq {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {g : G → G'} (hg : ContDiffAt ℝ 2 g (F x))
    (hD : (fderiv ℝ g (F x)).HasLeftInverse) (hF : ContDiffAt ℝ 2 F x)
    (hQ' : ∀ ℓ' : G' →L[ℝ] ℝ, ℓ'.comp (fderiv ℝ (g ∘ F) x) = 0 →
      ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal (fderiv ℝ F x).ker, ∀ u ∈ (fderiv ℝ F x).ker,
        QuadraticMap.polar (hessianQuadraticForm (ℓ' ∘ g ∘ F) x) w u = 0)
    (hQ : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp (fderiv ℝ F x) = 0 →
      ∀ w ∈ (fderiv ℝ F x).ker ⊓ ω.orthogonal (fderiv ℝ F x).ker, ∀ u ∈ (fderiv ℝ F x).ker,
        QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w u = 0) :
    Submodule.span ℝ (Set.range fun ℓ' : {ℓ' : G' →L[ℝ] ℝ // ℓ'.comp (fderiv ℝ (g ∘ F) x) = 0} ↦
      ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ'.val ∘ g ∘ F) x)
        (hQ' ℓ'.val ℓ'.property)) =
      Submodule.span ℝ (Set.range fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
        ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x) (hQ ℓ.val ℓ.property)) := by
  have hgF := fderiv_comp x (hg.differentiableAt two_ne_zero) (hF.differentiableAt two_ne_zero)
  -- `ℓ' ↦ ℓ' ∘ Dg` maps the critical functionals of `g ∘ F` onto those of `F`.
  let f : {ℓ' : G' →L[ℝ] ℝ // ℓ'.comp (fderiv ℝ (g ∘ F) x) = 0} →
      {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} :=
    fun ℓ' ↦ ⟨ℓ'.val.comp (fderiv ℝ g (F x)), by
      rw [ContinuousLinearMap.comp_assoc, ← hgF]; exact ℓ'.property⟩
  have hf : Function.Surjective f := fun ℓ ↦
    ⟨⟨ℓ.val.comp hD.leftInverse, by
      rw [hgF, ← ContinuousLinearMap.comp_assoc, hD.comp_leftInverse_comp, ℓ.property]⟩,
      Subtype.ext (hD.comp_leftInverse_comp ℓ.val)⟩
  refine congrArg _ ?_
  rw [← hf.range_comp]
  exact congrArg Set.range (funext fun ℓ' ↦ reducedQuadraticForm_congr _ _ _ _ fun _ hu ↦
    ℓ'.val.hessianQuadraticForm_comp_comp_apply_of_fderiv_apply_eq_zero hg hF hu)

/-- **Invariance under reparametrization of the values.** Composing `F` with a `C²` map `g` whose
differential `Dg` at `F x` has a continuous linear left inverse preserves and reflects
nondegenerate points: the kernel of the differential, and hence the transversal space, does not
change, and the transversal Hessians of `g ∘ F` are those of `F`. -/
theorem isNondegeneratePoint_comp_iff {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {g : G → G'} (hg : ContDiffAt ℝ 2 g (F x)) (hD : (fderiv ℝ g (F x)).HasLeftInverse)
    (hF : ContDiffAt ℝ 2 F x) :
    ω.IsNondegeneratePoint (g ∘ F) x ↔ ω.IsNondegeneratePoint F x := by
  rw [isNondegeneratePoint_iff_of_fderiv_eq rfl, isNondegeneratePoint_iff_of_fderiv_eq rfl,
    isTransversallyNondegenerate_iff_of_ker_eq (ker_fderiv_comp_of_injective
      (hg.differentiableAt two_ne_zero) hD.injective (hF.differentiableAt two_ne_zero)),
    isTransversallyNondegenerate_iff_of_ker_eq rfl]
  exact and_congr (iff_of_true (hg.comp x hF) hF)
    ((Equiv.ofIff (forall_polar_hessianQuadraticForm_comp_eq_zero_iff hg hD hF)).exists_congr
      fun hQ' ↦ isNondegenerateQuadraticFamily_iff_of_span_eq
        (span_range_reducedQuadraticForm_hessianQuadraticForm_comp_eq hg hD hF hQ' _))

/-- **Invariance of rank-zero points under reparametrization of the values.** Composing `F` with a
`C²` map `g` whose differential at `F x` has a continuous linear left inverse preserves and
reflects nondegenerate rank-zero points: `x` is a critical point of `g ∘ F` exactly when it is
one of `F`, and there both notions agree with nondegenerate points. -/
theorem isNondegenerateRankZeroPoint_comp_iff {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {g : G → G'} (hg : ContDiffAt ℝ 2 g (F x))
    (hD : (fderiv ℝ g (F x)).HasLeftInverse) (hF : ContDiffAt ℝ 2 F x) :
    ω.IsNondegenerateRankZeroPoint (g ∘ F) x ↔ ω.IsNondegenerateRankZeroPoint F x := by
  have h0 : fderiv ℝ (g ∘ F) x = 0 ↔ fderiv ℝ F x = 0 := by
    rw [fderiv_comp x (hg.differentiableAt two_ne_zero) (hF.differentiableAt two_ne_zero)]
    exact ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ hD.injective (by simpa using congr($h v)),
      fun h ↦ by rw [h, ContinuousLinearMap.comp_zero]⟩
  by_cases hc : fderiv ℝ F x = 0
  · rw [← isNondegeneratePoint_iff_isNondegenerateRankZeroPoint hc,
      ← isNondegeneratePoint_iff_isNondegenerateRankZeroPoint (h0.2 hc)]
    exact isNondegeneratePoint_comp_iff hg hD hF
  · exact iff_of_false (fun h ↦ hc (h0.1 h.fderiv_eq_zero)) fun h ↦ hc h.fderiv_eq_zero

omit [FiniteDimensional ℝ E] in
/-- The common core of the invariance theorems under canonical transformations: if `φ : E' → E` is
`C²` at `y`, with differential at `y` a linear symplectomorphism `e` from `(E', ω')` to `(E, ω)`,
and `F` is `C²` at `φ y`, then `e` is a continuous linear symplectomorphism through which the
differential of `F ∘ φ` at `y` is that of `F` at `φ y`, and the Hessians of the functions
`ℓ ∘ F ∘ φ` with `ℓ ∘ dF_{φ y} = 0` are those of the functions `ℓ ∘ F` pulled back along `e`. -/
theorem exists_isSymplectomorphism_of_comp_right {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {ω' : SymplecticForm E'} {φ : E' → E} {y : E'}
    {e : E' ≃ₗ[ℝ] E} (he : IsSymplectomorphism ω' ω e) (hφ : ContDiffAt ℝ 2 φ y)
    (hφe : ∀ v, fderiv ℝ φ y v = e v) (hF : ContDiffAt ℝ 2 F (φ y)) :
    ∃ e' : E' ≃L[ℝ] E, IsSymplectomorphism ω' ω e'.toLinearEquiv ∧
      fderiv ℝ (F ∘ φ) y = (fderiv ℝ F (φ y)).comp (e' : E' →L[ℝ] E) ∧
      ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp (fderiv ℝ F (φ y)) = 0 →
        hessianQuadraticForm (ℓ ∘ F ∘ φ) y =
          (hessianQuadraticForm (ℓ ∘ F) (φ y)).comp (e'.toLinearEquiv : E' →ₗ[ℝ] E) := by
  have hD : fderiv ℝ φ y = (e.toContinuousLinearEquiv : E' →L[ℝ] E) :=
    ContinuousLinearMap.ext fun v ↦ by simp [hφe]
  refine ⟨e.toContinuousLinearEquiv,
    by simpa only [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv] using he, ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [← hD]
    exact fderiv_comp y (hF.differentiableAt two_ne_zero) (hφ.differentiableAt two_ne_zero)
  rw [ℓ.hessianQuadraticForm_comp_comp_of_comp_fderiv_eq_zero hF hφ hℓ, hD,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]

/-- **Invariance under canonical transformations.** Let `φ : E' → E` be `C²` at `y`, with
differential at `y` a linear symplectomorphism `e` from `(E', ω')` to `(E, ω)`. Then `y` is a
nondegenerate point of `F ∘ φ` for `ω'` exactly when `φ y` is a nondegenerate point of `F` for
`ω`: `e` carries the kernel of the differential of `F ∘ φ` onto that of `F`, and the transversal
Hessians of `F ∘ φ` are those of `F` pulled back along the induced symplectomorphism of
transversal spaces. Only the differential of `φ` at `y` enters, so this applies in particular to a
`C²` canonical transformation `φ`. -/
theorem isNondegeneratePoint_comp_right_iff_of_isSymplectomorphism {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {ω' : SymplecticForm E'}
    {φ : E' → E} {y : E'} {e : E' ≃ₗ[ℝ] E} (he : IsSymplectomorphism ω' ω e)
    (hφ : ContDiffAt ℝ 2 φ y) (hφe : ∀ v, fderiv ℝ φ y v = e v) :
    ω'.IsNondegeneratePoint (F ∘ φ) y ↔ ω.IsNondegeneratePoint F (φ y) := by
  by_cases hF : ContDiffAt ℝ 2 F (φ y)
  swap
  · have hD : fderiv ℝ φ y = (e.toContinuousLinearEquiv : E' →L[ℝ] E) :=
      ContinuousLinearMap.ext fun v ↦ by simp [hφe]
    have hcd := hφ.contDiffAt_comp_iff (f := F)
      (hD ▸ (hφ.differentiableAt two_ne_zero).hasFDerivAt) two_ne_zero
    exact iff_of_false (fun h ↦ hF (hcd.1 h.contDiffAt)) fun h ↦ hF h.contDiffAt
  obtain ⟨e', he', hT, hQ⟩ := exists_isSymplectomorphism_of_comp_right he hφ hφe hF
  rw [isNondegeneratePoint_iff_of_fderiv_eq hT, isNondegeneratePoint_iff_of_fderiv_eq rfl,
    isTransversallyNondegenerate_comp_iff e' he' _ hQ]
  exact and_congr_left' (iff_of_true (hF.comp y hφ) hF)

/-- **Invariance of rank-zero points under canonical transformations.** If `φ : E' → E` is `C²` at
`y`, with differential at `y` a linear symplectomorphism `e` from `(E', ω')` to `(E, ω)`, then `y`
is a nondegenerate rank-zero point of `F ∘ φ` for `ω'` exactly when `φ y` is a nondegenerate
rank-zero point of `F` for `ω`. Only the differential of `φ` at `y` enters, so this applies in
particular to a `C²` canonical transformation `φ`. -/
theorem isNondegenerateRankZeroPoint_comp_right_iff_of_isSymplectomorphism {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {ω' : SymplecticForm E'}
    {φ : E' → E} {y : E'} {e : E' ≃ₗ[ℝ] E} (he : IsSymplectomorphism ω' ω e)
    (hφ : ContDiffAt ℝ 2 φ y) (hφe : ∀ v, fderiv ℝ φ y v = e v) :
    ω'.IsNondegenerateRankZeroPoint (F ∘ φ) y ↔ ω.IsNondegenerateRankZeroPoint F (φ y) := by
  have key := isNondegeneratePoint_comp_right_iff_of_isSymplectomorphism (F := F) he hφ hφe
  -- Since `dφ_y` is invertible, `y` is critical for `F ∘ φ` exactly when `φ y` is critical for `F`.
  have hinv : (fderiv ℝ φ y).IsInvertible :=
    ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun v ↦ by simp [hφe]⟩
  have h0 (hF : ContDiffAt ℝ 2 F (φ y)) : fderiv ℝ (F ∘ φ) y = 0 ↔ fderiv ℝ F (φ y) = 0 :=
    fderiv_comp_eq_zero_iff_of_isInvertible (hF.differentiableAt two_ne_zero) hinv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := key.1 ((isNondegeneratePoint_iff_isNondegenerateRankZeroPoint h.fderiv_eq_zero).2 h)
    exact (isNondegeneratePoint_iff_isNondegenerateRankZeroPoint
      ((h0 hx.contDiffAt).1 h.fderiv_eq_zero)).1 hx
  · exact (isNondegeneratePoint_iff_isNondegenerateRankZeroPoint
      ((h0 h.contDiffAt).2 h.fderiv_eq_zero)).1
        (key.2 ((isNondegeneratePoint_iff_isNondegenerateRankZeroPoint h.fderiv_eq_zero).2 h))

end Nondegenerate

end TauCeti.SymplecticForm
