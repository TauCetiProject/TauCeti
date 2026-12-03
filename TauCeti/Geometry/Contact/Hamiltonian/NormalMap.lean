/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Hamiltonian.TimeDependent
public import TauCeti.LinearAlgebra.BilinearForm.Contact.NormalHessian
import TauCeti.Analysis.ODE.Caratheodory

/-!
# Contact Hamiltonian flows with a prescribed normal map

Let `α` be a contact form on a finite-dimensional boundaryless manifold `M`, with contact
hyperplanes `ξ = ker α`, and let `p` be a point of `M`. Fix normal data at `p`: a
finite-dimensional space `S` with a nondegenerate bilinear form `σ`, and a linear map
`t : S → ξ_p` pulling `dα_p` back to `σ`. For an isotropic submanifold `N` through `p`, the
conformal symplectic normal space `S` of `N` at `p` with a lift `t` into the Levi orthogonal of
`T_p N` is such data. Let `P : T_p M → S` be the normal projection, the orthogonal projection
along `t` for the flipped forms (`LinearMap.BilinForm.orthogonalProjection` of `dα_p.flip`),
determined by `σ y (P v) = dα_p (t y, v)`. It is a left inverse of `t`, and it kills every vector
`v` with `dα_p (t y, v) = 0` for all `y`: for the data of `N` these are the tangent vectors of `N`
and the Reeb vector.

Let `u ↦ K u` be a continuous path of endomorphisms of `S`, and let `N(u)` solve the linear
equation `N' = K N` with `N(s) = 1`. Let `G` be a jointly `C³` time-dependent Hamiltonian which
vanishes at `p` to second order at all times, with critical Hessian at `p` given on `T_p M × ξ_p`
by the normal Hessian

`Hess G_u (p) (v, w) = -σ (K u (P v)) (P w)` for `w ∈ ξ_p`

(`LinearMap.BilinForm.normalHessian`), the polarization of the quadratic Hamiltonian
`v ↦ -½ σ (K u (P v)) (P v)`. Then the time-dependent flow `φ` of the contact Hamiltonian vector
fields of `G` fixes `p`, and its differential at `p` is

`dφ_{s,τ}(p) = 1 + t ∘ (N(τ) - 1) ∘ P`

(`mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply`, in the namespace
`TauCeti.SmoothForm.IsContactForm`).
Indeed the linearization of the contact Hamiltonian vector field of `G_u` at `p` is
`t ∘ K u ∘ P` (`LinearMap.BilinForm.apply_apply_eq_neg_normalHessian`), so both sides solve the
linear equation `A' = (t ∘ K ∘ P) A` with value `1` at time `s`, and they agree by uniqueness of
solutions of linear equations. Consequently the differential of the flow fixes every vector killed
by `P`, in particular the tangent vectors of `N` and the Reeb vector, and it acts on the normal data
by `N(τ)`: `P ∘ dφ_{s,τ}(p) = N(τ) ∘ P`, and `dφ_{s,τ}(p) ∘ t = t ∘ N(τ)`.

This is the correcting step of the isotropic neighbourhood theorem of contact geometry. A first
contactomorphism germ extending a diffeomorphism of isotropic submanifolds induces a conformal
symplectic normal map that is only homotopic to the prescribed one; the remaining path `N(τ)` of
symplectic normal maps is realized by the flow of a Hamiltonian that is quadratic in the normal
directions, with value and differential zero along the submanifold. For `K u` skew-adjoint for an
alternating `σ`, that is infinitesimally symplectic, the normal Hessian is symmetric
(`LinearMap.BilinForm.isSymm_normalHessian`), which is necessary for it to be the Hessian of a
Hamiltonian.

## Main results

All declarations are in the namespace `TauCeti.SmoothForm.IsContactForm`.

* `mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply`: the differential of the flow
  at `p` is `1 + t ∘ (N(τ) - 1) ∘ P`.
* `mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply_of_mem_ker`: it fixes the
  vectors killed by `P`.
* `orthogonalProjection_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply`: it acts on
  the normal data by `N(τ)`.
* `mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply_apply`: it maps `t y` to
  `t (N(τ) y)`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, Theorem 2.5.8, and its proof).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm.IsContactForm

variable {E H M S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] {α : SmoothForm I M ℝ 1} {G : ℝ → M → ℝ}
  {p : M} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {σ : LinearMap.BilinForm ℝ S} {hσ : σ.Nondegenerate} {t : S →L[ℝ] TangentSpace I p}
  {K N : ℝ → S →L[ℝ] S} {s : ℝ}

variable (hα : α.IsContactForm) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G))
  (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (ht : ∀ y, t y ∈ α.kerDistribution p)
  (htt : ∀ y y', mextDeriv α.val p ![t y, t y'] = σ y y') (hK : Continuous K)
  (hH : ∀ u v, ∀ w ∈ α.kerDistribution p, criticalHessian I (G u) p v w =
    ((mextDerivₗ I 1 α).bilinFormAt p).normalHessian t hσ (K u) v w)
  (hN : ∀ u, HasDerivAt N ((K u).comp (N u)) u) (hNs : N s = 1)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ S] in
/-- When `t` pulls `dα_p` back to `σ`, it pulls the flipped form back to the flipped form. -/
private theorem flip_apply_apply_of_mextDeriv
    (htt : ∀ y y', mextDeriv α.val p ![t y, t y'] = σ y y') (y y' : S) :
    ((mextDerivₗ I 1 α).bilinFormAt p).flip (t y) (t y') = σ.flip y y' :=
  (mextDeriv_eq_bilinFormAt α p _ _).symm.trans (htt y' y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- When `t` pulls `dα_p` back to `σ`, the normal projection is a left inverse of `t`. -/
private theorem orthogonalProjection_flip_apply_apply_of_mextDeriv
    (htt : ∀ y y', mextDeriv α.val p ![t y, t y'] = σ y y') (y : S) :
    ((mextDerivₗ I 1 α).bilinFormAt p).flip.orthogonalProjection t hσ.flip (t y) = y :=
  LinearMap.BilinForm.orthogonalProjection_apply_left hσ.flip
    (flip_apply_apply_of_mextDeriv htt) y

include hα hG hp ht htt hK hH hN hNs

/-- **A contact Hamiltonian flow with a prescribed normal map.** Let `α` be a contact form, and let
`t : S → ξ_p` pull `dα_p` back to a nondegenerate form `σ` on a finite-dimensional space `S`, with
normal projection `P` (`LinearMap.BilinForm.orthogonalProjection` of the flipped forms). Let `K`
be a continuous path of endomorphisms of `S` and `N` the solution of `N' = K N` with `N(s) = 1`.
If the jointly `C³` time-dependent Hamiltonian `G` vanishes to second order at `p` with critical
Hessian on `T_p M × ξ_p` the normal Hessian `-σ (K u (P ·)) (P ·)`
(`LinearMap.BilinForm.normalHessian`), then the time-dependent flow `φ` of its contact Hamiltonian
vector fields has differential `1 + t ∘ (N(τ) - 1) ∘ P` at `p`:
`dφ_{s,τ}(p) v = v + t (N(τ) (P v) - P v)`. -/
theorem mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply (τ : ℝ)
    (v : TangentSpace I p) :
    mfderiv I I (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s τ) p v =
      v + t (N τ (((mextDerivₗ I 1 α).bilinFormAt p).flip.orthogonalProjection t hσ.flip v) -
        ((mextDerivₗ I 1 α).bilinFormAt p).flip.orthogonalProjection t hσ.flip v) := by
  set B := (mextDerivₗ I 1 α).bilinFormAt p
  -- Work with endomorphisms of the model space `E`, as the variational equation does.
  let tE : S →L[ℝ] E := t
  have htE (y : S) : tE y = t y := rfl
  set P : E →L[ℝ] S := LinearMap.toContinuousLinearMap (B.flip.orthogonalProjection t hσ.flip)
  set L : ℝ → E →L[ℝ] E := fun u ↦ tE ∘L K u ∘L P
  have hPt (y : S) : P (tE y) = y := by
    rw [htE]
    exact orthogonalProjection_flip_apply_apply_of_mextDeriv (hσ := hσ) htt y
  -- The differentials `A(u)` of the flow solve `A' = L A`: the linearization of the contact
  -- Hamiltonian vector field of `G_u` at `p` is `t ∘ K u ∘ P`, which represents the Hessian.
  set A : ℝ → E →L[ℝ] E := fun u ↦ mfderiv I I
    (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u) p
  have hA (u : ℝ) : HasDerivAt A ((L u).comp (A u)) u := by
    -- `L u` is `t ∘ K u ∘ P`, and `P` is the normal projection read as a continuous linear map
    -- (`LinearMap.coe_toContinuousLinearMap'` holds by `rfl`).
    have hw (w : E) :
        ((L u).comp (A u)) w = t (K u (B.flip.orthogonalProjection t hσ.flip (A u w))) := rfl
    refine (hα.hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff hG hp s u
      _).2 fun w ↦ ⟨hw w ▸ ht _, fun v hv ↦ ?_⟩
    rw [mextDeriv_eq_bilinFormAt]
    exact (congrArg (fun x ↦ B x v) (hw w)).trans
      ((LinearMap.BilinForm.apply_apply_eq_neg_normalHessian (B := B) (hω := hσ) (K u) _ v).trans
        (congrArg Neg.neg (hH u (A u w) v hv).symm))
  -- The candidate `Y(u) = 1 + t ∘ (N(u) - 1) ∘ P` solves the same equation, as `P ∘ t = 1`.
  set Y : ℝ → E →L[ℝ] E := fun u ↦ 1 + tE ∘L (N u - 1) ∘L P
  have hY (u : ℝ) : HasDerivAt Y ((L u).comp (Y u)) u := by
    have h := (hasDerivAt_const u tE).clm_comp
      (((hN u).sub_const 1).clm_comp (hasDerivAt_const u P))
    refine (h.const_add 1).congr_deriv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [L, Y, hPt]
  -- Both solutions are `1` at time `s`, so they agree by uniqueness for linear equations.
  have hL : Continuous fun u ↦ ContinuousLinearMap.compL ℝ E E E (L u) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp
      (continuous_const.clm_comp (hK.clm_comp continuous_const))
  have hAY : A = Y := hL.eq_of_hasDerivAt_clm_apply (t₀ := s) hA hY <| by
    simp only [A, Y, hNs, sub_self, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      add_zero, mfderiv_timeDependentFlowOf_self]
    exact ContinuousLinearMap.one_def.symm
  -- Evaluate `1 + t ∘ (N τ - 1) ∘ P` pointwise, at vectors of the model space `E`.
  have hYv (w : E) : Y τ w = w + tE (N τ (P w) - P w) := by
    simp only [Y, _root_.add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      _root_.sub_apply]
  exact (DFunLike.congr_fun (congrFun hAY τ) v).trans (hYv v)

/-- The differential at `p` of a contact Hamiltonian flow with prescribed normal map fixes every
vector killed by the normal projection, such as the tangent vectors of an isotropic submanifold
whose normal data are `t`, and the Reeb vector. -/
theorem mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply_of_mem_ker
    (τ : ℝ) {v : TangentSpace I p}
    (hv : v ∈ LinearMap.ker (((mextDerivₗ I 1 α).bilinFormAt p).flip.orthogonalProjection t
      hσ.flip)) :
    mfderiv I I (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s τ) p v =
      v := by
  refine (mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply hα hG hp ht htt hK hH hN
    hNs τ v).trans ?_
  simp only [LinearMap.mem_ker.1 hv, map_zero, sub_zero, add_zero]
  -- The two sides are `v`, read in the tangent spaces at `p` and at its image `p`.
  rfl

/-- The differential at `p` of a contact Hamiltonian flow with prescribed normal map acts on the
normal data by `N(τ)`: `P ∘ dφ_{s,τ}(p) = N(τ) ∘ P` for the normal projection `P`. -/
theorem orthogonalProjection_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply
    (τ : ℝ) (v : TangentSpace I p) :
    ((mextDerivₗ I 1 α).bilinFormAt p).flip.orthogonalProjection t hσ.flip (mfderiv I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s τ) p v) =
      N τ (((mextDerivₗ I 1 α).bilinFormAt p).flip.orthogonalProjection t hσ.flip v) := by
  have h := LinearMap.BilinForm.orthogonalProjection_orthogonalExtension hσ.flip
    (flip_apply_apply_of_mextDeriv htt) (N τ : S →ₗ[ℝ] S) v
  rw [LinearMap.BilinForm.orthogonalExtension_apply] at h
  rw [mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply hα hG hp ht htt hK hH hN hNs]
  simpa only [ContinuousLinearMap.coe_coe] using h

/-- The differential at `p` of a contact Hamiltonian flow with prescribed normal map sends the
normal vector `t y` to `t (N(τ) y)`. -/
theorem mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply_apply (τ : ℝ) (y : S) :
    mfderiv I I (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s τ) p
      (t y) = t (N τ y) := by
  refine (mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply hα hG hp ht htt hK hH hN
    hNs τ (t y)).trans ?_
  rw [orthogonalProjection_flip_apply_apply_of_mextDeriv (hσ := hσ) htt, map_sub, add_sub_cancel]

end TauCeti.SmoothForm.IsContactForm
