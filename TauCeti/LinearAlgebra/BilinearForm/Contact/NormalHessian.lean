/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal

/-!
# The normal projection and the normal Hessian of a quadratic Hamiltonian

Let `B` be a bilinear form on a space `V`, and let `(S, ω)` be normal data: a finite-dimensional
space `S` with a nondegenerate bilinear form `ω`, and a linear map `t : S → V`. This is the shape
of the conformal symplectic normal data of an isotropic submanifold `N` of a contact manifold
`(M, α)` at a point `x`: `V = T_x M`, `B = dα_x`, and `t` lifts the conformal symplectic normal
space `S`, with its form `ω` induced by `dα_x`, into the contact hyperplane.

The **normal projection** `P = B.normalProjection t hω : V → S`
(`LinearMap.BilinForm.normalProjection`) is the linear map dual to `t` for `B` and `ω`:

`ω y (P v) = B (t y) v` for all `y ∈ S` and `v ∈ V`

(`LinearMap.BilinForm.apply_normalProjection`), that is `t` and `P` are adjoint
(`LinearMap.BilinForm.isAdjointPair_normalProjection`). It kills exactly the vectors
`B`-orthogonal to the image of `t` (`LinearMap.BilinForm.normalProjection_eq_zero_iff`); for an
alternating `B` these include the tangent vectors of `N` and the Reeb vector. When `t` pulls `B`
back to `ω` it is a left inverse of `t` (`LinearMap.BilinForm.normalProjection_comp`). For the
symplectic normal space `W^⊥ ⧸ W` of an isotropic subspace `W`, with `t` given by a section of the
quotient map, `P` restricts to the quotient map on `W^⊥`
(`LinearMap.BilinForm.normalProjection_symplecticNormal`).

For an endomorphism `K` of `S`, the **normal Hessian** (`LinearMap.BilinForm.normalHessian`) is the
bilinear form

`H v w = -ω (K (P v)) (P w)` on `V`,

the polarization of the quadratic Hamiltonian `v ↦ -½ ω (K (P v)) (P v)`. When `ω` is alternating
and `K` is infinitesimally symplectic, that is skew-adjoint for `ω`, the normal Hessian is
symmetric (`LinearMap.BilinForm.isSymm_normalHessian`), and it vanishes as soon as one argument is
killed by `P` (`LinearMap.BilinForm.normalHessian_apply_eq_zero_of_left`,
`LinearMap.BilinForm.normalHessian_apply_eq_zero_of_right`). Its defining property is that the
composite `t ∘ K ∘ P` represents `-H` through `B`:

`B (t (K (P v))) w = -H v w` for all `v` and `w`

(`LinearMap.BilinForm.apply_apply_eq_neg_normalHessian`). The linearization `L` of a contact
Hamiltonian vector field at a second-order zero `x` of its Hamiltonian lies in the contact
hyperplane and is determined there by `dα_x(L v, w) = -Hess(v, w)` for `w` in the contact
hyperplane (`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`, in the namespace
`TauCeti.SmoothForm.IsContactForm`). So a Hamiltonian with Hessian `H` at `x` has linearization
`t ∘ K ∘ P`, which kills the tangent vectors of `N` and acts on the normal data by `K`, since
`P ∘ t` is the identity. This is the infinitesimal statement behind the correcting flow of the
isotropic neighbourhood theorem, which realizes a prescribed path of conformal symplectic normal
maps by a contact Hamiltonian flow.

## Main definitions

* `LinearMap.BilinForm.normalProjection`: the projection `V → S` dual to `t`.
* `LinearMap.BilinForm.normalHessian`: the form `-ω (K (P ·)) (P ·)`.

## Main results

* `LinearMap.BilinForm.apply_normalProjection`: the characterization `ω y (P v) = B (t y) v`.
* `LinearMap.BilinForm.normalProjection_comp`: `P ∘ t = id` when `t` pulls `B` back to `ω`.
* `LinearMap.BilinForm.normalProjection_symplecticNormal`: for the symplectic normal space, `P`
  is the quotient map on the orthogonal.
* `LinearMap.BilinForm.isSymm_normalHessian`: the normal Hessian of an infinitesimally symplectic
  map is symmetric.
* `LinearMap.BilinForm.apply_apply_eq_neg_normalHessian`: `t ∘ K ∘ P` represents `-H` through
  `B`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, Theorem 2.5.8, and its proof).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

namespace LinearMap.BilinForm

variable {𝕜 V S : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup S] [Module 𝕜 S]
  [FiniteDimensional 𝕜 S] {B : LinearMap.BilinForm 𝕜 V} {ω : LinearMap.BilinForm 𝕜 S}
  {t : S →ₗ[𝕜] V} {hω : ω.Nondegenerate}

/-! ### The normal projection -/

variable (B t) in
/-- The **normal projection** `P : V → S` of normal data `t : S → V` for a nondegenerate form `ω`
on `S`: the linear map dual to `t` for `B` and `ω`, determined by `ω y (P v) = B (t y) v`
(`LinearMap.BilinForm.apply_normalProjection`). -/
def normalProjection (hω : ω.Nondegenerate) : V →ₗ[𝕜] S :=
  (ω.flip.toDual hω.flip).symm.toLinearMap ∘ₗ (B ∘ₗ t).flip

/-- **The characterization of the normal projection**: `ω y (P v) = B (t y) v`. -/
@[simp]
theorem apply_normalProjection (y : S) (v : V) :
    ω y (B.normalProjection t hω v) = B (t y) v :=
  apply_toDual_symm_apply (hB := hω.flip) _ y

/-- The normal projection is the adjoint of `t` for the forms `ω` on `S` and `B` on `V`. -/
theorem isAdjointPair_normalProjection : IsAdjointPair ω B t (B.normalProjection t hω) :=
  fun y v ↦ (apply_normalProjection y v).symm

/-- The normal projection of `v` is `x` exactly when `B (t y) v = ω y x` for every `y`. -/
theorem normalProjection_eq_iff {v : V} {x : S} :
    B.normalProjection t hω v = x ↔ ∀ y, B (t y) v = ω y x := by
  refine ⟨fun h y ↦ by rw [← h, apply_normalProjection], fun h ↦ ?_⟩
  refine sub_eq_zero.1 (hω.2 _ fun y ↦ ?_)
  rw [map_sub, apply_normalProjection, h y, sub_self]

/-- The normal projection kills exactly the vectors `B`-orthogonal to the image of `t`. -/
theorem normalProjection_eq_zero_iff {v : V} :
    B.normalProjection t hω v = 0 ↔ ∀ y, B (t y) v = 0 := by
  simp [normalProjection_eq_iff]

/-- When `t` pulls `B` back to `ω`, the normal projection is a left inverse of `t`. -/
theorem normalProjection_comp (htt : ∀ y y', B (t y) (t y') = ω y y') :
    B.normalProjection t hω ∘ₗ t = LinearMap.id :=
  LinearMap.ext fun y' ↦ (normalProjection_eq_iff (hω := hω)).2 fun y ↦ htt y y'

/-- When `t` pulls `B` back to `ω`, the normal projection of `t y` is `y`. -/
@[simp]
theorem normalProjection_apply_apply (htt : ∀ y y', B (t y) (t y') = ω y y') (y : S) :
    B.normalProjection t hω (t y) = y :=
  LinearMap.congr_fun (normalProjection_comp (hω := hω) htt) y

/-- **The normal projection on the symplectic normal space.** Let `D` be a subspace of `V` on which
`B` restricts to a reflexive form, let `W ⊆ D` and let `l` be a section of the quotient map from
the orthogonal `W^⊥` of `W` in `D` onto the symplectic normal space `W^⊥ ⧸ (W ∩ W^⊥)`. For the
normal data given by `l`, with the form induced by `B` on the symplectic normal space, the normal
projection restricts to the quotient map on `W^⊥`. -/
theorem normalProjection_symplecticNormal [FiniteDimensional 𝕜 V] {D : Submodule 𝕜 V}
    {W : Submodule 𝕜 D}
    (hB : (B.domRestrict₁₂ D D).IsRefl)
    (l : SymplecticNormal (B.domRestrict₁₂ D D) W →ₗ[𝕜] W.orthogonalBilin (B.domRestrict₁₂ D D))
    (hl : ∀ y, Submodule.Quotient.mk (l y) = y) (hω : (hB.symplecticNormalForm W).Nondegenerate)
    (u : W.orthogonalBilin (B.domRestrict₁₂ D D)) :
    B.normalProjection (D.subtype ∘ₗ (W.orthogonalBilin _).subtype ∘ₗ l) hω (u : D) =
      Submodule.Quotient.mk u := by
  refine normalProjection_eq_iff.2 fun y ↦ ?_
  conv_rhs => rw [← hl y, IsRefl.symplecticNormalForm_mk]
  simp [LinearMap.domRestrict₁₂_apply]

/-! ### The normal Hessian -/

variable (B t) in
/-- The **normal Hessian** of an endomorphism `K` of the normal data: the bilinear form
`v, w ↦ -ω (K (P v)) (P w)` on `V`, for the normal projection `P`. It is the polarization of the
quadratic Hamiltonian `v ↦ -½ ω (K (P v)) (P v)`, and it is symmetric when `K` is skew-adjoint for
an alternating `ω` (`LinearMap.BilinForm.isSymm_normalHessian`). -/
def normalHessian (hω : ω.Nondegenerate) (K : Module.End 𝕜 S) : LinearMap.BilinForm 𝕜 V :=
  -ω.compl₁₂ (K ∘ₗ B.normalProjection t hω) (B.normalProjection t hω)

@[simp]
theorem normalHessian_apply (K : Module.End 𝕜 S) (v w : V) :
    B.normalHessian t hω K v w =
      -ω (K (B.normalProjection t hω v)) (B.normalProjection t hω w) :=
  (rfl)

/-- **The normal Hessian is represented by `t ∘ K ∘ P`**: `B (t (K (P v))) w = -H v w`. -/
theorem apply_apply_eq_neg_normalHessian (K : Module.End 𝕜 S) (v w : V) :
    B (t (K (B.normalProjection t hω v))) w = -B.normalHessian t hω K v w := by
  rw [normalHessian_apply, neg_neg, apply_normalProjection]

/-- The normal Hessian vanishes when its first argument is killed by the normal projection. -/
theorem normalHessian_apply_eq_zero_of_left (K : Module.End 𝕜 S) {v : V}
    (hv : B.normalProjection t hω v = 0) (w : V) : B.normalHessian t hω K v w = 0 := by
  simp [hv]

/-- The normal Hessian vanishes when its second argument is killed by the normal projection. -/
theorem normalHessian_apply_eq_zero_of_right (K : Module.End 𝕜 S) (v : V) {w : V}
    (hw : B.normalProjection t hω w = 0) : B.normalHessian t hω K v w = 0 := by
  simp [hw]

/-- **The normal Hessian of an infinitesimally symplectic map is symmetric.** If `ω` is alternating
and `K` is skew-adjoint for `ω`, then `-ω (K (P ·)) (P ·)` is a symmetric bilinear form. -/
theorem isSymm_normalHessian (hωa : ω.IsAlt) {K : Module.End 𝕜 S} (hK : ω.IsSkewAdjoint K) :
    (B.normalHessian t hω K).IsSymm := by
  refine LinearMap.BilinForm.isSymm_iff_flip.2 (LinearMap.ext₂ fun v w ↦ ?_)
  simp only [flip_apply, normalHessian_apply, neg_inj]
  rw [hK, Pi.neg_apply, map_neg, hωa.neg_eq]

end LinearMap.BilinForm
