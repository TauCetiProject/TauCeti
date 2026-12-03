/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.OrthogonalExtension
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal

/-!
# The Hessian of a quadratic Hamiltonian on normal data

Let `B` be a bilinear form on a space `V`, and let `(S, ω)` be normal data: a finite-dimensional
space `S` with a nondegenerate bilinear form `ω`, and a linear map `t : S → V`. This is the shape
of the conformal symplectic normal data of an isotropic submanifold `N` of a contact manifold
`(M, α)` at a point `x`: `V = T_x M`, `B = dα_x`, and `t` lifts the conformal symplectic normal
space `S`, with its form `ω` induced by `dα_x`, into the contact hyperplane.

The **normal projection** `P : V → S` is the left adjoint of `t` for the flipped forms,
`P = B.flip.leftAdjoint t hω.flip` (`LinearMap.BilinForm.leftAdjoint`): it is determined by

`ω y (P v) = B (t y) v` for all `y ∈ S` and `v ∈ V`.

It kills exactly the vectors `v` with `B (t y) v = 0` for every `y`. When `t` lands in the
`B`-orthogonal of `T_x N` these include the tangent vectors of `N`, and for an alternating `B`
whose kernel is spanned by the Reeb vector they include the Reeb vector. When `t` pulls `B` back
to `ω`, `P` is a left inverse of `t`. For the symplectic normal space `W^⊥ ⧸ W` of an isotropic
subspace `W`, with `t` given by a section of the quotient map, `P` restricts to the quotient map on
`W^⊥` (`LinearMap.BilinForm.leftAdjoint_flip_apply_eq_mk`).

For an endomorphism `K` of `S`, the **Hamiltonian Hessian** of `K`
(`LinearMap.BilinForm.hamiltonianHessian`) is the bilinear form

`H v w = -ω (K (P v)) (P w)` on `V`.

When `ω` is alternating and `K` is infinitesimally symplectic, that is skew-adjoint for `ω`, the
Hamiltonian Hessian is symmetric (`LinearMap.BilinForm.isSymm_hamiltonianHessian`), so it is the
polarization of the quadratic Hamiltonian `v ↦ -½ ω (K (P v)) (P v)`. It vanishes as soon as one
argument is killed by `P` (`LinearMap.BilinForm.hamiltonianHessian_apply_eq_zero_of_left`,
`LinearMap.BilinForm.hamiltonianHessian_apply_eq_zero_of_right`). Its defining property is that
the composite `t ∘ K ∘ P` represents `-H` through `B`:

`B (t (K (P v))) w = -H v w` for all `v` and `w`

(`LinearMap.BilinForm.apply_apply_eq_neg_hamiltonianHessian`). The linearization `L` of a contact
Hamiltonian vector field at a second-order zero `x` of its Hamiltonian lies in the contact
hyperplane and is determined there by `dα_x(L v, w) = -Hess(v, w)` for `w` in the contact
hyperplane (`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`, in the namespace
`TauCeti.SmoothForm.IsContactForm`). So a Hamiltonian with Hessian `H` at `x` has linearization
`t ∘ K ∘ P`, which kills the vectors killed by `P` and acts on the normal data by `K`, since
`P ∘ t` is the identity. This is the infinitesimal statement behind the correcting flow of the
isotropic neighbourhood theorem, which realizes a prescribed path of conformal symplectic normal
maps by a contact Hamiltonian flow.

## Main definitions

* `LinearMap.BilinForm.hamiltonianHessian`: the form `-ω (K (P ·)) (P ·)`.

## Main results

* `LinearMap.BilinForm.leftAdjoint_flip_apply_eq_mk`: for the symplectic normal space,
  the normal projection is the quotient map on the orthogonal.
* `LinearMap.BilinForm.isSymm_hamiltonianHessian`: the Hamiltonian Hessian of an infinitesimally
  symplectic map is symmetric.
* `LinearMap.BilinForm.apply_apply_eq_neg_hamiltonianHessian`: `t ∘ K ∘ P` represents `-H`
  through `B`.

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

/-! ### The normal projection on the symplectic normal space -/

/-- **The normal projection on the symplectic normal space.** Let `D` be a subspace of `V` on which
`B` restricts to a reflexive form, let `W ⊆ D` and let `l` be a section of the quotient map from
the orthogonal `W^⊥` of `W` in `D` onto the symplectic normal space `W^⊥ ⧸ (W ∩ W^⊥)`. For the
normal data given by `l`, with the form induced by `B` on the symplectic normal space, the normal
projection `B.flip.leftAdjoint` restricts to the quotient map on `W^⊥`. -/
theorem leftAdjoint_flip_apply_eq_mk [FiniteDimensional 𝕜 V] {D : Submodule 𝕜 V}
    {W : Submodule 𝕜 D}
    (hB : (B.domRestrict₁₂ D D).IsRefl)
    (l : SymplecticNormal (B.domRestrict₁₂ D D) W →ₗ[𝕜] W.orthogonalBilin (B.domRestrict₁₂ D D))
    (hl : ∀ y, Submodule.Quotient.mk (l y) = y) (hω : (hB.symplecticNormalForm W).Nondegenerate)
    (u : W.orthogonalBilin (B.domRestrict₁₂ D D)) :
    B.flip.leftAdjoint (D.subtype ∘ₗ (W.orthogonalBilin _).subtype ∘ₗ l)
      (Nondegenerate.flip hω) (u : D) = Submodule.Quotient.mk u := by
  refine ((eq_leftAdjoint_iff _ _ _).2 fun y ↦ ?_).symm
  conv_lhs => rw [flip_apply, ← hl y, IsRefl.symplecticNormalForm_mk]
  simp [LinearMap.domRestrict₁₂_apply]

/-! ### The Hamiltonian Hessian -/

variable (B t) in
/-- The **Hamiltonian Hessian** of an endomorphism `K` of the normal data: the bilinear form
`v, w ↦ -ω (K (P v)) (P w)` on `V`, for the normal projection
`P = B.flip.leftAdjoint t hω.flip`, determined by `ω y (P v) = B (t y) v`. When `K` is
skew-adjoint for an alternating `ω` it is symmetric
(`LinearMap.BilinForm.isSymm_hamiltonianHessian`), and then it is the polarization, hence the
Hessian, of the quadratic Hamiltonian `v ↦ -½ ω (K (P v)) (P v)`. -/
def hamiltonianHessian (hω : ω.Nondegenerate) (K : Module.End 𝕜 S) : LinearMap.BilinForm 𝕜 V :=
  -ω.compl₁₂ (K ∘ₗ B.flip.leftAdjoint t hω.flip) (B.flip.leftAdjoint t hω.flip)

@[simp]
theorem hamiltonianHessian_apply (K : Module.End 𝕜 S) (v w : V) :
    B.hamiltonianHessian t hω K v w =
      -ω (K (B.flip.leftAdjoint t hω.flip v)) (B.flip.leftAdjoint t hω.flip w) :=
  (rfl)

/-- **The Hamiltonian Hessian is represented by `t ∘ K ∘ P`**: `B (t (K (P v))) w = -H v w`. -/
theorem apply_apply_eq_neg_hamiltonianHessian (K : Module.End 𝕜 S) (v w : V) :
    B (t (K (B.flip.leftAdjoint t hω.flip v))) w = -B.hamiltonianHessian t hω K v w := by
  rw [hamiltonianHessian_apply, neg_neg]
  exact (apply_leftAdjoint (B := B.flip) (t := t) hω.flip w _).symm

/-- The Hamiltonian Hessian vanishes when its first argument is killed by the normal projection. -/
theorem hamiltonianHessian_apply_eq_zero_of_left (K : Module.End 𝕜 S) {v : V}
    (hv : B.flip.leftAdjoint t hω.flip v = 0) (w : V) :
    B.hamiltonianHessian t hω K v w = 0 := by
  simp [hv]

/-- The Hamiltonian Hessian vanishes when its second argument is killed by the normal projection. -/
theorem hamiltonianHessian_apply_eq_zero_of_right (K : Module.End 𝕜 S) (v : V) {w : V}
    (hw : B.flip.leftAdjoint t hω.flip w = 0) : B.hamiltonianHessian t hω K v w = 0 := by
  simp [hw]

/-- **The Hamiltonian Hessian of an infinitesimally symplectic map is symmetric.** If `ω` is
alternating and `K` is skew-adjoint for `ω`, then `-ω (K (P ·)) (P ·)` is a symmetric bilinear
form. -/
theorem isSymm_hamiltonianHessian (hωa : ω.IsAlt) {K : Module.End 𝕜 S} (hK : ω.IsSkewAdjoint K) :
    (B.hamiltonianHessian t hω K).IsSymm := by
  refine LinearMap.BilinForm.isSymm_iff_flip.2 (LinearMap.ext₂ fun v w ↦ ?_)
  simp only [flip_apply, hamiltonianHessian_apply, neg_inj]
  rw [hK, Pi.neg_apply, map_neg, hωa.neg_eq]

end LinearMap.BilinForm
