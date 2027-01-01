/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality

/-!
# Galois points and the extended group

Let `G` be an affine group over `k` with coordinate Hopf algebra `H`, and let `L` be a commutative
`k`-algebra. The points `G(L)` are also the `L`-valued points of the extended group `G_L`, whose
coordinate algebra is `L ⊗[k] H`. This file records this identification for the group
`TauCeti.GaloisPoints k H L`, which carries the action of `Gal(L/k)`.

For a `k`-algebra map `τ : L → M` into a `K`-algebra `M`, `baseChange` gives the coefficient
map for restriction in Galois cohomology.

## Main definitions

* `TauCeti.GaloisPoints.baseChangeEquiv`: the identification of `G(L)` with the group of `L`-valued
  points of `G_L`.

* `TauCeti.GaloisPoints.baseChange`: the map `G(L) → G_K(M)` along `τ`.

## Main results

* `TauCeti.GaloisPoints.baseChangeEquiv_map`: naturality in the affine group over `k`.
* `TauCeti.GaloisPoints.baseChangeEquiv_ofRational`: the extension of a rational point.
* `TauCeti.GaloisPoints.baseChangeEquiv_mapValue_map`: compatibility with extension of scalars
  `G(L) → G(M)`.
* `TauCeti.GaloisPoints.baseChange_smul`: equivariance for automorphisms intertwined by `τ`.
* `TauCeti.GaloisPoints.baseChange_comp_algEquiv`: change of `τ` by an automorphism of `L`.
* `TauCeti.GaloisPoints.map_baseChange`: naturality in the group.
-/

public section

open TensorProduct WithConv

namespace TauCeti.GaloisPoints

section Identification

variable {k L H H' : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [Semiring H] [HopfAlgebra k H] [Semiring H'] [HopfAlgebra k H']

variable (k L H) in
/-- The identification of `G(L)` with the group of `L`-valued points of the extended group `G_L`,
whose coordinate algebra is `L ⊗[k] O(G)`. -/
noncomputable def baseChangeEquiv : GaloisPoints k H L ≃* WithConv (L ⊗[k] H →ₐ[L] L) :=
  (equiv k H L).symm.trans AlgHom.baseChangePointsMulEquiv

/-- The extension to `G_L` of a point of `G` is its base change as a homomorphism of algebras. -/
theorem baseChangeEquiv_apply (g : GaloisPoints k H L) :
    baseChangeEquiv k L H g = AlgHom.baseChangePointsMulEquiv ((equiv k H L).symm g) :=
  (rfl)

/-- The point of `G` corresponding to a point of `G_L` is its restriction to `O(G)`. -/
theorem baseChangeEquiv_symm_apply (x : WithConv (L ⊗[k] H →ₐ[L] L)) :
    (baseChangeEquiv k L H).symm x = equiv k H L (AlgHom.baseChangePointsMulEquiv.symm x) :=
  (rfl)

/-- The value on a pure tensor of the extension to `G_L` of a point of `G`. -/
@[simp]
theorem baseChangeEquiv_apply_tmul (g : GaloisPoints k H L) (s : L) (a : H) :
    (baseChangeEquiv k L H g).ofConv (s ⊗ₜ a) = s * ((equiv k H L).symm g).ofConv a := by
  rw [baseChangeEquiv_apply, AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    AlgHom.liftEquiv_tmul, smul_eq_mul]

/-- The values of the point of `G` corresponding to a point of `G_L`. -/
@[simp]
theorem equiv_symm_baseChangeEquiv_symm_apply (x : WithConv (L ⊗[k] H →ₐ[L] L)) (a : H) :
    ((equiv k H L).symm ((baseChangeEquiv k L H).symm x)).ofConv a = x.ofConv (1 ⊗ₜ a) := by
  obtain ⟨g, rfl⟩ := (baseChangeEquiv k L H).surjective x
  rw [MulEquiv.symm_apply_apply, baseChangeEquiv_apply_tmul, one_mul]

/-- **Naturality in the group**: for a homomorphism `f : G → G'` over `k`, the extension to `G'_L`
of `f(g)` is the image under `f` of the extension of `g` to `G_L`. -/
@[simp]
theorem baseChangeEquiv_map (φ : H' →ₐc[k] H) (g : GaloisPoints k H L) :
    baseChangeEquiv k L H' (map L φ g) =
      BialgHom.mapDomain (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)
        (baseChangeEquiv k L H g) := by
  obtain ⟨g, rfl⟩ := (equiv k H L).surjective g
  rw [map_equiv, baseChangeEquiv_apply, baseChangeEquiv_apply, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, BialgHom.baseChangePointsMulEquiv_mapDomain]

/-- The extension to `G_L` of a rational point is its base change. -/
@[simp]
theorem baseChangeEquiv_ofRational (g : WithConv (H →ₐ[k] k)) :
    baseChangeEquiv k L H (ofRational k H L g) = AlgHom.pointsBaseChange L g := by
  rw [baseChangeEquiv_apply, ofRational_apply, MulEquiv.symm_apply_apply,
    AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

/-- The homomorphisms `L ⊗[k] H → L` and `M ⊗[k] H → M` given by a point of `G(L)` and by its image
in `G(M)` are compatible with `τ : L → M`. -/
theorem baseChangeEquiv_mapValue_map {M : Type*} [CommSemiring M] [Algebra k M] (τ : L →ₐ[k] M)
    (g : GaloisPoints k H L) (x : L ⊗[k] H) :
    (baseChangeEquiv k M H (mapValue H τ g)).ofConv
        (Algebra.TensorProduct.map τ (AlgHom.id k H) x) =
      τ ((baseChangeEquiv k L H g).ofConv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Identification

section Extension

variable {k : Type*} (K : Type*) (A : Type*) {L M : Type*} [CommSemiring k] [CommSemiring K]
  [Algebra k K] [Semiring A] [_root_.HopfAlgebra k A] [CommSemiring L] [Algebra k L]
  [CommSemiring M] [Algebra k M] [Algebra K M] [IsScalarTower k K M]

-- `protected` keeps this name from capturing `TauCeti.CommHopfAlgCat.baseChange` in this namespace.
/-- The homomorphism `G(L) → G_K(M)` for `G = Spec A` and `τ : L →ₐ[k] M`. -/
protected noncomputable def baseChange (τ : L →ₐ[k] M) :
    GaloisPoints k A L →ₜ* GaloisPoints K (K ⊗[k] A) M where
  toMonoidHom := (equiv K (K ⊗[k] A) M).toMonoidHom.comp <|
    AlgHom.baseChangePointsMulEquiv.toMonoidHom.comp <|
      (AlgHom.mapValue τ).comp (equiv k A L).symm.toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- Base change applies the value map followed by the equivalence on points. -/
theorem baseChange_apply (τ : L →ₐ[k] M) (x : GaloisPoints k A L) :
    GaloisPoints.baseChange K A τ x = equiv K (K ⊗[k] A) M
      (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue τ ((equiv k A L).symm x))) :=
  (rfl)

variable {A}

/-- The base change of a point `x` sends `c ⊗ a` to `c • τ (x a)`. -/
@[simp]
theorem equiv_symm_baseChange_tmul (τ : L →ₐ[k] M) (x : GaloisPoints k A L) (c : K) (a : A) :
    ((equiv K (K ⊗[k] A) M).symm (GaloisPoints.baseChange K A τ x)).ofConv (c ⊗ₜ a) =
      c • τ (((equiv k A L).symm x).ofConv a) := by
  rw [baseChange_apply, MulEquiv.symm_apply_apply, AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    AlgHom.liftEquiv_tmul, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-- Two points of `G_K` are equal if they agree on the tensors `1 ⊗ a`. -/
theorem ext_one_tmul {x y : GaloisPoints K (K ⊗[k] A) M}
    (h : ∀ a : A, ((equiv K (K ⊗[k] A) M).symm x).ofConv (1 ⊗ₜ a) =
      ((equiv K (K ⊗[k] A) M).symm y).ofConv (1 ⊗ₜ a)) : x = y :=
  (equiv K (K ⊗[k] A) M).symm.injective <| WithConv.ext <|
    Algebra.TensorProduct.ext_ring (AlgHom.ext h)

/-- The base change along `τ` is equivariant for automorphisms `σ` of `L` and `g` of `M` that `τ`
intertwines. -/
theorem baseChange_smul {τ : L →ₐ[k] M} {σ : L ≃ₐ[k] L} {g : M ≃ₐ[K] M}
    (h : ∀ x, g (τ x) = τ (σ x)) (x : GaloisPoints k A L) :
    GaloisPoints.baseChange K A τ (σ • x) = g • GaloisPoints.baseChange K A τ x :=
  ext_one_tmul K fun a ↦ by simp [h]

/-- The base change along `τ ∘ σ` is the base change along `τ` after the action of `σ`. -/
theorem baseChange_comp_algEquiv (τ : L →ₐ[k] M) (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) :
    GaloisPoints.baseChange K A (τ.comp (σ : L →ₐ[k] L)) x =
      GaloisPoints.baseChange K A τ (σ • x) :=
  ext_one_tmul K fun a ↦ by simp

variable (k A M) in
/-- The base change along the identity of `M` is a bijection of `G(M)` with `G_K(M)`. -/
theorem baseChange_id_bijective : Function.Bijective (GaloisPoints.baseChange K A (.id k M)) := by
  let e : GaloisPoints k A M ≃* GaloisPoints K (K ⊗[k] A) M :=
    (equiv k A M).symm.trans (AlgHom.baseChangePointsMulEquiv.trans (equiv K (K ⊗[k] A) M))
  have h : ⇑(GaloisPoints.baseChange K A (.id k M)) = e := by
    funext x
    simp [e, baseChange_apply]
  exact h ▸ e.bijective

/-- The base change is natural in the group. -/
theorem map_baseChange {B : Type*} [Semiring B] [_root_.HopfAlgebra k B] (φ : A →ₐc[k] B)
    (τ : L →ₐ[k] M) (x : GaloisPoints k B L) :
    map M (Bialgebra.TensorProduct.map (BialgHom.id K K) φ) (GaloisPoints.baseChange K B τ x) =
      GaloisPoints.baseChange K A τ (map L φ x) :=
  ext_one_tmul K fun a ↦ by simp

end Extension

end TauCeti.GaloisPoints
