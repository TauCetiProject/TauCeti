/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
public import TauCeti.RingTheory.WeilRestriction.Smooth
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The infinite adelic points as real points of the restriction of scalars

Let `K` be a number field and `G = Spec H` an affine monoid or group over `K`. The infinite adele
ring of `ℚ` is `ℝ`, so restriction of scalars from `K` to `ℚ` identifies the infinite adelic
points of `G` with the real points of an affine group over `ℚ`:
```
(Res_{K/ℚ} G)(ℝ) ≃ G(K_∞).
```
On a point `x` it is given at an infinite place `w` by the homomorphism `K ⊗ ℝ → K_w`. It is an
isomorphism of topological groups, natural in `G`, and it carries the inclusion of the rational
points of `Res_{K/ℚ} G` in its real points to the diagonal embedding of `G(K)` in `G(K_∞)`.

So statements on the real points of affine groups over `ℚ` apply to `G(K_∞)`. If `G` is of finite
type, then `G(K_∞)` is isomorphic to a closed subgroup of some `GLₙ(ℝ)`, even when `K` has no real
place. If `G` is smooth, then the isomorphism is a diffeomorphism from the real Lie group
`(Res_{K/ℚ} G)(ℝ)` to the real Lie group `G(K_∞)`, whose charts come from the completions `K_w`.

## Main definitions

* `TauCeti.AdelicPoints.ratInfinitePointsContinuousMulEquiv`: `G(ℚ_∞) ≃ₜ* G(ℝ)` for `G` over `ℚ`.
* `TauCeti.Algebra.WeilRestriction.realPointsContinuousMulEquiv`: `(Res_{K/ℚ} G)(ℝ) ≃ₜ* G(K_∞)`.
* `TauCeti.Algebra.WeilRestriction.baseChangeRealPointsContinuousMulEquiv`: the same for the real
  points of the base change `(Res_{K/ℚ} G)_ℝ`.
* `TauCeti.Algebra.WeilRestriction.realPointsDiffeomorph`: for smooth `G`, the same isomorphism as a
  diffeomorphism.

## Main results

* `TauCeti.Algebra.WeilRestriction.realPointsContinuousMulEquiv_apply_apply`: the value of the
  isomorphism at an infinite place;
  `TauCeti.Algebra.WeilRestriction.productMap_pointsMulEquiv_realPointsContinuousMulEquiv_symm`
  characterizes its inverse.
* `TauCeti.Algebra.WeilRestriction.realPointsContinuousMulEquiv_rationalToReal`: compatibility with
  the embeddings of rational points.
* `TauCeti.Algebra.WeilRestriction.realPointsContinuousMulEquiv_mapDomain_mapBialgHom`: naturality.
* `TauCeti.AdelicPoints.exists_isClosedEmbedding_infinitePoints_generalLinearGroup`: `G(K_∞)` is a
  closed subgroup of some `GLₙ(ℝ)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.4, (2), p. 8.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields TensorProduct Topology WithConv

open scoped ContDiff Manifold InfiniteAdeleExtension MatrixGroups
  NumberField.InfinitePlace.Completion

namespace TauCeti

open PointTopology

namespace AdelicPoints

variable (H : Type*) [Semiring H] [Bialgebra ℚ H]

/-- For an affine monoid or group over `ℚ`, the infinite adelic points are the real points, as
topological monoids. -/
def ratInfinitePointsContinuousMulEquiv : InfinitePoints ℚ H ≃ₜ* WithConv (H →ₐ[ℚ] ℝ) :=
  InfiniteAdeleRing.ratContinuousAlgEquiv.mapValueContinuousMulEquiv

variable {H}

/-- The real point attached to an infinite adelic point over `ℚ` is its component at the infinite
place, read in `ℝ`. -/
@[simp]
theorem ratInfinitePointsContinuousMulEquiv_apply_apply (x : InfinitePoints ℚ H) (h : H) :
    ratInfinitePointsContinuousMulEquiv H x h =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (x h Rat.infinitePlace) := by
  rw [← InfiniteAdeleRing.ratContinuousAlgEquiv_apply]
  exact ContinuousAlgEquiv.mapValueContinuousMulEquiv_apply_apply _ x h

/-- The infinite adelic point over `ℚ` attached to a real point `x` has value `x h` at `h` and at
the infinite place. -/
@[simp]
theorem ratInfinitePointsContinuousMulEquiv_symm_apply_apply (x : WithConv (H →ₐ[ℚ] ℝ)) (h : H)
    (w : InfinitePlace ℚ) :
    (ratInfinitePointsContinuousMulEquiv H).symm x h w =
      InfinitePlace.Completion.ofReal w (x h) := by
  rw [← infiniteAdeleOfReal_apply, ← InfiniteAdeleRing.coe_ratContinuousAlgEquiv_symm]
  exact congrArg (fun a : InfiniteAdeleRing ℚ ↦ a w)
    (ContinuousAlgEquiv.mapValueContinuousMulEquiv_symm_apply_apply _ x h)

/-- The inverse isomorphism `G(ℝ) ≃ G(ℚ_∞)` is change of coefficients along `ℝ ≃ ℚ_∞`. -/
theorem ratInfinitePointsContinuousMulEquiv_symm_apply (x : WithConv (H →ₐ[ℚ] ℝ)) :
    (ratInfinitePointsContinuousMulEquiv H).symm x =
      AlgHom.mapValue (InfiniteAdeleRing.ratContinuousAlgEquiv.symm : ℝ →ₐ[ℚ] InfiniteAdeleRing ℚ)
        x := by
  rw [ratInfinitePointsContinuousMulEquiv, ContinuousAlgEquiv.mapValueContinuousMulEquiv_symm,
    ContinuousAlgEquiv.mapValueContinuousMulEquiv_apply]

/-- The isomorphism of the infinite adelic points over `ℚ` with the real points carries the rational
diagonal to the inclusion `G(ℚ) → G(ℝ)`. -/
@[simp]
theorem ratInfinitePointsContinuousMulEquiv_infiniteDiagonal (g : WithConv (H →ₐ[ℚ] ℚ)) :
    ratInfinitePointsContinuousMulEquiv H (infiniteDiagonal ℚ H g) = rationalToReal ℚ H g := by
  rw [infiniteDiagonal_def, rationalToReal_def, ratInfinitePointsContinuousMulEquiv,
    ContinuousAlgEquiv.mapValueContinuousMulEquiv_apply]
  exact AlgHom.mapValue_mapValue_ofId _ g

end AdelicPoints

namespace Algebra.WeilRestriction

open AdelicPoints

variable (K H : Type*) [Field K] [NumberField K] [CommRing H]

section Bialgebra

variable [Bialgebra K H]

/-- **The infinite adelic points are real points.** For an affine monoid or group `G = Spec H` over
a number field `K`, the real points of the restriction of scalars `Res_{K/ℚ} G` are the points of
`G` over the infinite adeles of `K`, as topological monoids. -/
def realPointsContinuousMulEquiv :
    WithConv (WeilRestriction ℚ K H →ₐ[ℚ] ℝ) ≃ₜ* InfinitePoints K H :=
  (ratInfinitePointsContinuousMulEquiv (WeilRestriction ℚ K H)).symm.trans
    (infinitePointsContinuousMulEquiv ℚ K H)

variable {K H}

omit [CommRing H] [Bialgebra K H] in
/-- The base-change isomorphism `ℚ_∞ ⊗ K ≃ K_∞`, read on `K ⊗ ℝ`, is given at `w` by the embeddings
of `K` and `ℝ` in `K_w`. -/
private theorem infiniteAdeleBaseChangeAlgEquiv_lTensor_apply (t : K ⊗[ℚ] ℝ)
    (w : InfinitePlace K) :
    infiniteAdeleBaseChangeAlgEquiv ℚ K (Algebra.TensorProduct.comm ℚ K (InfiniteAdeleRing ℚ)
        (Algebra.TensorProduct.lTensor (S := K) K
          (InfiniteAdeleRing.ratContinuousAlgEquiv.symm : ℝ →ₐ[ℚ] InfiniteAdeleRing ℚ) t)) w =
      Algebra.TensorProduct.productMap (algebraMap K w.Completion).toRatAlgHom
        (InfinitePlace.Completion.ofReal w).toRatAlgHom t := by
  induction t using TensorProduct.inductionOn with
  | tmul a r =>
    rw [coe_infiniteAdeleBaseChangeAlgEquiv]
    simp [mul_comm]
  | add x y hx hy =>
    simp only [map_add, InfiniteAdeleRing.add_apply, ← hx, ← hy]

/-- **The isomorphism at an infinite place.** A real point `x` of `Res_{K/ℚ} G` corresponds to a
point of `G` over `K ⊗ ℝ`. The component at `w` of the associated infinite adelic point is the
image of that point under the homomorphism `K ⊗ ℝ → K_w` given by the embeddings of `K` and `ℝ`. -/
@[simp]
theorem realPointsContinuousMulEquiv_apply_apply (x : WithConv (WeilRestriction ℚ K H →ₐ[ℚ] ℝ))
    (h : H) (w : InfinitePlace K) :
    realPointsContinuousMulEquiv K H x h w =
      Algebra.TensorProduct.productMap (algebraMap K w.Completion).toRatAlgHom
        (InfinitePlace.Completion.ofReal w).toRatAlgHom (pointsMulEquiv ℚ K H ℝ x h) := by
  rw [realPointsContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ratInfinitePointsContinuousMulEquiv_symm_apply, ← infiniteAdeleBaseChangeAlgEquiv_lTensor_apply,
    ← pointsMulEquiv_mapValue_apply, ← infinitePointsContinuousMulEquiv_apply]

/-- **The inverse at an infinite place.** The real point of `Res_{K/ℚ} G` attached to an infinite
adelic point `y` corresponds to the point of `G` over `K ⊗ ℝ` whose image under `K ⊗ ℝ → K_w` is the
component of `y` at `w`, for every infinite place `w`. -/
theorem productMap_pointsMulEquiv_realPointsContinuousMulEquiv_symm (y : InfinitePoints K H)
    (h : H) (w : InfinitePlace K) :
    Algebra.TensorProduct.productMap (algebraMap K w.Completion).toRatAlgHom
        (InfinitePlace.Completion.ofReal w).toRatAlgHom
        (pointsMulEquiv ℚ K H ℝ ((realPointsContinuousMulEquiv K H).symm y) h) = y h w := by
  rw [← realPointsContinuousMulEquiv_apply_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The isomorphism `(Res_{K/ℚ} G)(ℝ) ≃ G(K_∞)` carries the inclusion of the rational points of
`Res_{K/ℚ} G`, which are the points of `G` over `K`, to the diagonal embedding of `G(K)`. -/
@[simp]
theorem realPointsContinuousMulEquiv_rationalToReal
    (x : WithConv (WeilRestriction ℚ K H →ₐ[ℚ] ℚ)) :
    realPointsContinuousMulEquiv K H (rationalToReal ℚ (WeilRestriction ℚ K H) x) =
      infiniteDiagonal K H (basePointsMulEquiv ℚ K H x) := by
  rw [realPointsContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ← ratInfinitePointsContinuousMulEquiv_infiniteDiagonal, ContinuousMulEquiv.symm_apply_apply,
    infinitePointsContinuousMulEquiv_infiniteDiagonal]

/-- **Naturality.** The isomorphism `(Res_{K/ℚ} G)(ℝ) ≃ G(K_∞)` commutes with the maps induced by a
homomorphism of affine monoids or groups over `K`. -/
theorem realPointsContinuousMulEquiv_mapDomain_mapBialgHom {H' : Type*} [CommRing H']
    [Bialgebra K H'] (φ : H →ₐc[K] H') (x : WithConv (WeilRestriction ℚ K H' →ₐ[ℚ] ℝ)) :
    realPointsContinuousMulEquiv K H (BialgHom.mapDomain (mapBialgHom ℚ K φ) x) =
      BialgHom.mapDomain φ (realPointsContinuousMulEquiv K H' x) := by
  simp only [realPointsContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ratInfinitePointsContinuousMulEquiv_symm_apply, ← BialgHom.mapDomain_mapValue_apply,
    infinitePointsContinuousMulEquiv_mapDomain_mapBialgHom]

variable (K H)

/-- **The infinite adelic points are the real points of a real algebraic group.** For an affine
group, or only an affine monoid, `G = Spec H` over a number field `K`, the real points of the base
change `(Res_{K/ℚ} G)_ℝ` are the points of `G` over the infinite adeles of `K`, as topological
groups or monoids. -/
def baseChangeRealPointsContinuousMulEquiv :
    WithConv (ℝ ⊗[ℚ] WeilRestriction ℚ K H →ₐ[ℝ] ℝ) ≃ₜ* InfinitePoints K H :=
  (baseChangePointsContinuousMulEquiv (k := ℚ) (K := ℝ)).symm.trans
    (WeilRestriction.realPointsContinuousMulEquiv K H)

/-- On the base change of a real point `x` of `Res_{K/ℚ} G`, the isomorphism
`(Res_{K/ℚ} G)_ℝ(ℝ) ≃ G(K_∞)` is the isomorphism `(Res_{K/ℚ} G)(ℝ) ≃ G(K_∞)`. -/
@[simp]
theorem baseChangeRealPointsContinuousMulEquiv_baseChangePointsMulEquiv
    (x : WithConv (WeilRestriction ℚ K H →ₐ[ℚ] ℝ)) :
    baseChangeRealPointsContinuousMulEquiv K H (AlgHom.baseChangePointsMulEquiv x) =
      realPointsContinuousMulEquiv K H x := by
  rw [← baseChangePointsContinuousMulEquiv_apply, baseChangeRealPointsContinuousMulEquiv,
    ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_apply]

end Bialgebra

section Smooth

variable [HopfAlgebra K H] [Algebra.Smooth K H]

/-- For a smooth affine group `G` over a number field `K`, the isomorphism
`(Res_{K/ℚ} G)(ℝ) ≃ G(K_∞)` is a diffeomorphism of real Lie groups. On the left the charts are those
of the smooth affine group `Res_{K/ℚ} G`; on the right they are products of charts over the
completions `K_w`. -/
def realPointsDiffeomorph :
    WithConv (WeilRestriction ℚ K H →ₐ[ℚ] ℝ)
      ≃ₘ⟮𝓘(ℝ, ModelSpace ℚ (WeilRestriction ℚ K H) ℝ), infinitePointsModel K H⟯
        InfinitePoints K H :=
  (realPointsContinuousMulEquiv K H).toDiffeomorph _ _

@[simp]
theorem coe_realPointsDiffeomorph :
    ⇑(realPointsDiffeomorph K H) = realPointsContinuousMulEquiv K H :=
  ContinuousMulEquiv.coe_toDiffeomorph _

@[simp]
theorem coe_realPointsDiffeomorph_symm :
    ⇑(realPointsDiffeomorph K H).symm = (realPointsContinuousMulEquiv K H).symm :=
  ContinuousMulEquiv.coe_toDiffeomorph_symm _

end Smooth

end Algebra.WeilRestriction

/-- **The infinite adelic points are a closed matrix group over `ℝ`.** For an affine group `G` of
finite type over a number field `K`, the group `G(K_∞)` is isomorphic, as a topological group, to a
closed subgroup of some `GLₙ(ℝ)`. -/
theorem AdelicPoints.exists_isClosedEmbedding_infinitePoints_generalLinearGroup (K H : Type*)
    [Field K] [NumberField K] [CommSemiring H] [HopfAlgebra K H] [Algebra.FiniteType K H] :
    ∃ (n : ℕ) (f : InfinitePoints K H →* GL (Fin n) ℝ), IsClosedEmbedding f := by
  let : CommRing H := (algebraMap K H).commSemiringToCommRing
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℚ (Algebra.WeilRestriction ℚ K H)) :=
    inferInstance
  let E := Algebra.WeilRestriction.realPointsContinuousMulEquiv K H
  exact ⟨e.dim, (e.onPoints ℝ).comp E.symm.toMulEquiv.toMonoidHom,
    (e.isClosedEmbedding_onPoints ℝ).comp E.symm.toHomeomorph.isClosedEmbedding⟩

end TauCeti
