/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
-- `Bialgebra.CounitAlgebra` and its identification with the coefficient algebra live here.
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import TauCeti.Algebra.DualNumber.Map
import TauCeti.Algebra.DualNumber.Basic

/-!
# Points valued in the counit algebra

Tangent vectors at the identity of `Spec H` are derivations valued in
`Bialgebra.CounitAlgebra R H B`, and the points that conjugate them are therefore points valued
in that same algebra. The counit algebra is `B` carrying one extra `H`-algebra structure, which
an `R`-algebra homomorphism out of `H` does not see, so those points are just the `B`-points.

This file records that identification as an isomorphism of convolution monoids, so that a
computation of the adjoint action stated for counit-algebra-valued points can be read off the
ordinary functor of points.

For `H` a commutative Hopf algebra, a tangent vector `x` with values in the counit algebra of
`B` gives the point `1 + ε x` of `G(B[ε])` (`Derivation.dualNumberPoint`), and these are exactly
the points of `G(B[ε])` over the identity (`Derivation.mem_ker_mapValue_fstHom_iff`): this is
`derivationMulEquivTangentKer` read through the identification of the counit algebra with `B`,
and it is packaged as a group isomorphism (`TauCeti.derivationMulEquivKerMapValueFstHom`).
Similarly, the tangent vectors with values in `B[ε]` are the sums `A + ε C` of tangent vectors
`A` and `C` with values in `B` (`Derivation.dualNumberTangentEquiv`).

## Main declarations

* `TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv`: points valued in the counit algebra are the
  points valued in the coefficient algebra.
* `TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue`: the identification is
  postcomposition with `TauCeti.Bialgebra.CounitAlgebra.algEquivSelf`.
* `TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv_mapValue` and
  `TauCeti.Bialgebra.CounitAlgebra.mapValue_pointsMulEquiv_symm_apply`: the identification is
  natural in the coefficient algebra.
* `TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv_mapDomain`: the identification is natural
  in the bialgebra of the domain.
* `Derivation.dualNumberPoint x`: the point `1 + ε x` of `G(B[ε])` of a tangent vector `x`.
* `Derivation.dualNumberPoint_eq_one_iff`: the point `1 + ε x` is the identity exactly when `x = 0`.
* `Derivation.toConv_toLinearMap_mapValue_dualNumberPoint`: a homomorphism `χ : B[ε] →ₐ[R] C`
  carries `1 + ε x` to `1 + (χ ε) x`.
* `Derivation.mem_ker_mapValue_fstHom_iff`: the points of `G(B[ε])` over the identity are the
  points `1 + ε x`.
* `TauCeti.derivationMulEquivKerMapValueFstHom`: `x ↦ 1 + ε x` is a group isomorphism from the
  tangent vectors onto the points of `G(B[ε])` over the identity.
* `Derivation.dualNumberTangentEquiv`: the tangent vectors with values in `B[ε]` are the sums
  `A + ε C` of tangent vectors with values in `B`.
* `Derivation.mapValue_dualNumberMap_dualNumberPoint`: the point `1 + ε x` is natural in the
  coefficient algebra.
* `Derivation.mapDomain_dualNumberPoint`: a homomorphism of groups carries `1 + ε x` to
  `1 + ε dφ(x)`, for its differential `dφ` (`TauCeti.derivationComp`).
* `WithConv.mapValue_inlAlgHom_mul_dualNumberPoint`: a point `g` conjugates `1 + ε x` to
  `1 + ε Ad(g) x`.
-/

public section

open WithConv

namespace TauCeti

namespace Bialgebra.CounitAlgebra

universe u v w

variable (R : Type u) (H : Type v) (B : Type w)
variable [CommSemiring R] [Semiring H] [_root_.Bialgebra R H] [CommSemiring B] [Algebra R B]

/-- Points valued in the counit algebra of `H` are the points valued in the coefficient algebra
`B` itself: the counit algebra is `B` with one extra `H`-algebra structure, which an `R`-algebra
homomorphism out of `H` does not see. The identification is an isomorphism of convolution
monoids. -/
noncomputable def pointsMulEquiv :
    WithConv (H →ₐ[R] CounitAlgebra R H B) ≃* WithConv (H →ₐ[R] B) where
  toFun := AlgHom.mapValue (H := H) (algEquivSelf R H B).toAlgHom
  invFun := AlgHom.mapValue (H := H) (algEquivSelf R H B).symm.toAlgHom
  left_inv _ := by
    apply WithConv.ofConv_injective
    ext x
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
    exact AlgEquiv.symm_apply_apply _ _
  right_inv _ := by
    apply WithConv.ofConv_injective
    ext x
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
    exact AlgEquiv.apply_symm_apply _ _
  map_mul' := map_mul _

/-- The transport of points is postcomposition with the identification of the counit algebra
with the coefficient algebra. -/
theorem pointsMulEquiv_eq_mapValue (g : WithConv (H →ₐ[R] CounitAlgebra R H B)) :
    pointsMulEquiv R H B g =
      AlgHom.mapValue (H := H) (algEquivSelf R H B).toAlgHom g :=
  (rfl)

/-- Transporting a counit-algebra-valued point does not change its values. -/
@[simp]
theorem pointsMulEquiv_apply (g : WithConv (H →ₐ[R] CounitAlgebra R H B)) (h : H) :
    (pointsMulEquiv R H B g).ofConv h = algEquivSelf R H B (g.ofConv h) := by
  rw [pointsMulEquiv_eq_mapValue, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  rfl

/-- Transporting a `B`-valued point into the counit algebra does not change its values. -/
@[simp]
theorem pointsMulEquiv_symm_apply (f : WithConv (H →ₐ[R] B)) (h : H) :
    ((pointsMulEquiv R H B).symm f).ofConv h = (algEquivSelf R H B).symm (f.ofConv h) := by
  -- The inverse map is postcomposition with the inverse coefficient equivalence.
  change (AlgHom.mapValue (H := H) (algEquivSelf R H B).symm.toAlgHom f).ofConv h =
    (algEquivSelf R H B).symm (f.ofConv h)
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  rfl

/-- Changing the domain of a point commutes with the identification of counit-valued points
with coefficient-valued points. -/
@[simp]
theorem pointsMulEquiv_mapDomain {G : Type*} [Semiring G] [_root_.Bialgebra R G]
    (φ : G →ₐc[R] H) (g : WithConv (H →ₐ[R] CounitAlgebra R H B)) :
    pointsMulEquiv R G B (BialgHom.mapDomain (A := CounitAlgebra R G B) φ g) =
      BialgHom.mapDomain φ (pointsMulEquiv R H B g) := by
  rw [pointsMulEquiv_eq_mapValue, pointsMulEquiv_eq_mapValue]
  -- The two counit coefficient synonyms have the same inherited `R`-algebra structure.
  have hCoeff : (algEquivSelf R G B).toAlgHom = (algEquivSelf R H B).toAlgHom := by
    apply AlgHom.ext
    intro x
    exact (algEquivSelf_apply R G B x).trans (algEquivSelf_apply R H B x).symm
  rw [hCoeff]
  exact (BialgHom.mapDomain_mapValue_apply φ (algEquivSelf R H B).toAlgHom g).symm

/-- Reading coefficient-valued points as counit-valued points commutes with changing the domain. -/
@[simp]
theorem mapDomain_pointsMulEquiv_symm_apply {G : Type*} [Semiring G] [_root_.Bialgebra R G]
    (φ : G →ₐc[R] H) (f : WithConv (H →ₐ[R] B)) :
    BialgHom.mapDomain (A := CounitAlgebra R G B) φ ((pointsMulEquiv R H B).symm f) =
      (pointsMulEquiv R G B).symm (BialgHom.mapDomain φ f) := by
  rw [MulEquiv.eq_symm_apply, pointsMulEquiv_mapDomain, MulEquiv.apply_symm_apply]

section Naturality

variable {C : Type*} [CommSemiring C] [Algebra R C]

/-- The counit-points equivalence is natural in the coefficient algebra. -/
theorem pointsMulEquiv_mapValue (phi : B →ₐ[R] C)
    (g : WithConv (H →ₐ[R] CounitAlgebra R H B)) :
    pointsMulEquiv R H C
        (AlgHom.mapValue (H := H)
          (mapAlgHom (R := R) (A := H) (B := B) (C := C) phi) g) =
      AlgHom.mapValue (H := H) phi (pointsMulEquiv R H B g) := by
  apply WithConv.ofConv_injective
  ext h
  simp only [AlgHom.mapValue_apply, pointsMulEquiv_apply, AlgHom.coe_comp,
    Function.comp_apply, mapAlgHom_apply]
  exact algEquivSelf_map phi _

/-- Naturality of the inverse counit-points equivalence in the coefficient algebra. -/
theorem mapValue_pointsMulEquiv_symm_apply (phi : B →ₐ[R] C)
    (f : WithConv (H →ₐ[R] B)) :
    AlgHom.mapValue (H := H)
        (mapAlgHom (R := R) (A := H) (B := B) (C := C) phi)
        ((pointsMulEquiv R H B).symm f) =
      (pointsMulEquiv R H C).symm (AlgHom.mapValue (H := H) phi f) := by
  apply (pointsMulEquiv R H C).injective
  rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Naturality

end Bialgebra.CounitAlgebra

section PointsTransport

variable {R H B : Type*} [CommSemiring R] [Semiring H] [_root_.Bialgebra R H] [CommSemiring B]
  [Algebra R B]

/-- Transporting a point through the coefficient equivalence does not change its underlying
linear map. -/
@[simp]
theorem _root_.WithConv.algEquivSelf_comp_pointsMulEquiv_symm (g : WithConv (H →ₐ[R] B)) :
    (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g).ofConv.toLinearMap =
      g.ofConv.toLinearMap := by
  apply LinearMap.ext
  intro x
  dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [Bialgebra.CounitAlgebra.pointsMulEquiv_symm_apply]
  exact AlgEquiv.apply_symm_apply _ _

end PointsTransport

end TauCeti

namespace Derivation

open TauCeti WithConv TrivSqZeroExt DualNumber

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]

/- In the `simp` calls below, `Bialgebra.CounitAlgebra.algEquivSelf_apply` is removed: it would
erase the identification of the counit algebra with `B` inside dual-number coordinates, after
which the component lemmas such as `TrivSqZeroExt.fst_inr` no longer match. -/

/-- **The dual-number point `1 + ε x`** of a tangent vector `x`: the point of `G(B[ε])` whose
classical part is the identity and whose infinitesimal part is `x`. -/
noncomputable def dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    WithConv (H →ₐ[R] B[ε]) :=
  AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H B).toAlgHom.dualNumberMap
    (derivationMulEquivTangentKer R H B (Multiplicative.ofAdd x)).val

/-- The value of `1 + ε x` at `a` is `counit a + ε x a`. -/
@[simp]
theorem dualNumberPoint_apply (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) (a : H) :
    x.dualNumberPoint.ofConv a =
      inl (algebraMap R B (Coalgebra.counit a)) +
        inr (Bialgebra.CounitAlgebra.algEquivSelf R H B (x a)) := by
  ext
  · simp only [dualNumberPoint, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.dualNumberMap_fst, fst_add, fst_inl, fst_inr, add_zero, AlgEquiv.coe_toAlgHom,
      derivationMulEquivTangentKer_apply_fst, Bialgebra.CounitAlgebra.algebraMap_apply]
    exact Bialgebra.CounitAlgebra.algEquivSelf_apply R H B _
  · simp only [dualNumberPoint, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.dualNumberMap_snd, snd_add, snd_inl, snd_inr, zero_add, AlgEquiv.coe_toAlgHom,
      derivationMulEquivTangentKer_apply_snd, toAdd_ofAdd]

/-- The classical part of `1 + ε x` is the counit. -/
theorem fstHom_comp_dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (fstHom R B B).toLinearMap ∘ₗ x.dualNumberPoint.ofConv.toLinearMap =
      (1 : WithConv (H →ₗ[R] B)).ofConv := by
  ext a
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The infinitesimal part of `1 + ε x` is `x`. -/
theorem sndHom_comp_dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (sndHom B B).restrictScalars R ∘ₗ x.dualNumberPoint.ofConv.toLinearMap =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ x.toLinearMap := by
  ext a
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **Specializing `ε`.** An algebra homomorphism `χ : B[ε] →ₐ[R] C` carries the point `1 + ε x` to
the point `1 + s x` of `G(C)`, for `s = χ ε`: this is an identity in the convolution algebra of
linear maps `H → C`, where `x` is read in `C` through the restriction of `χ` to `B`. -/
theorem toConv_toLinearMap_mapValue_dualNumberPoint {C : Type*} [CommRing C] [Algebra R C]
    (χ : B[ε] →ₐ[R] C) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv (AlgHom.mapValue χ x.dualNumberPoint).ofConv.toLinearMap =
      1 + χ ε • ((χ.comp (inlAlgHom R B B)).comp
        (Bialgebra.CounitAlgebra.algEquivSelf R H B).toAlgHom).convPostcomp
          (toConv (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
  refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
  -- On the constants from `R`, `χ` is the structure map of `C`.
  have hinl (r : R) : χ (inl (algebraMap R B r)) = algebraMap R C r := by
    rw [← inlAlgHom_apply R B B, AlgHom.commutes, AlgHom.commutes]
  simpa [hinl, mul_comm, -Bialgebra.CounitAlgebra.algEquivSelf_apply] using
    AlgHom.apply_dualNumber χ (x.dualNumberPoint.ofConv h)

/-- The point `1 + ε 0` is the identity. -/
@[simp]
theorem dualNumberPoint_zero :
    dualNumberPoint (0 : Derivation R H (Bialgebra.CounitAlgebra R H B)) = 1 := by
  rw [dualNumberPoint, ofAdd_zero, map_one, OneMemClass.coe_one, map_one]

/-- **Tangent vectors add as dual-number points multiply**:
`1 + ε (x + y) = (1 + ε x) (1 + ε y)`. -/
@[simp]
theorem dualNumberPoint_add (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (x + y).dualNumberPoint = x.dualNumberPoint * y.dualNumberPoint := by
  simp only [dualNumberPoint, ofAdd_add, map_mul, Subgroup.coe_mul]

/-- Subtracting tangent vectors divides their dual-number points:
`1 + ε (x - y) = (1 + ε x) (1 + ε y)⁻¹`. -/
@[simp]
theorem dualNumberPoint_sub (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (x - y).dualNumberPoint = x.dualNumberPoint * y.dualNumberPoint⁻¹ :=
  eq_mul_inv_of_mul_eq (by rw [← dualNumberPoint_add, sub_add_cancel])

/-- A tangent vector is determined by its dual-number point. -/
theorem dualNumberPoint_injective :
    Function.Injective (dualNumberPoint (R := R) (H := H) (B := B)) := by
  intro x y h
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  have := congrArg (fun g : WithConv (H →ₐ[R] B[ε]) => (g.ofConv a).snd) h
  simpa [-Bialgebra.CounitAlgebra.algEquivSelf_apply] using this

/-- The point `1 + ε x` is the identity exactly when `x = 0`. -/
@[simp]
theorem dualNumberPoint_eq_one_iff {x : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    x.dualNumberPoint = 1 ↔ x = 0 :=
  dualNumberPoint_injective.eq_iff' dualNumberPoint_zero

/-- The dual-number point of a sum over a list is the product of the dual-number points. -/
theorem _root_.List.dualNumberPoint_sum
    (l : List (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    l.sum.dualNumberPoint = (l.map dualNumberPoint).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

/-- The classical part of `1 + ε x` is the identity point. -/
theorem mapValue_fstHom_dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue (fstHom R B B) x.dualNumberPoint = 1 := by
  refine ofConv_injective (AlgHom.ext fun a => ?_)
  simp [AlgHom.convOne_apply, -Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **`1 + ε x` is natural in the coefficient algebra**: applying `φ : B →ₐ[R] C` to both
coefficients of `1 + ε x` gives `1 + ε (φ ∘ x)`. -/
theorem mapValue_dualNumberMap_dualNumberPoint {C : Type*} [CommRing C] [Algebra R C]
    (φ : B →ₐ[R] C) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue φ.dualNumberMap x.dualNumberPoint = (mapValue φ x).dualNumberPoint := by
  refine ofConv_injective (AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_) <;>
    simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **The differential by dual-number points**: the homomorphism of groups given by a bialgebra
morphism `φ : H' →ₐc[R] H` carries the point `1 + ε x` to `1 + ε dφ(x)`, where `dφ(x) = x ∘ φ`
is the differential `TauCeti.derivationComp φ`. -/
theorem mapDomain_dualNumberPoint {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    (φ : H' →ₐc[R] H) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    BialgHom.mapDomain φ x.dualNumberPoint = (derivationComp φ x).dualNumberPoint := by
  refine ofConv_injective (AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_)
  · simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]
  · simp only [BialgHom.mapDomain_apply_apply, dualNumberPoint_apply, snd_add, snd_inl, snd_inr,
      zero_add, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom]

/-- **The adjoint action by dual-number points**: `g (1 + ε x) = (1 + ε Ad(g) x) g` for a point
`g` of `G(B)`, regarded as a point of `G(B[ε])`. -/
theorem _root_.WithConv.mapValue_inlAlgHom_mul_dualNumberPoint (g : WithConv (H →ₐ[R] B))
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue (inlAlgHom R B B) g * x.dualNumberPoint =
      (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x).dualNumberPoint *
        AlgHom.mapValue (inlAlgHom R B B) g := by
  have hg : AlgHom.mapValue (inlAlgHom R B B) g =
      AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H B).toAlgHom.dualNumberMap
        (dualNumberConstantPoint R H B
          ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)) := by
    rw [dualNumberConstantPoint_def, AlgHom.mapValue_mapValue, AlgHom.dualNumberMap_comp_inlAlgHom,
      ← AlgHom.mapValue_mapValue, ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
      MulEquiv.apply_symm_apply]
  rw [dualNumberPoint, dualNumberPoint, hg, ← map_mul, ← map_mul,
    dualNumberConstantPoint_mul_tangentPoint]

/-- **The points of `G(B[ε])` over the identity are the points `1 + ε x`** of tangent vectors. -/
theorem mem_ker_mapValue_fstHom_iff {g : WithConv (H →ₐ[R] B[ε])} :
    g ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker ↔ ∃ x, dualNumberPoint x = g := by
  refine ⟨fun hg => ?_, fun ⟨x, hx⟩ => hx ▸ mapValue_fstHom_dualNumberPoint x⟩
  have hfst (a : H) : (g.ofConv a).fst = algebraMap R B (Coalgebra.counit a) := by
    simpa [AlgHom.convOne_apply] using congrArg (fun f => f.ofConv a) (MonoidHom.mem_ker.mp hg)
  -- Move `g` to the dual numbers of the counit algebra, where the tangent kernel lives.
  set g' :=
    AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm.toAlgHom.dualNumberMap g
  have hg' : g' ∈ tangentKer R H B := by
    rw [mem_tangentKer_iff]
    ext a
    simp only [g', AlgHom.mapValue_apply, AlgHom.coe_comp, Function.comp_apply, fstHom_apply,
      AlgHom.dualNumberMap_fst, hfst, AlgHom.commutes, IsScalarTower.coe_toAlgHom',
      Bialgebra.CounitAlgebra.algebraMap_apply]
    exact (Bialgebra.CounitAlgebra.algebraMap_base R H B _).symm
  refine ⟨((derivationMulEquivTangentKer R H B).symm ⟨g', hg'⟩).toAdd, ?_⟩
  rw [dualNumberPoint, ofAdd_toAdd, MulEquiv.apply_symm_apply]
  refine ofConv_injective (AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_) <;>
    simp [g', -Bialgebra.CounitAlgebra.algEquivSelf_apply,
      -Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]

end Derivation

section DualNumberPointKer

open WithConv TrivSqZeroExt DualNumber

namespace TauCeti

variable (R H B : Type*) [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing B]
  [Algebra R B]

/-- **The tangent space at the identity as the points over the identity.** Sending a tangent
vector `x` to the point `1 + ε x` of `G(B[ε])` is an isomorphism from the additive group of
derivations at the identity onto the kernel of the reduction `G(B[ε]) → G(B)`. This is
`TauCeti.derivationMulEquivTangentKer` read through the identification of the counit algebra
with `B`. -/
noncomputable def derivationMulEquivKerMapValueFstHom :
    Multiplicative (Derivation R H (Bialgebra.CounitAlgebra R H B)) ≃*
      MonoidHom.ker (G := WithConv (H →ₐ[R] B[ε])) (AlgHom.mapValue (fstHom R B B)) :=
  MulEquiv.ofBijective
    ({ toFun x := ⟨x.toAdd.dualNumberPoint, x.toAdd.mapValue_fstHom_dualNumberPoint⟩
       map_one' := Subtype.ext Derivation.dualNumberPoint_zero
       map_mul' x y := Subtype.ext (Derivation.dualNumberPoint_add x.toAdd y.toAdd) } :
      Multiplicative (Derivation R H (Bialgebra.CounitAlgebra R H B)) →*
        MonoidHom.ker (G := WithConv (H →ₐ[R] B[ε])) (AlgHom.mapValue (fstHom R B B)))
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective <|
        Derivation.dualNumberPoint_injective (congrArg Subtype.val h),
      fun g ↦
        let ⟨x, hx⟩ := Derivation.mem_ker_mapValue_fstHom_iff.1 g.property
        ⟨.ofAdd x, Subtype.ext hx⟩⟩

variable {R H B}

/-- `derivationMulEquivKerMapValueFstHom` sends a tangent vector `x` to `1 + ε x`. -/
@[simp]
theorem coe_derivationMulEquivKerMapValueFstHom_apply
    (x : Multiplicative (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    (derivationMulEquivKerMapValueFstHom R H B x : WithConv (H →ₐ[R] B[ε])) =
      x.toAdd.dualNumberPoint :=
  (rfl)

/-- The tangent vector of a point `g` of `G(B[ε])` over the identity has `g` as its point
`1 + ε x`. -/
@[simp]
theorem dualNumberPoint_derivationMulEquivKerMapValueFstHom_symm_apply
    (g : MonoidHom.ker (G := WithConv (H →ₐ[R] B[ε])) (AlgHom.mapValue (fstHom R B B))) :
    ((derivationMulEquivKerMapValueFstHom R H B).symm g).toAdd.dualNumberPoint = g := by
  rw [← coe_derivationMulEquivKerMapValueFstHom_apply, MulEquiv.apply_symm_apply]

end TauCeti

end DualNumberPointKer

namespace Derivation

open TauCeti TrivSqZeroExt DualNumber

section DualNumberTangent

variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [CommSemiring B]
  [Algebra R B]

/-- The value of `A + ε C` at `a` is `A a + ε C a`. -/
private lemma algEquivSelf_inl_add_eps_smul_inl_apply
    (A C : Derivation R H (Bialgebra.CounitAlgebra R H B)) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]
        ((mapValue (inlAlgHom R B B) A + (ε : B[ε]) • mapValue (inlAlgHom R B B) C) a) =
      inl (Bialgebra.CounitAlgebra.algEquivSelf R H B (A a)) +
        inr (Bialgebra.CounitAlgebra.algEquivSelf R H B (C a)) := by
  rw [add_apply, map_add, algEquivSelf_derivation_smul_apply]
  ext <;> simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **Tangent vectors over the dual numbers.** A tangent vector of `G` with values in `B[ε]` is
`A + ε C` for unique tangent vectors `A` and `C` with values in `B`: its classical and its
first-order part. -/
noncomputable def dualNumberTangentEquiv :
    (Derivation R H (Bialgebra.CounitAlgebra R H B) ×
        Derivation R H (Bialgebra.CounitAlgebra R H B)) ≃ₗ[R]
      Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) :=
  LinearEquiv.ofLinearMap
    ((mapValue (inlAlgHom R B B)).coprod ((ε : B[ε]) • mapValue (inlAlgHom R B B)))
    ((mapValue (fstHom R B B)).prod (mapValueLinear ((sndHom B B).restrictScalars R)))
    (LinearMap.ext fun d => Derivation.ext fun a =>
      (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).injective <| by
        simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
          LinearMap.coprod_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [algEquivSelf_inl_add_eps_smul_inl_apply, ← mapValueLinear_toLinearMap,
          algEquivSelf_mapValueLinear_apply, algEquivSelf_mapValueLinear_apply]
        ext <;> simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply])
    (LinearMap.ext fun p => by
      simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
        LinearMap.coprod_apply, LinearMap.smul_apply, LinearMap.id_apply]
      refine Prod.ext (Derivation.ext fun a => ?_) (Derivation.ext fun a => ?_) <;>
        apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
      · rw [← mapValueLinear_toLinearMap, algEquivSelf_mapValueLinear_apply,
          algEquivSelf_inl_add_eps_smul_inl_apply]
        simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]
      · rw [algEquivSelf_mapValueLinear_apply, algEquivSelf_inl_add_eps_smul_inl_apply]
        simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply])

/-- The tangent vector `A + ε C` over `B[ε]` of a pair `(A, C)` of tangent vectors over `B`. -/
theorem dualNumberTangentEquiv_apply
    (p : Derivation R H (Bialgebra.CounitAlgebra R H B) ×
      Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    dualNumberTangentEquiv p =
      mapValue (inlAlgHom R B B) p.1 + (ε : B[ε]) • mapValue (inlAlgHom R B B) p.2 := by
  simp [dualNumberTangentEquiv]

/-- The tangent vector `A + ε 0` is the constant tangent vector `A`. -/
theorem dualNumberTangentEquiv_mk_zero (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    dualNumberTangentEquiv (A, 0) = mapValue (inlAlgHom R B B) A := by
  rw [dualNumberTangentEquiv_apply, map_zero, smul_zero, add_zero]

/-- A tangent vector over `B[ε]` splits into its classical and its first-order part. -/
@[simp]
theorem dualNumberTangentEquiv_symm_apply
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])) :
    dualNumberTangentEquiv.symm d =
      (mapValue (fstHom R B B) d, mapValueLinear ((sndHom B B).restrictScalars R) d) := by
  simp [dualNumberTangentEquiv]

/-- A tangent vector over `B[ε]` is the sum `A + ε C` of its classical part `A` and its
first-order part `C`. -/
@[simp]
theorem dualNumberTangentEquiv_mapValue_fstHom_mapValueLinear_sndHom
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])) :
    dualNumberTangentEquiv
        (mapValue (fstHom R B B) d, mapValueLinear ((sndHom B B).restrictScalars R) d) = d := by
  rw [← dualNumberTangentEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- The value of `A + ε C` at `a` is `A a + ε C a`.

This is not a `simp` lemma: `CounitAlgebra.algEquivSelf_apply` already rewrites its left-hand
side. -/
theorem algEquivSelf_dualNumberTangentEquiv_apply
    (p : Derivation R H (Bialgebra.CounitAlgebra R H B) ×
      Derivation R H (Bialgebra.CounitAlgebra R H B)) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B[ε] (dualNumberTangentEquiv p a) =
      inl (Bialgebra.CounitAlgebra.algEquivSelf R H B (p.1 a)) +
        inr (Bialgebra.CounitAlgebra.algEquivSelf R H B (p.2 a)) := by
  rw [dualNumberTangentEquiv_apply, algEquivSelf_inl_add_eps_smul_inl_apply]

/-- The classical part of `A + ε C` is `A`. -/
@[simp]
theorem mapValue_fstHom_dualNumberTangentEquiv
    (p : Derivation R H (Bialgebra.CounitAlgebra R H B) ×
      Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValue (fstHom R B B) (dualNumberTangentEquiv p) = p.1 := by
  simpa only [dualNumberTangentEquiv_symm_apply] using
    congrArg Prod.fst (dualNumberTangentEquiv.symm_apply_apply p)

/-- The first-order part of `A + ε C` is `C`. -/
@[simp]
theorem mapValueLinear_sndHom_dualNumberTangentEquiv
    (p : Derivation R H (Bialgebra.CounitAlgebra R H B) ×
      Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValueLinear ((sndHom B B).restrictScalars R) (dualNumberTangentEquiv p) = p.2 := by
  simpa only [dualNumberTangentEquiv_symm_apply] using
    congrArg Prod.snd (dualNumberTangentEquiv.symm_apply_apply p)

end DualNumberTangent

end Derivation
