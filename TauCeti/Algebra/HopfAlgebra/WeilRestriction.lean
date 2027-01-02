/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.RingTheory.TensorProduct.BaseChange.ScalarTower
public import TauCeti.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.WeilRestriction.Basic
public import TauCeti.RingTheory.WeilRestriction.Composition
import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Weil restriction of affine group schemes

Let `B` be a commutative `A`-algebra that is finitely generated and projective as an `A`-module,
and `H` a commutative Hopf `B`-algebra, the coordinate ring of an affine
group scheme `G` over `Spec B`. The Weil restriction `W = WeilRestriction A B H` represents the
functor `T ↦ (H →ₐ[B] B ⊗[A] T)` on `A`-algebras, that is, `T ↦ G(B ⊗[A] T)`. Each of these
point sets is a group under convolution, and post-composition is a group homomorphism, so `W` is
itself a commutative Hopf `A`-algebra, the coordinate ring of the Weil restriction `Res_{B/A} G`.
The comultiplication and counit only use the bialgebra structure of `H`, so the Weil restriction
of a commutative bialgebra (an affine monoid scheme) is a bialgebra (`instBialgebra`).

The Hopf structure is the unique one for which the universal bijection
`WeilRestriction.homEquiv : (W →ₐ[A] T) ≃ (H →ₐ[B] B ⊗[A] T)` is a group isomorphism for the
convolution products on both sides (`WeilRestriction.pointsMulEquiv`):

* the comultiplication `W → W ⊗[A] W` classifies the convolution product of the two points of
  `G(B ⊗[A] (W ⊗[A] W))` coming from the two factors;
* the counit `W → A` classifies the identity point of `G(B ⊗[A] A)`;
* the antipode `W → W` classifies the convolution inverse of the universal point.

Every Hopf axiom is an equality of algebra maps out of `W`, which is checked on points by
`WeilRestriction.hom_ext`, where it becomes a group law in `G(B ⊗[A] T)`. The isomorphism
`pointsMulEquiv` is natural in `T` (`WeilRestriction.pointsMulEquiv_naturality`). The same
transport shows that the Weil restriction of a commutative group is commutative.

The Weil restriction is functorial for homomorphisms of affine monoid and group schemes: a
bialgebra map `φ : H₁ →ₐc[B] H₂` induces the bialgebra map `WeilRestriction.mapBialgHom A B φ`,
which on points is precomposition with `φ`. For an affine monoid scheme `G = Spec H` over `Spec A`,
the diagonal `G → Res_{B/A} G_B`, sending a point `x ∈ G(T)` to its base change
`B ⊗[A] x ∈ G_B(B ⊗[A] T)`, is a homomorphism; its coordinate map is the bialgebra map
`WeilRestriction.diagonal A B H : WeilRestriction A B (B ⊗[A] H) →ₐc[A] H`. Dually, the
universal point `H → B ⊗[A] WeilRestriction A B H` is a bialgebra map over `B`
(`WeilRestriction.universalPointBialgHom`), the coordinate map of the homomorphism
`(Res_{B/A} G)_B → G`; corestricting a representation of `G` along it and restricting scalars to
`A` (`TauCeti.Comodule.restrictScalars`) gives the Weil restriction of the representation
(`TauCeti.Algebra.WeilRestriction.comodule`). In a tower
`A → B → C` of finite projective algebras, `WeilRestriction.compBialgEquiv` upgrades the algebra
composition equivalence to a bialgebra equivalence, and `WeilRestriction.pointsMulEquivOfBaseChange`
identifies `(Res_{B/A} G)(T)` with `G(S)` along any scalar-extension equivalence `T ⊗[A] B ≃ₐ[T] S`
compatible with `B → S`, compatibly with rational diagonals, morphisms, value maps, and towers.

Weil restriction is right adjoint to base change: homomorphisms `G' → Res_{B/A} G` over `Spec A`
correspond to homomorphisms `G'_B → G` over `Spec B` (`WeilRestriction.bialgHomEquiv`), and the
diagonal and the universal point are the unit and the counit. Weil restriction also commutes with
base change of `A`: for `B' = B ⊗[A] A'`, the algebra isomorphism
`WeilRestriction.baseChangeAlgEquiv` underlies an isomorphism of affine monoid schemes
`(Res_{B/A} G)_{A'} ≅ Res_{B'/A'} G_{B'}` (`WeilRestriction.baseChangeBialgEquiv`).

## Main declarations

* `TauCeti.Algebra.WeilRestriction.instBialgebra` and
  `TauCeti.Algebra.WeilRestriction.instHopfAlgebra`: the bialgebra and Hopf algebra structures on
  the Weil restriction of a commutative bialgebra or Hopf algebra.
* `TauCeti.Algebra.WeilRestriction.homEquiv_comp_comul`: the comultiplication classifies the
  convolution product of the points defined by the two tensor factors.
* `TauCeti.Algebra.WeilRestriction.homEquiv_counit` and
  `TauCeti.Algebra.WeilRestriction.homEquiv_comp_antipode`: the counit classifies the identity
  point, and the antipode inverts points.
* `TauCeti.Algebra.WeilRestriction.pointsMulEquiv` and
  `TauCeti.Algebra.WeilRestriction.basePointsMulEquiv`: the monoid (for Hopf algebras, group)
  isomorphisms `(Res_{B/A} G)(T) ≃* G(B ⊗[A] T)` and `(Res_{B/A} G)(A) ≃* G(B)`.
* `TauCeti.Algebra.WeilRestriction.instIsCocomm`: the Weil restriction of a cocommutative
  bialgebra is cocommutative.
* `TauCeti.Algebra.WeilRestriction.mapBialgHom` and
  `TauCeti.Algebra.WeilRestriction.pointsMulEquiv_mapDomain_mapBialgHom`: the bialgebra map of
  Weil restrictions induced by a bialgebra map, and its effect on points;
  `TauCeti.Algebra.WeilRestriction.mapBialgEquiv` is the version for isomorphisms.
* `TauCeti.Algebra.WeilRestriction.mapBialgHom_surjective`: the Weil restriction preserves closed
  immersions of affine group schemes.
* `TauCeti.Algebra.WeilRestriction.universalPointBialgHom`: the universal point
  `H → B ⊗[A] WeilRestriction A B H` as a bialgebra map over `B`, the coordinate map of the
  homomorphism `(Res_{B/A} G)_B → G`, which sends the base change `B ⊗[A] g` of a point
  `g ∈ (Res_{B/A} G)(T)` to `WeilRestriction.homEquiv A B H T g ∈ G(B ⊗[A] T)`.
* `TauCeti.Algebra.WeilRestriction.bialgHomEquiv`: bialgebra maps `WeilRestriction A B H →ₐc[A] D`
  correspond to bialgebra maps `H →ₐc[B] B ⊗[A] D`, the adjunction with base change.
* `TauCeti.Algebra.WeilRestriction.diagonal` and
  `TauCeti.Algebra.WeilRestriction.pointsMulEquiv_mapDomain_diagonal`: the diagonal
  `G → Res_{B/A} G_B`, which on points is base change `x ↦ B ⊗[A] x`.
* `TauCeti.Algebra.WeilRestriction.tensorPointsMulEquiv`: the isomorphism
  `(Res_{B/A} G_B)(T) ≃* G(T ⊗[A] B)` for an affine monoid or group `G` over `A`.
* `TauCeti.Algebra.WeilRestriction.compBialgEquiv`: the bialgebra equivalence
  `Res_{B/A} Res_{C/B} H ≃ₐc[A] Res_{C/A} H` in a tower of finite projective algebras.
* `TauCeti.Algebra.WeilRestriction.pointsMulEquivOfBaseChange`: the monoid (or group) isomorphism
  `(Res_{B/A} G)(T) ≃* G(S)` induced by a scalar-extension equivalence `T ⊗[A] B ≃ₐ[T] S`, with
  diagonal, morphism, value-map, and tower compatibilities.
* `TauCeti.Algebra.WeilRestriction.baseChangeBialgEquiv`: the bialgebra equivalence
  `A' ⊗[A] Res_{B/A} H ≃ₐc[A'] Res_{B'/A'} (B' ⊗[B] H)` for `B' = B ⊗[A] A'`, with its effect on
  points `WeilRestriction.pointsMulEquiv_mapDomain_baseChangeBialgEquiv` and its naturality
  `WeilRestriction.baseChangeBialgEquiv_naturality`.
* `TauCeti.Algebra.WeilRestriction.evalPoints`: the homomorphism `(Res_{B/A} G)(T) →* G(S)` induced
  by any homomorphism `T → S` over `A` to a `B`-algebra, natural in `T`, in `S` and in `G`, and
  compatible with extension of coefficients
  (`WeilRestriction.evalPoints_congrInsertBaseChangeLeft_mapValue_includeRight`).

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open Bialgebra WithConv
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section SingleExtension

variable {A B H : Type*} [CommRing A] [CommRing B] [CommRing H] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

section Bialgebra

variable [Bialgebra B H]

section Structure

variable (A B H)

/-- The comultiplication of the Weil restriction, classifying the convolution product of the
points of `H` defined by the two tensor factors of `W ⊗[A] W`. -/
noncomputable def comul :
    WeilRestriction A B H →ₐ[A] WeilRestriction A B H ⊗[A] WeilRestriction A B H :=
  (homEquiv A B H _).symm <| ofConv <|
    toConv (homEquiv A B H _ Algebra.TensorProduct.includeLeft) *
      toConv (homEquiv A B H _ Algebra.TensorProduct.includeRight)

/-- The counit of the Weil restriction, classifying the identity point of `H` with values in
`B ⊗[A] A`. -/
noncomputable def counit : WeilRestriction A B H →ₐ[A] A :=
  (homEquiv A B H A).symm (1 : WithConv (H →ₐ[B] B ⊗[A] A)).ofConv

variable {A B H} {T : Type*} [CommRing T] [Algebra A T]

/-- The comultiplication classifies the convolution product of the points defined by the two
tensor factors of `W ⊗[A] W`. -/
theorem homEquiv_comul :
    homEquiv A B H _ (comul A B H) =
      ofConv (toConv (homEquiv A B H _ Algebra.TensorProduct.includeLeft) *
        toConv (homEquiv A B H _ Algebra.TensorProduct.includeRight)) := by
  rw [comul, Equiv.apply_symm_apply]

/-- Post-composing the comultiplication with `f : W ⊗[A] W → T` gives the convolution product of
the points classified by the restrictions of `f` to the two tensor factors. -/
theorem homEquiv_comp_comul (f : WeilRestriction A B H ⊗[A] WeilRestriction A B H →ₐ[A] T) :
    homEquiv A B H T (f.comp (comul A B H)) =
      ofConv (toConv (homEquiv A B H T (f.comp Algebra.TensorProduct.includeLeft)) *
        toConv (homEquiv A B H T (f.comp Algebra.TensorProduct.includeRight))) := by
  rw [homEquiv_comp, comul, Equiv.apply_symm_apply, AlgHom.comp_convMul_distrib,
    ← homEquiv_comp, ← homEquiv_comp]

/-- The counit classifies the identity point. -/
theorem homEquiv_counit :
    homEquiv A B H A (counit A B H) = (1 : WithConv (H →ₐ[B] B ⊗[A] A)).ofConv := by
  rw [counit, Equiv.apply_symm_apply]

/-- Post-composing the counit with the structure map `A → T` classifies the identity point. -/
theorem homEquiv_ofId_comp_counit :
    homEquiv A B H T ((Algebra.ofId A T).comp (counit A B H)) =
      (1 : WithConv (H →ₐ[B] B ⊗[A] T)).ofConv := by
  rw [homEquiv_comp, homEquiv_counit, AlgHom.convOne_def, ofConv_toConv, AlgHom.convOne_def,
    ofConv_toConv, ← AlgHom.comp_assoc]
  congr 1
  exact Subsingleton.elim _ _

/-- Post-composing the comultiplication with `lift f g` gives the convolution product of the
points classified by `f` and `g`. -/
theorem homEquiv_lift_comp_comul (f g : WeilRestriction A B H →ₐ[A] T)
    (hfg : ∀ x y, Commute (f x) (g y)) :
    homEquiv A B H T ((Algebra.TensorProduct.lift f g hfg).comp (comul A B H)) =
      ofConv (toConv (homEquiv A B H T f) * toConv (homEquiv A B H T g)) := by
  rw [homEquiv_comp_comul, Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight']

variable (A B H)

/-- Coassociativity of the comultiplication of the Weil restriction. -/
theorem assoc_comp_map_comul_comp_comul :
    (Algebra.TensorProduct.assoc A A A (WeilRestriction A B H) (WeilRestriction A B H)
        (WeilRestriction A B H)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comul A B H) (.id A _)).comp (comul A B H)) =
      (Algebra.TensorProduct.map (.id A _) (comul A B H)).comp (comul A B H) := by
  -- both sides classify the threefold product of the points defined by the tensor factors
  refine (homEquiv A B H _).injective ?_
  -- expand the outer comultiplications, restrict the tensor maps to the factors, then expand the
  -- inner comultiplications
  simp only [← AlgHom.comp_assoc, homEquiv_comp_comul]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
  simp only [← AlgHom.comp_assoc, homEquiv_comp_comul,
    Algebra.TensorProduct.assoc_comp_includeLeft_comp_includeLeft,
    Algebra.TensorProduct.assoc_comp_includeLeft_comp_includeRight,
    Algebra.TensorProduct.assoc_comp_includeRight, toConv_ofConv, mul_assoc]

/-- The counit of the Weil restriction is a left counit for its comultiplication. -/
theorem map_counit_comp_comul :
    (Algebra.TensorProduct.map (counit A B H) (.id A _)).comp (comul A B H) =
      (Algebra.TensorProduct.lid A (WeilRestriction A B H)).symm.toAlgHom := by
  refine (homEquiv A B H _).injective ?_
  have h : (Algebra.TensorProduct.includeLeft : A →ₐ[A] A ⊗[A] WeilRestriction A B H) =
      Algebra.ofId _ _ := Subsingleton.elim _ _
  rw [homEquiv_comp_comul, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id, h, homEquiv_ofId_comp_counit,
    toConv_ofConv, one_mul, ofConv_toConv]
  exact congrArg _ (AlgHom.ext fun _ ↦ rfl)

/-- The counit of the Weil restriction is a right counit for its comultiplication. -/
theorem map_id_counit_comp_comul :
    (Algebra.TensorProduct.map (.id A _) (counit A B H)).comp (comul A B H) =
      (Algebra.TensorProduct.rid A A (WeilRestriction A B H)).symm.toAlgHom := by
  refine (homEquiv A B H _).injective ?_
  have h : (Algebra.TensorProduct.includeRight : A →ₐ[A] WeilRestriction A B H ⊗[A] A) =
      Algebra.ofId _ _ := Subsingleton.elim _ _
  rw [homEquiv_comp_comul, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id, h, homEquiv_ofId_comp_counit,
    toConv_ofConv, mul_one, ofConv_toConv]
  exact congrArg _ (AlgHom.ext fun _ ↦ rfl)

end Structure

/-- The Weil restriction of a commutative bialgebra is a bialgebra, whose comultiplication and
counit classify the convolution product and the identity of points. -/
noncomputable instance instBialgebra : Bialgebra A (WeilRestriction A B H) :=
  .ofAlgHom (comul A B H) (counit A B H) (assoc_comp_map_comul_comp_comul A B H)
    (map_counit_comp_comul A B H) (map_id_counit_comp_comul A B H)

/-- The comultiplication of the Weil restriction as an algebra map is `WeilRestriction.comul`. -/
theorem comulAlgHom_eq : comulAlgHom A (WeilRestriction A B H) = comul A B H := (rfl)

/-- The counit of the Weil restriction as an algebra map is `WeilRestriction.counit`. -/
theorem counitAlgHom_eq : counitAlgHom A (WeilRestriction A B H) = counit A B H := (rfl)

section Points

variable (A B H) (T : Type*) [CommRing T] [Algebra A T]

/-- **Points of the Weil restriction.** For every `A`-algebra `T`, the universal bijection
`WeilRestriction.homEquiv` is a monoid isomorphism `(Res_{B/A} G)(T) ≃* G(B ⊗[A] T)` for the
convolution products; it is a group isomorphism when `H` is a Hopf algebra. -/
noncomputable def pointsMulEquiv :
    WithConv (WeilRestriction A B H →ₐ[A] T) ≃* WithConv (H →ₐ[B] B ⊗[A] T) where
  toFun f := toConv (homEquiv A B H T f.ofConv)
  invFun g := toConv ((homEquiv A B H T).symm g.ofConv)
  left_inv f := by simp only [Equiv.symm_apply_apply, toConv_ofConv]
  right_inv g := by simp only [Equiv.apply_symm_apply, toConv_ofConv]
  map_mul' f g := by
    rw [AlgHom.convMul_def, ofConv_toConv, ← AlgHom.comp_assoc,
      Algebra.TensorProduct.lmul'_comp_map, comulAlgHom_eq, homEquiv_lift_comp_comul,
      toConv_ofConv]

variable {A B H T}

/-- The point of `H` attached to a point of the Weil restriction is the one classified by
`WeilRestriction.homEquiv`. -/
@[simp]
theorem pointsMulEquiv_apply (f : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    (pointsMulEquiv A B H T f).ofConv = homEquiv A B H T f.ofConv := (rfl)

/-- The point of the Weil restriction attached to a point of `H` is the one classified by the
inverse of `WeilRestriction.homEquiv`. -/
@[simp]
theorem pointsMulEquiv_symm_apply (g : WithConv (H →ₐ[B] B ⊗[A] T)) :
    ((pointsMulEquiv A B H T).symm g).ofConv = (homEquiv A B H T).symm g.ofConv := (rfl)

/-- Naturality of `WeilRestriction.pointsMulEquiv` in the `A`-algebra `T`: post-composing with
`h : T →ₐ[A] T'` corresponds to post-composing with `B ⊗[A] h`. -/
theorem pointsMulEquiv_naturality {T' : Type*} [CommRing T'] [Algebra A T'] (h : T →ₐ[A] T')
    (f : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    pointsMulEquiv A B H T' (toConv (h.comp f.ofConv)) =
      toConv ((Algebra.TensorProduct.lTensor (S := B) B h).comp
        (pointsMulEquiv A B H T f).ofConv) :=
  WithConv.ofConv_injective <| by
    rw [pointsMulEquiv_apply, ofConv_toConv, ofConv_toConv, homEquiv_comp, pointsMulEquiv_apply]

/-- Evaluating `WeilRestriction.pointsMulEquiv` on `AlgHom.mapValue p x` applies `B ⊗[A] p`
pointwise to the values of `pointsMulEquiv A B H T x`. -/
theorem pointsMulEquiv_mapValue_apply {T' : Type*} [CommRing T'] [Algebra A T'] (p : T →ₐ[A] T')
    (x : WithConv (WeilRestriction A B H →ₐ[A] T)) (h : H) :
    (pointsMulEquiv A B H T' (AlgHom.mapValue p x)).ofConv h =
      Algebra.TensorProduct.lTensor (S := B) B p ((pointsMulEquiv A B H T x).ofConv h) := by
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] using
    DFunLike.congr_fun (congrArg WithConv.ofConv (pointsMulEquiv_naturality p x)) h

end Points

variable (A B H) in
/-- **Rational points of the Weil restriction.** Points of `WeilRestriction A B H` with values in
the base ring `A` form a monoid (group for Hopf algebras) isomorphic to the `B`-points of `H`,
through `WeilRestriction.pointsMulEquiv` and the right tensor unitor `B ⊗[A] A ≃ₐ[B] B`. -/
noncomputable def basePointsMulEquiv :
    WithConv (WeilRestriction A B H →ₐ[A] A) ≃* WithConv (H →ₐ[B] B) :=
  (pointsMulEquiv A B H A).trans (Algebra.TensorProduct.rid A B B).mapValueMulEquiv

/-- Evaluating `WeilRestriction.basePointsMulEquiv` applies `WeilRestriction.pointsMulEquiv`
followed by the right tensor unitor. -/
@[simp]
theorem basePointsMulEquiv_apply (f : WithConv (WeilRestriction A B H →ₐ[A] A)) (h : H) :
    (basePointsMulEquiv A B H f).ofConv h =
      Algebra.TensorProduct.rid A B B ((pointsMulEquiv A B H A f).ofConv h) := by
  simp [basePointsMulEquiv]

/-- Applying `WeilRestriction.pointsMulEquiv` to the inverse of `basePointsMulEquiv` post-composes
with the inverse right tensor unitor. -/
@[simp]
theorem pointsMulEquiv_basePointsMulEquiv_symm (g : WithConv (H →ₐ[B] B)) :
    pointsMulEquiv A B H A ((basePointsMulEquiv A B H).symm g) =
      AlgHom.mapValue (Algebra.TensorProduct.rid A B B).symm.toAlgHom g := by
  simp [basePointsMulEquiv]

/-- **The Weil restriction of a commutative affine monoid scheme is commutative.** If `H` is
cocommutative, then so is its Weil restriction: the points of `Res_{B/A} G` over `T` are the
points of `G` over `B ⊗[A] T`, which commute. -/
instance instIsCocomm [Coalgebra.IsCocomm B H] : Coalgebra.IsCocomm A (WeilRestriction A B H) := by
  rw [← HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm]
  let e := pointsMulEquiv A B H (WeilRestriction A B H ⊗[A] WeilRestriction A B H)
  simpa using (Commute.all (e (toConv Algebra.TensorProduct.includeLeft))
    (e (toConv Algebra.TensorProduct.includeRight))).map e.symm

section Map

variable {H₁ H₂ H₃ : Type*} [CommRing H₁] [CommRing H₂] [CommRing H₃]
  [Bialgebra B H₁] [Bialgebra B H₂] [Bialgebra B H₃]

variable (A B) in
/-- **Functoriality of the Weil restriction of affine group schemes.** A bialgebra map
`φ : H₁ →ₐc[B] H₂`, that is, a homomorphism `Spec H₂ → Spec H₁` of affine monoid (for Hopf
algebras, group) schemes over `Spec B`, induces a bialgebra map of Weil restrictions, with
underlying algebra map `WeilRestriction.map A B φ`. On points it is precomposition with `φ`, see
`WeilRestriction.pointsMulEquiv_mapDomain_mapBialgHom`. -/
noncomputable def mapBialgHom (φ : H₁ →ₐc[B] H₂) :
    WeilRestriction A B H₁ →ₐc[A] WeilRestriction A B H₂ :=
  .ofAlgHom (map A B (φ : H₁ →ₐ[B] H₂))
    ((homEquiv A B H₁ A).injective <| by
      -- both counits classify the identity point, and precomposing the identity point of `H₂`
      -- with the bialgebra map `φ` gives the identity point of `H₁`
      simp only [counitAlgHom_eq, homEquiv_comp_map, homEquiv_counit, AlgHom.convOne_def,
        ofConv_toConv, AlgHom.comp_assoc, BialgHom.counitAlgHom_comp])
    ((homEquiv A B H₁ _).injective <| by
      -- both sides classify convolution products of the points defined by the two tensor
      -- factors: on the left that of `H₂`, precomposed with `φ`; on the right that of `H₁`, of
      -- the factor points precomposed with `φ`
      simp only [comulAlgHom_eq, homEquiv_comp_comul, homEquiv_comp_map,
        Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight]
      -- precomposition with the bialgebra map `φ` distributes over the convolution product
      simp only [homEquiv_comul, AlgHom.convMul_comp_bialgHom_distrib])

/-- The algebra map underlying `WeilRestriction.mapBialgHom φ` is `WeilRestriction.map φ`. -/
@[simp]
theorem mapBialgHom_toAlgHom (φ : H₁ →ₐc[B] H₂) :
    (mapBialgHom A B φ : WeilRestriction A B H₁ →ₐ[A] WeilRestriction A B H₂) =
      map A B (φ : H₁ →ₐ[B] H₂) := (rfl)

/-- `WeilRestriction.mapBialgHom φ` agrees pointwise with `WeilRestriction.map φ`. -/
@[simp]
theorem mapBialgHom_apply (φ : H₁ →ₐc[B] H₂) (x : WeilRestriction A B H₁) :
    mapBialgHom A B φ x = map A B (φ : H₁ →ₐ[B] H₂) x := (rfl)

/-- **The Weil restriction of affine group schemes preserves closed immersions**: if `φ` is
surjective, then so is `WeilRestriction.mapBialgHom φ`. -/
theorem mapBialgHom_surjective {φ : H₁ →ₐc[B] H₂} (hφ : Function.Surjective φ) :
    Function.Surjective (mapBialgHom A B φ) :=
  map_surjective (φ := (φ : H₁ →ₐ[B] H₂)) hφ

/-- The identity bialgebra map induces the identity of the Weil restriction. -/
@[simp]
theorem mapBialgHom_id : mapBialgHom A B (BialgHom.id B H₁) = BialgHom.id A _ :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [mapBialgHom_toAlgHom, BialgHom.id_toAlgHom, BialgHom.id_toAlgHom, map_id]

/-- `WeilRestriction.mapBialgHom` respects composition. -/
theorem mapBialgHom_comp (ψ : H₂ →ₐc[B] H₃) (φ : H₁ →ₐc[B] H₂) :
    mapBialgHom A B (ψ.comp φ) = (mapBialgHom A B ψ).comp (mapBialgHom A B φ) :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [mapBialgHom_toAlgHom, BialgHom.comp_toAlgHom, BialgHom.comp_toAlgHom,
      mapBialgHom_toAlgHom, mapBialgHom_toAlgHom, map_comp]

variable (A B) in
/-- An isomorphism `H₁ ≃ₐc[B] H₂` of bialgebras induces an isomorphism of the Weil restrictions,
given in both directions by `WeilRestriction.mapBialgHom`. -/
noncomputable def mapBialgEquiv (e : H₁ ≃ₐc[B] H₂) :
    WeilRestriction A B H₁ ≃ₐc[A] WeilRestriction A B H₂ :=
  .ofBialgHom (mapBialgHom A B e.toBialgHom) (mapBialgHom A B e.symm.toBialgHom)
    (by rw [← mapBialgHom_comp, BialgEquiv.comp_symm, mapBialgHom_id])
    (by rw [← mapBialgHom_comp, BialgEquiv.symm_comp, mapBialgHom_id])

/-- The bialgebra map underlying `WeilRestriction.mapBialgEquiv A B e` is the one induced by
`e`. -/
@[simp]
theorem mapBialgEquiv_toBialgHom (e : H₁ ≃ₐc[B] H₂) :
    (mapBialgEquiv A B e).toBialgHom = mapBialgHom A B e.toBialgHom := (rfl)

/-- `WeilRestriction.mapBialgEquiv A B e` agrees pointwise with `WeilRestriction.map A B e`. -/
@[simp]
theorem mapBialgEquiv_apply (e : H₁ ≃ₐc[B] H₂) (x : WeilRestriction A B H₁) :
    mapBialgEquiv A B e x = map A B (e.toBialgHom : H₁ →ₐ[B] H₂) x := (rfl)

/-- The inverse of `WeilRestriction.mapBialgEquiv A B e` is induced by the inverse of `e`. -/
@[simp]
theorem mapBialgEquiv_symm (e : H₁ ≃ₐc[B] H₂) :
    (mapBialgEquiv A B e).symm = mapBialgEquiv A B e.symm := (rfl)

/-- **`WeilRestriction.mapBialgHom` on points.** Under `WeilRestriction.pointsMulEquiv`,
precomposition with `WeilRestriction.mapBialgHom φ` on the points of the Weil restrictions over
`T` is precomposition with `φ` on the points of `H₂` and `H₁` over `B ⊗[A] T`. -/
theorem pointsMulEquiv_mapDomain_mapBialgHom (T : Type*) [CommRing T] [Algebra A T]
    (φ : H₁ →ₐc[B] H₂) (f : WithConv (WeilRestriction A B H₂ →ₐ[A] T)) :
    pointsMulEquiv A B H₁ T (BialgHom.mapDomain (mapBialgHom A B φ) f) =
      BialgHom.mapDomain φ (pointsMulEquiv A B H₂ T f) :=
  WithConv.ofConv_injective <| by
    rw [BialgHom.mapDomain_apply, pointsMulEquiv_apply, ofConv_toConv, mapBialgHom_toAlgHom,
      homEquiv_comp_map, BialgHom.mapDomain_apply, ofConv_toConv, pointsMulEquiv_apply]

end Map

section UniversalPoint

variable (A B H) in
/-- The universal point `H → B ⊗[A] WeilRestriction A B H` preserves counits: it classifies the
identity point of `Res_{B/A} G`, whose composite with the counit is the identity point of `G`. -/
private theorem counitAlgHom_comp_universalPoint :
    (Bialgebra.counitAlgHom B (B ⊗[A] WeilRestriction A B H)).comp (universalPoint A B H) =
      Bialgebra.counitAlgHom B H := by
  ext h
  -- `TauCeti.Coalgebra.baseChange_counit_eq_rid`, read through the algebra-map forms of the
  -- counit, `rid` and `lTensor`, whose underlying functions are the linear-map forms
  have hε : Bialgebra.counitAlgHom B (B ⊗[A] WeilRestriction A B H) (universalPoint A B H h) =
      Algebra.TensorProduct.rid A B B (Algebra.TensorProduct.lTensor (S := B) B
        (Bialgebra.counitAlgHom A (WeilRestriction A B H)) (universalPoint A B H h)) :=
    TauCeti.Coalgebra.baseChange_counit_eq_rid B _
  rw [AlgHom.comp_apply, hε, counitAlgHom_eq,
    ← AlgHom.comp_apply (Algebra.TensorProduct.lTensor B _),
    ← homEquiv_apply, homEquiv_counit, AlgHom.convOne_def, ofConv_toConv]
  simp

variable (A B H) in
/-- The universal point `H → B ⊗[A] WeilRestriction A B H` preserves comultiplication: after
distributing `B ⊗[A] (W ⊗[A] W) ≃ (B ⊗[A] W) ⊗[B] (B ⊗[A] W)`, both sides classify the convolution
product of the points of `H` defined by the two tensor factors of `W ⊗[A] W`. -/
private theorem map_universalPoint_comp_comulAlgHom :
    (Algebra.TensorProduct.map (universalPoint A B H) (universalPoint A B H)).comp
        (Bialgebra.comulAlgHom B H) =
      (Bialgebra.comulAlgHom B (B ⊗[A] WeilRestriction A B H)).comp (universalPoint A B H) := by
  let e := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv A B (WeilRestriction A B H)
    (WeilRestriction A B H)
  -- `e` sends the base changes of the two tensor inclusions of `W ⊗[A] W` to the two tensor
  -- inclusions over `B`, so `e⁻¹ ∘ (u ⊗ u)` multiplies the base changes of the two tensor-factor
  -- points
  have key (y : H ⊗[B] H) :
      e.symm (Algebra.TensorProduct.map (universalPoint A B H) (universalPoint A B H) y) =
        Algebra.TensorProduct.lmul' B (Algebra.TensorProduct.map
          (homEquiv A B H _ Algebra.TensorProduct.includeLeft)
          (homEquiv A B H _ Algebra.TensorProduct.includeRight) y) := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [e.symm_apply_eq]
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul, homEquiv_apply, AlgHom.comp_apply, e,
        ← DFunLike.congr_fun
          (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_comp_includeLeft A B _ _),
        ← DFunLike.congr_fun
          (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_comp_includeRight A B _ _),
        AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hl : (Algebra.TensorProduct.lTensor (S := B) B (comul A B H)).restrictScalars A =
      Algebra.TensorProduct.map (AlgHom.id A B) (comul A B H) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by simp
  -- after `e⁻¹`, the right side is `(B ⊗ comul) ∘ u`, which classifies `comul`, the convolution
  -- product of the two tensor-factor points
  ext h
  apply e.symm.injective
  rw [AlgHom.comp_apply, AlgHom.comp_apply, TensorProduct.comulAlgHom_baseChange,
    ← TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_toLinearEquiv,
    AlgEquiv.coe_toLinearEquiv, comulAlgHom_eq, AlgEquiv.symm_apply_apply, key, ← hl,
    AlgHom.coe_restrictScalars',
    ← AlgHom.comp_apply (Algebra.TensorProduct.lTensor B (comul A B H)), ← homEquiv_apply,
    homEquiv_comul, AlgHom.convMul_def]
  simp only [AlgHom.comp_apply]

variable (A B H) in
/-- **The universal point is a bialgebra map.** The universal point
`u : H → B ⊗[A] WeilRestriction A B H`, the coordinate map of the counit `(Res_{B/A} G)_B → G` of
the adjunction between base change and Weil restriction, preserves comultiplication and counit,
so `(Res_{B/A} G)_B → G` is a homomorphism of affine monoid (for Hopf algebras, group) schemes
over `Spec B`. -/
noncomputable def universalPointBialgHom : H →ₐc[B] B ⊗[A] WeilRestriction A B H :=
  .ofAlgHom (universalPoint A B H) (counitAlgHom_comp_universalPoint A B H)
    (map_universalPoint_comp_comulAlgHom A B H)

/-- The algebra map underlying `WeilRestriction.universalPointBialgHom` is the universal point. -/
@[simp]
theorem universalPointBialgHom_toAlgHom :
    (universalPointBialgHom A B H : H →ₐ[B] B ⊗[A] WeilRestriction A B H) =
      universalPoint A B H :=
  (rfl)

/-- The linear map underlying `WeilRestriction.universalPointBialgHom` is the universal point. -/
theorem universalPointBialgHom_toLinearMap :
    (universalPointBialgHom A B H).toCoalgHom.toLinearMap = (universalPoint A B H).toLinearMap :=
  (rfl)

/-- `WeilRestriction.universalPointBialgHom` agrees pointwise with the universal point. -/
@[simp]
theorem universalPointBialgHom_apply (h : H) :
    universalPointBialgHom A B H h = universalPoint A B H h :=
  (rfl)

end UniversalPoint

section Adjunction

variable {D : Type*} [CommRing D] [Bialgebra A D] {T : Type*} [CommRing T] [Algebra A T]

-- The point of `H` classified by `x ∘ f`, where `f : WeilRestriction A B H → D` classifies the
-- bialgebra map `φ`, is the composite of `φ` with the base change `B ⊗[A] x`.
private theorem homEquiv_comp_symm_bialgHom (φ : H →ₐc[B] B ⊗[A] D) (x : WithConv (D →ₐ[A] T)) :
    homEquiv A B H T (x.ofConv.comp ((homEquiv A B H D).symm φ)) =
      (BialgHom.mapDomain φ (TauCeti.AlgHom.pointsLTensor B x)).ofConv := by
  rw [homEquiv_comp, Equiv.apply_symm_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    TauCeti.AlgHom.ofConv_pointsLTensor]

private theorem toAlgHom_map_comp_universalPointBialgHom (f : WeilRestriction A B H →ₐc[A] D) :
    (((Bialgebra.TensorProduct.map (.id B B) f).comp (universalPointBialgHom A B H) :
      H →ₐc[B] B ⊗[A] D) : H →ₐ[B] B ⊗[A] D) = homEquiv A B H D f := by
  rw [homEquiv_apply, BialgHom.comp_toAlgHom, Bialgebra.TensorProduct.map_toAlgHom,
    universalPointBialgHom_toAlgHom, BialgHom.id_toAlgHom]

variable (A B H D) in
/-- **Weil restriction is right adjoint to base change, for affine monoid and group schemes.** For
an affine monoid (or group) scheme `G' = Spec D` over `Spec A`, homomorphisms `G' → Res_{B/A} G`
over `Spec A` correspond to homomorphisms `G'_B → G` over `Spec B`. In coordinates, a bialgebra map
`f : WeilRestriction A B H → D` corresponds to the composite of the universal point with
`B ⊗[A] f`. On the underlying algebra maps this is `WeilRestriction.homEquiv`, see
`WeilRestriction.bialgHomEquiv_toAlgHom`. -/
noncomputable def bialgHomEquiv :
    (WeilRestriction A B H →ₐc[A] D) ≃ (H →ₐc[B] B ⊗[A] D) where
  toFun f := (Bialgebra.TensorProduct.map (.id B B) f).comp (universalPointBialgHom A B H)
  invFun φ := .ofAlgHom ((homEquiv A B H D).symm φ)
    ((homEquiv A B H A).injective <| by
      -- both sides classify the identity point of `H`
      rw [← TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom, homEquiv_comp_symm_bialgHom, map_one,
        map_one, counitAlgHom_eq, homEquiv_counit])
    ((homEquiv A B H _).injective <| by
      -- both sides classify the product of the points of `H` obtained by composing `φ` with the
      -- base changes of the two tensor-factor points of `D`
      have h := homEquiv_comp_symm_bialgHom φ (toConv (comulAlgHom A D))
      rw [TauCeti.Bialgebra.comulPoint_eq_include_mul, map_mul, map_mul,
        ← TauCeti.Bialgebra.comulPoint_eq_include_mul, ofConv_toConv] at h
      rw [comulAlgHom_eq, homEquiv_comp_comul, Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight, h]
      simp only [homEquiv_comp, Equiv.apply_symm_apply, BialgHom.mapDomain_apply,
        TauCeti.AlgHom.ofConv_pointsLTensor])
  left_inv f := BialgHom.coe_toAlgHom_injective <|
    (homEquiv A B H D).symm_apply_eq.mpr (toAlgHom_map_comp_universalPointBialgHom f)
  right_inv φ := BialgHom.coe_toAlgHom_injective <|
    (toAlgHom_map_comp_universalPointBialgHom _).trans ((homEquiv A B H D).apply_symm_apply _)

/-- The algebra map underlying `WeilRestriction.bialgHomEquiv A B H D f` is the point of `H`
classified by `f`. -/
@[simp]
theorem bialgHomEquiv_toAlgHom (f : WeilRestriction A B H →ₐc[A] D) :
    (bialgHomEquiv A B H D f : H →ₐ[B] B ⊗[A] D) = homEquiv A B H D f :=
  toAlgHom_map_comp_universalPointBialgHom f

/-- The algebra map underlying `(WeilRestriction.bialgHomEquiv A B H D).symm φ` is the one
classifying `φ`. -/
@[simp]
theorem bialgHomEquiv_symm_toAlgHom (φ : H →ₐc[B] B ⊗[A] D) :
    ((bialgHomEquiv A B H D).symm φ : WeilRestriction A B H →ₐ[A] D) =
      (homEquiv A B H D).symm φ :=
  (rfl)

/-- A bialgebra map `f : WeilRestriction A B H → D` corresponds to the composite of the universal
point with `B ⊗[A] f`. -/
theorem bialgHomEquiv_apply (f : WeilRestriction A B H →ₐc[A] D) :
    bialgHomEquiv A B H D f =
      (Bialgebra.TensorProduct.map (.id B B) f).comp (universalPointBialgHom A B H) :=
  (rfl)

/-- The universal point is the counit of the adjunction `WeilRestriction.bialgHomEquiv`: it
corresponds to the identity of `WeilRestriction A B H`. -/
@[simp]
theorem bialgHomEquiv_id :
    bialgHomEquiv A B H (WeilRestriction A B H) (.id A _) = universalPointBialgHom A B H :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [bialgHomEquiv_toAlgHom, BialgHom.id_toAlgHom, universalPointBialgHom_toAlgHom,
      homEquiv_apply, Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_id, AlgHom.id_comp]

/-- The adjunction `WeilRestriction.bialgHomEquiv` is natural in `D`: post-composing with
`g : D → D'` corresponds to post-composing with `B ⊗[A] g`. -/
theorem bialgHomEquiv_comp {D' : Type*} [CommRing D'] [Bialgebra A D'] (g : D →ₐc[A] D')
    (f : WeilRestriction A B H →ₐc[A] D) :
    bialgHomEquiv A B H D' (g.comp f) =
      (Bialgebra.TensorProduct.map (.id B B) g).comp (bialgHomEquiv A B H D f) :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [bialgHomEquiv_toAlgHom, BialgHom.comp_toAlgHom, homEquiv_comp, BialgHom.comp_toAlgHom,
      Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom, bialgHomEquiv_toAlgHom]

/-- The adjunction `WeilRestriction.bialgHomEquiv` is natural in `H`: pre-composing with
`WeilRestriction.mapBialgHom ψ` corresponds to pre-composing with `ψ : H' → H`. -/
theorem bialgHomEquiv_comp_mapBialgHom {H' : Type*} [CommRing H'] [Bialgebra B H']
    (ψ : H' →ₐc[B] H) (f : WeilRestriction A B H →ₐc[A] D) :
    bialgHomEquiv A B H' D (f.comp (mapBialgHom A B ψ)) = (bialgHomEquiv A B H D f).comp ψ :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [bialgHomEquiv_toAlgHom, BialgHom.comp_toAlgHom, mapBialgHom_toAlgHom, homEquiv_comp_map,
      BialgHom.comp_toAlgHom, bialgHomEquiv_toAlgHom]

/-- **The adjunction on points.** Let `φ` be the coordinate map of a homomorphism `G'_B → G`. The
corresponding homomorphism `G' → Res_{B/A} G` sends a point `x ∈ G'(T)` to the image of its base
change `B ⊗[A] x ∈ G'_B(B ⊗[A] T)` in `G(B ⊗[A] T)`. -/
theorem pointsMulEquiv_mapDomain_bialgHomEquiv_symm (φ : H →ₐc[B] B ⊗[A] D)
    (x : WithConv (D →ₐ[A] T)) :
    pointsMulEquiv A B H T (BialgHom.mapDomain ((bialgHomEquiv A B H D).symm φ) x) =
      BialgHom.mapDomain φ (TauCeti.AlgHom.pointsLTensor B x) :=
  WithConv.ofConv_injective <| by
    rw [pointsMulEquiv_apply, BialgHom.mapDomain_apply, ofConv_toConv, bialgHomEquiv_symm_toAlgHom,
      homEquiv_comp_symm_bialgHom]

end Adjunction

end Bialgebra

section Diagonal

variable [Bialgebra A H]

variable (A B H) in
/-- **The diagonal of the Weil restriction.** For an affine monoid (or group) scheme `G = Spec H`
over `Spec A`, the bialgebra map `Res_{B/A} (B ⊗[A] H) → H` corresponding to the homomorphism
`G → Res_{B/A} G_B` which on points over `T` is `x ↦ B ⊗[A] x`, from `G(T)` to
`G_B(B ⊗[A] T)`; see `WeilRestriction.pointsMulEquiv_mapDomain_diagonal`. Its underlying algebra
map classifies the identity of `B ⊗[A] H`, viewed as a point of `B ⊗[A] H` with values in
`B ⊗[A] H`, so `G → Res_{B/A} G_B` is the unit of the adjunction between base change and Weil
restriction. -/
noncomputable def diagonal : WeilRestriction A B (B ⊗[A] H) →ₐc[A] H :=
  (bialgHomEquiv A B (B ⊗[A] H) H).symm (.id B (B ⊗[A] H))

/-- The algebra map underlying `WeilRestriction.diagonal` is the one classifying the identity of
`B ⊗[A] H`. -/
theorem diagonal_toAlgHom :
    (diagonal A B H : WeilRestriction A B (B ⊗[A] H) →ₐ[A] H) =
      (homEquiv A B (B ⊗[A] H) H).symm (AlgHom.id B (B ⊗[A] H)) := (rfl)

/-- `WeilRestriction.diagonal` is the unit of the adjunction `WeilRestriction.bialgHomEquiv`: it
corresponds to the identity of `B ⊗[A] H`. -/
@[simp]
theorem bialgHomEquiv_diagonal :
    bialgHomEquiv A B (B ⊗[A] H) H (diagonal A B H) = .id B (B ⊗[A] H) :=
  (bialgHomEquiv A B (B ⊗[A] H) H).apply_symm_apply _

/-- `WeilRestriction.diagonal` classifies the identity of `B ⊗[A] H`. -/
theorem homEquiv_diagonal :
    homEquiv A B (B ⊗[A] H) H (diagonal A B H) = AlgHom.id B (B ⊗[A] H) := by
  rw [diagonal_toAlgHom, Equiv.apply_symm_apply]

/-- **The diagonal on points.** Precomposing a point `x : H →ₐ[A] T` with
`WeilRestriction.diagonal` gives the point of `Res_{B/A} (B ⊗[A] H)` over `T` classifying the
base change `B ⊗[A] x : B ⊗[A] H →ₐ[B] B ⊗[A] T`. -/
theorem homEquiv_comp_diagonal {T : Type*} [CommRing T] [Algebra A T] (x : H →ₐ[A] T) :
    homEquiv A B (B ⊗[A] H) T (x.comp (diagonal A B H)) = Algebra.TensorProduct.lTensor B x := by
  rw [homEquiv_comp, homEquiv_diagonal, AlgHom.comp_id]

/-- **The diagonal as a homomorphism of points.** Under `WeilRestriction.pointsMulEquiv`, the
homomorphism `G(T) → (Res_{B/A} G_B)(T)` induced by `WeilRestriction.diagonal` is base change
`x ↦ B ⊗[A] x`, from `G(T)` to `G_B(B ⊗[A] T)`. -/
theorem pointsMulEquiv_mapDomain_diagonal (T : Type*) [CommRing T] [Algebra A T]
    (x : WithConv (H →ₐ[A] T)) :
    pointsMulEquiv A B (B ⊗[A] H) T (BialgHom.mapDomain (diagonal A B H) x) =
      TauCeti.AlgHom.pointsLTensor B x :=
  WithConv.ofConv_injective <| by
    rw [BialgHom.mapDomain_apply, pointsMulEquiv_apply, ofConv_toConv,
      TauCeti.AlgHom.ofConv_pointsLTensor]
    exact homEquiv_comp_diagonal x.ofConv

variable (A B H) in
/-- **Points of the Weil restriction of a base change.** For an affine monoid (or group) scheme
`G = Spec H` over `Spec A`, the monoid isomorphism `(Res_{B/A} G_B)(T) ≃* G(T ⊗[A] B)`. On
underlying algebra homomorphisms it is `WeilRestriction.tensorHomEquiv`. -/
noncomputable def tensorPointsMulEquiv (T : Type*) [CommRing T] [Algebra A T] :
    WithConv (WeilRestriction A B (B ⊗[A] H) →ₐ[A] T) ≃* WithConv (H →ₐ[A] T ⊗[A] B) :=
  ((pointsMulEquiv A B (B ⊗[A] H) T).trans
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := A)).symm).trans
      (Algebra.TensorProduct.comm A B T).mapValueMulEquiv

/-- `WeilRestriction.tensorPointsMulEquiv` is `WeilRestriction.tensorHomEquiv` on the underlying
algebra homomorphisms. -/
@[simp]
theorem ofConv_tensorPointsMulEquiv {T : Type*} [CommRing T] [Algebra A T]
    (x : WithConv (WeilRestriction A B (B ⊗[A] H) →ₐ[A] T)) :
    (tensorPointsMulEquiv A B H T x).ofConv = tensorHomEquiv A B H T x.ofConv := by
  ext h
  simp [tensorPointsMulEquiv, tensorHomEquiv_apply]

/-- The inverse of `WeilRestriction.tensorPointsMulEquiv` is the inverse of
`WeilRestriction.tensorHomEquiv` on the underlying algebra homomorphisms. -/
@[simp]
theorem ofConv_tensorPointsMulEquiv_symm {T : Type*} [CommRing T] [Algebra A T]
    (y : WithConv (H →ₐ[A] T ⊗[A] B)) :
    ((tensorPointsMulEquiv A B H T).symm y).ofConv = (tensorHomEquiv A B H T).symm y.ofConv := by
  rw [Equiv.eq_symm_apply, ← ofConv_tensorPointsMulEquiv, MulEquiv.apply_symm_apply]

/-- `WeilRestriction.tensorPointsMulEquiv` is natural in the value algebra. -/
theorem tensorPointsMulEquiv_mapValue {T T' : Type*} [CommRing T] [Algebra A T] [CommRing T']
    [Algebra A T'] (φ : T →ₐ[A] T') (x : WithConv (WeilRestriction A B (B ⊗[A] H) →ₐ[A] T)) :
    tensorPointsMulEquiv A B H T' (AlgHom.mapValue φ x) =
      AlgHom.mapValue (Algebra.TensorProduct.map φ (.id A B)) (tensorPointsMulEquiv A B H T x) :=
  WithConv.ofConv_injective <| by
    simp only [ofConv_tensorPointsMulEquiv, AlgHom.mapValue_apply, ofConv_toConv,
      tensorHomEquiv_comp]

end Diagonal

section HopfAlgebra

variable [HopfAlgebra B H]

section Structure

variable (A B H)

/-- The antipode of the Weil restriction, classifying the convolution inverse of the universal
point. -/
noncomputable def antipode : WeilRestriction A B H →ₐ[A] WeilRestriction A B H :=
  (homEquiv A B H _).symm (toConv (universalPoint A B H))⁻¹.ofConv

variable {A B H} {T : Type*} [CommRing T] [Algebra A T]

/-- Post-composing the antipode with `f : W → T` inverts the point classified by `f`. -/
theorem homEquiv_comp_antipode (f : WeilRestriction A B H →ₐ[A] T) :
    homEquiv A B H T (f.comp (antipode A B H)) = (toConv (homEquiv A B H T f))⁻¹.ofConv := by
  rw [homEquiv_comp, antipode, Equiv.apply_symm_apply, WithConv.algHom_inv_def,
    WithConv.algHom_inv_def, ofConv_toConv, ofConv_toConv]
  ext
  simp

/-- The antipode classifies the inverse of the universal point. -/
theorem homEquiv_antipode :
    homEquiv A B H _ (antipode A B H) =
      (toConv (homEquiv A B H _ (AlgHom.id A (WeilRestriction A B H))))⁻¹.ofConv := by
  simpa using homEquiv_comp_antipode (AlgHom.id A (WeilRestriction A B H))

end Structure

/-- The antipode of the Weil restriction is a left convolution inverse of the identity. -/
theorem lift_antipode_comp_comul :
    (Algebra.TensorProduct.lift (antipode A B H) (.id A _) fun _ _ ↦ .all _ _).comp
      (comul A B H) = (Algebra.ofId A _).comp (counit A B H) := by
  refine (homEquiv A B H _).injective ?_
  rw [homEquiv_lift_comp_comul, homEquiv_ofId_comp_counit, homEquiv_antipode, toConv_ofConv,
    inv_mul_cancel]

/-- The antipode of the Weil restriction is a right convolution inverse of the identity. -/
theorem lift_id_antipode_comp_comul :
    (Algebra.TensorProduct.lift (.id A _) (antipode A B H) fun _ _ ↦ .all _ _).comp
      (comul A B H) = (Algebra.ofId A _).comp (counit A B H) := by
  refine (homEquiv A B H _).injective ?_
  rw [homEquiv_lift_comp_comul, homEquiv_ofId_comp_counit, homEquiv_antipode, toConv_ofConv,
    mul_inv_cancel]

/-- **The Weil restriction of an affine group scheme is an affine group scheme.** The Weil
restriction of a commutative Hopf algebra along a finite projective algebra
is a Hopf algebra; see `WeilRestriction.pointsMulEquiv` for its group of points. -/
noncomputable instance instHopfAlgebra : HopfAlgebra A (WeilRestriction A B H) :=
  .ofAlgHom (antipode A B H) lift_antipode_comp_comul lift_id_antipode_comp_comul

/-- The antipode of the Weil restriction as an algebra map is `WeilRestriction.antipode`. -/
theorem antipodeAlgHom_eq :
    HopfAlgebra.antipodeAlgHom A (WeilRestriction A B H) = antipode A B H := (rfl)

end HopfAlgebra

end SingleExtension

section Composition

variable (A B C H : Type*) [CommRing A] [CommRing B] [CommRing C] [CommRing H]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [Module.Finite A B] [Module.Projective A B] [Module.Finite B C] [Module.Projective B C]
  [Bialgebra C H]

/-- The two-step convolution point equivalence for an iterated Weil restriction, cancelling the
intermediate scalar extension `B`. -/
private noncomputable def compPointsMulEquiv (T : Type*) [CommRing T] [Algebra A T] :
    WithConv (WeilRestriction A B (WeilRestriction B C H) →ₐ[A] T) ≃*
      WithConv (H →ₐ[C] C ⊗[A] T) :=
  (pointsMulEquiv A B (WeilRestriction B C H) T).trans <|
    (pointsMulEquiv B C H (B ⊗[A] T)).trans
      (Algebra.TensorProduct.cancelBaseChange A B C C T).mapValueMulEquiv

variable {A B C H} in
private theorem compPointsMulEquiv_comp_compAlgEquiv
    [Module.Finite A C] [Module.Projective A C]
    {T : Type*} [CommRing T] [Algebra A T] (x : WithConv (WeilRestriction A C H →ₐ[A] T)) :
    compPointsMulEquiv A B C H T (toConv (x.ofConv.comp (compAlgEquiv A B C H).toAlgHom)) =
      pointsMulEquiv A C H T x :=
  WithConv.ofConv_injective <| by
    simpa [compPointsMulEquiv] using homEquiv_compAlgEquiv (B := B) x.ofConv

private noncomputable def invCompPointsMulEquiv [Module.Finite A C] [Module.Projective A C]
    (T : Type*) [CommRing T] [Algebra A T] :
    WithConv (WeilRestriction A C H →ₐ[A] T) ≃*
      WithConv (WeilRestriction A B (WeilRestriction B C H) →ₐ[A] T) :=
  (pointsMulEquiv A C H T).trans (compPointsMulEquiv A B C H T).symm

variable {A B C H} in
private theorem invCompPointsMulEquiv_apply [Module.Finite A C] [Module.Projective A C]
    {T : Type*} [CommRing T] [Algebra A T] (x : WithConv (WeilRestriction A C H →ₐ[A] T)) :
    invCompPointsMulEquiv A B C H T x =
      toConv (x.ofConv.comp (compAlgEquiv A B C H).toAlgHom) :=
  (compPointsMulEquiv A B C H T).symm_apply_eq.2
    (compPointsMulEquiv_comp_compAlgEquiv (B := B) x).symm

/-- `WeilRestriction.compAlgEquiv` commutes with the counits, since `invCompPointsMulEquiv`
preserves the convolution unit on `A`-points. -/
private theorem counit_comp_compAlgEquiv [Module.Finite A C] [Module.Projective A C] :
    (Bialgebra.counitAlgHom A (WeilRestriction A C H)).comp
        (compAlgEquiv A B C H).toAlgHom =
      Bialgebra.counitAlgHom A (WeilRestriction A B (WeilRestriction B C H)) := by
  apply WithConv.toConv_injective
  calc
    toConv ((Bialgebra.counitAlgHom A (WeilRestriction A C H)).comp
        (compAlgEquiv A B C H).toAlgHom)
      = invCompPointsMulEquiv A B C H A 1 := by
          simp [invCompPointsMulEquiv_apply, TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom]
    _ = 1 := map_one _
    _ = toConv (Bialgebra.counitAlgHom A (WeilRestriction A B (WeilRestriction B C H))) := by
          simp [← TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom]

/-- `WeilRestriction.compAlgEquiv` commutes with the comultiplications: on tensor-square points of
`WeilRestriction A C H`, `invCompPointsMulEquiv` preserves the convolution product of the two
tensor-factor inclusions. -/
private theorem map_comp_comul_compAlgEquiv [Module.Finite A C] [Module.Projective A C] :
    (Algebra.TensorProduct.map (compAlgEquiv A B C H).toAlgHom (compAlgEquiv A B C H).toAlgHom).comp
        (Bialgebra.comulAlgHom A (WeilRestriction A B (WeilRestriction B C H))) =
      (Bialgebra.comulAlgHom A (WeilRestriction A C H)).comp (compAlgEquiv A B C H).toAlgHom := by
  let W₁ := WeilRestriction A B (WeilRestriction B C H)
  let W₂ := WeilRestriction A C H
  let e : W₁ →ₐ[A] W₂ := (compAlgEquiv A B C H).toAlgHom
  let ι₁ : W₂ →ₐ[A] W₂ ⊗[A] W₂ := Algebra.TensorProduct.includeLeft
  let ι₂ : W₂ →ₐ[A] W₂ ⊗[A] W₂ := Algebra.TensorProduct.includeRight
  apply WithConv.toConv_injective
  calc
    toConv ((Algebra.TensorProduct.map e e).comp (Bialgebra.comulAlgHom A W₁))
      = toConv ((Algebra.TensorProduct.map e e).comp Algebra.TensorProduct.includeLeft) *
          toConv ((Algebra.TensorProduct.map e e).comp Algebra.TensorProduct.includeRight) :=
          AlgHom.toConv_comp_comulAlgHom (Algebra.TensorProduct.map e e)
    _ = toConv (ι₁.comp e) * toConv (ι₂.comp e) := by
          simp [ι₁, ι₂, Algebra.TensorProduct.map_comp_includeLeft,
            Algebra.TensorProduct.map_comp_includeRight]
    _ = invCompPointsMulEquiv A B C H (W₂ ⊗[A] W₂) (toConv ι₁) *
          invCompPointsMulEquiv A B C H (W₂ ⊗[A] W₂) (toConv ι₂) := by
          simp [invCompPointsMulEquiv_apply, e]
    _ = invCompPointsMulEquiv A B C H (W₂ ⊗[A] W₂) (toConv ι₁ * toConv ι₂) :=
          (map_mul _ _ _).symm
    _ = invCompPointsMulEquiv A B C H (W₂ ⊗[A] W₂) (toConv (Bialgebra.comulAlgHom A W₂)) := by
          rw [← TauCeti.Bialgebra.comulPoint_eq_include_mul]
    _ = toConv ((Bialgebra.comulAlgHom A W₂).comp e) := by
          simp [invCompPointsMulEquiv_apply, e]

/-- **Composition of Weil restrictions of affine monoid and group schemes.** In a tower
`A → B → C` of finite projective algebras, `WeilRestriction.compAlgEquiv` is a bialgebra
equivalence `Res_{B/A} Res_{C/B} H ≃ₐc[A] Res_{C/A} H` (hence a Hopf equivalence when `H` is a
Hopf algebra): on `T`-points it identifies the two-step point isomorphism with the direct one
through `Algebra.TensorProduct.cancelBaseChange`. -/
noncomputable def compBialgEquiv
    (hfin : Module.Finite A C := Module.Finite.trans B C)
    (hproj : Module.Projective A C := Module.Projective.trans A B C) :
    WeilRestriction A B (WeilRestriction B C H) ≃ₐc[A] WeilRestriction A C H :=
  letI := hfin
  letI := hproj
  BialgEquiv.ofAlgEquiv (compAlgEquiv A B C H hfin hproj)
    (counit_comp_compAlgEquiv A B C H)
    (map_comp_comul_compAlgEquiv A B C H)

variable {A B C H}

/-- Forgetting coalgebra structure from `WeilRestriction.compBialgEquiv` recovers
`WeilRestriction.compAlgEquiv`. -/
@[simp]
theorem compBialgEquiv_toAlgEquiv {hfin : Module.Finite A C} {hproj : Module.Projective A C} :
    (compBialgEquiv A B C H hfin hproj).toAlgEquiv = compAlgEquiv A B C H hfin hproj := (rfl)

/-- The algebra homomorphism underlying `WeilRestriction.compBialgEquiv` is that of
`WeilRestriction.compAlgEquiv`. -/
@[simp]
theorem compBialgEquiv_toAlgHom {hfin : Module.Finite A C} {hproj : Module.Projective A C} :
    ((compBialgEquiv A B C H hfin hproj).toBialgHom :
        WeilRestriction A B (WeilRestriction B C H) →ₐ[A] WeilRestriction A C H) =
      (compAlgEquiv A B C H hfin hproj).toAlgHom := (rfl)

/-- The algebra homomorphism underlying the inverse of `WeilRestriction.compBialgEquiv` is that
of the inverse of `WeilRestriction.compAlgEquiv`. -/
@[simp]
theorem compBialgEquiv_symm_toAlgHom {hfin : Module.Finite A C} {hproj : Module.Projective A C} :
    ((compBialgEquiv A B C H hfin hproj).symm.toBialgHom :
        WeilRestriction A C H →ₐ[A] WeilRestriction A B (WeilRestriction B C H)) =
      (compAlgEquiv A B C H hfin hproj).symm.toAlgHom := (rfl)

/-- `WeilRestriction.compBialgEquiv` agrees pointwise with `WeilRestriction.compAlgEquiv`. -/
@[simp]
theorem compBialgEquiv_apply {hfin : Module.Finite A C} {hproj : Module.Projective A C}
    (x : WeilRestriction A B (WeilRestriction B C H)) :
    compBialgEquiv A B C H hfin hproj x = compAlgEquiv A B C H hfin hproj x := (rfl)

/-- The inverse of `WeilRestriction.compBialgEquiv` agrees pointwise with the inverse of
`WeilRestriction.compAlgEquiv`. -/
@[simp]
theorem compBialgEquiv_symm_apply {hfin : Module.Finite A C} {hproj : Module.Projective A C}
    (x : WeilRestriction A C H) :
    (compBialgEquiv A B C H hfin hproj).symm x = (compAlgEquiv A B C H hfin hproj).symm x := (rfl)

variable [Module.Finite A C] [Module.Projective A C]

/-- **`WeilRestriction.compBialgEquiv` on points.** Precomposing a `T`-point of `Res_{C/A} H` with
`compBialgEquiv`, applying the two `pointsMulEquiv` adjunctions, and cancelling `B` via
`Algebra.TensorProduct.cancelBaseChange` recovers the `T`-point of `Res_{C/A} H` under
`pointsMulEquiv`. -/
theorem pointsMulEquiv_mapDomain_compBialgEquiv {T : Type*} [CommRing T] [Algebra A T]
    (x : WithConv (WeilRestriction A C H →ₐ[A] T)) :
    (Algebra.TensorProduct.cancelBaseChange A B C C T).mapValueMulEquiv
        (pointsMulEquiv B C H (B ⊗[A] T)
          (pointsMulEquiv A B (WeilRestriction B C H) T
            (BialgHom.mapDomain (compBialgEquiv A B C H).toBialgHom x))) =
      pointsMulEquiv A C H T x := by
  rw [BialgHom.mapDomain_apply, compBialgEquiv_toAlgHom]
  exact compPointsMulEquiv_comp_compAlgEquiv (B := B) x

/-- `WeilRestriction.compBialgEquiv` is natural in bialgebra morphisms `φ : H →ₐc[C] H'`. -/
theorem compBialgEquiv_naturality {H' : Type*} [CommRing H'] [Bialgebra C H'] (φ : H →ₐc[C] H') :
    (compBialgEquiv A B C H').toBialgHom.comp
        (mapBialgHom A B (mapBialgHom B C φ)) =
      (mapBialgHom A C φ).comp
        (compBialgEquiv A B C H).toBialgHom :=
  BialgHom.coe_toAlgHom_injective (compAlgEquiv_naturality (φ : H →ₐ[C] H'))

end Composition

section BaseChange

section Single

variable (A B H : Type*) [CommRing A] [CommRing B] [CommRing H] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B] [Bialgebra B H]
variable {T S : Type*} [CommRing T] [CommRing S] [Algebra A T] [Algebra B S] [Algebra T S]

/-- **Points of a Weil restriction along a scalar-extension equivalence.** Given
`e : T ⊗[A] B ≃ₐ[T] S` sending `1 ⊗ b` to `algebraMap B S b`, composing
`WeilRestriction.pointsMulEquiv` with the swapped coefficient equivalence `B ⊗[A] T ≃ₐ[B] S`
identifies `(Res_{B/A} G)(T)` with `G(S)` as convolution monoids (groups when `H` is a Hopf
algebra). -/
noncomputable def pointsMulEquivOfBaseChange (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) :
    WithConv (WeilRestriction A B H →ₐ[A] T) ≃* WithConv (H →ₐ[B] S) :=
  (pointsMulEquiv A B H T).trans (e.ofCommRight he).mapValueMulEquiv

variable {A B H}

/-- `pointsMulEquivOfBaseChange` is the composite of `pointsMulEquiv` with
`AlgEquiv.mapValueMulEquiv` of `AlgEquiv.ofCommRight`. -/
theorem pointsMulEquivOfBaseChange_eq_trans (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) :
    pointsMulEquivOfBaseChange A B H e he =
      (pointsMulEquiv A B H T).trans (e.ofCommRight he).mapValueMulEquiv := (rfl)

/-- Evaluating `pointsMulEquivOfBaseChange` swaps the tensor factors of `pointsMulEquiv` and
applies `e`. -/
@[simp]
theorem pointsMulEquivOfBaseChange_apply (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b)
    (x : WithConv (WeilRestriction A B H →ₐ[A] T)) (h : H) :
    (pointsMulEquivOfBaseChange A B H e he x).ofConv h =
      e (Algebra.TensorProduct.comm A B T ((pointsMulEquiv A B H T x).ofConv h)) := by
  simp [pointsMulEquivOfBaseChange]

/-- Applying `WeilRestriction.pointsMulEquiv` to the inverse of `pointsMulEquivOfBaseChange`
post-composes with the inverse of `AlgEquiv.ofCommRight`. -/
@[simp]
theorem pointsMulEquiv_pointsMulEquivOfBaseChange_symm (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (y : WithConv (H →ₐ[B] S)) :
    pointsMulEquiv A B H T ((pointsMulEquivOfBaseChange A B H e he).symm y) =
      AlgHom.mapValue (e.ofCommRight he).symm.toAlgHom y := by
  simp [pointsMulEquivOfBaseChange]

private theorem mapValue_pointsMulEquiv_comm {T₁ T₂ S₁ S₂ : Type*}
    [CommRing T₁] [CommRing T₂] [CommRing S₁] [CommRing S₂]
    [Algebra A T₁] [Algebra A T₂] [Algebra B S₁] [Algebra B S₂]
    (p : T₁ →ₐ[A] T₂) (ψ₁ : B ⊗[A] T₁ →ₐ[B] S₁) (ψ₂ : B ⊗[A] T₂ →ₐ[B] S₂) (q : S₁ →ₐ[B] S₂)
    (hmap : ψ₂.comp (Algebra.TensorProduct.lTensor (S := B) B p) = q.comp ψ₁)
    (x : WithConv (WeilRestriction A B H →ₐ[A] T₁)) :
    AlgHom.mapValue ψ₂ (pointsMulEquiv A B H T₂ (AlgHom.mapValue p x)) =
      AlgHom.mapValue q (AlgHom.mapValue ψ₁ (pointsMulEquiv A B H T₁ x)) := by
  refine WithConv.ofConv_injective ?_
  simp only [AlgHom.mapValue_apply, ofConv_toConv]
  rw [pointsMulEquiv_naturality, ofConv_toConv, ← AlgHom.comp_assoc, hmap, AlgHom.comp_assoc]

/-- **Rational diagonal compatibility.** Under `pointsMulEquivOfBaseChange`, the image of an
`A`-point of `Res_{B/A} G` along `A → T` corresponds to the image along `B → S` of the associated
`B`-point under `basePointsMulEquiv`. -/
theorem pointsMulEquivOfBaseChange_mapValue_ofId (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b)
    (x : WithConv (WeilRestriction A B H →ₐ[A] A)) :
    pointsMulEquivOfBaseChange A B H e he (AlgHom.mapValue (Algebra.ofId A T) x) =
      AlgHom.mapValue (Algebra.ofId B S) (basePointsMulEquiv A B H x) := by
  simp only [pointsMulEquivOfBaseChange, basePointsMulEquiv, MulEquiv.trans_apply,
    AlgEquiv.mapValueMulEquiv_apply]
  refine mapValue_pointsMulEquiv_comm (Algebra.ofId A T)
    (Algebra.TensorProduct.rid A B B).toAlgHom (e.ofCommRight he : B ⊗[A] T →ₐ[B] S)
    (Algebra.ofId B S) (AlgHom.ext fun z ↦ ?_) x
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Algebra.ofId_apply,
      AlgEquiv.ofCommRight_apply, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.rid_tmul]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, he]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- **Compatibility with coefficient homomorphisms.** If `pT : T →ₐ[A] T'` and `pS : S →ₐ[B] S'`
intertwine two base-change equivalences `e` and `e'` on pure tensors, then
`pointsMulEquivOfBaseChange` intertwines `AlgHom.mapValue pT` and `AlgHom.mapValue pS`. -/
theorem pointsMulEquivOfBaseChange_mapValue {T' S' : Type*} [CommRing T'] [CommRing S']
    [Algebra A T'] [Algebra B S'] [Algebra T' S'] (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (e' : T' ⊗[A] B ≃ₐ[T'] S')
    (he' : ∀ b : B, e' (1 ⊗ₜ[A] b) = algebraMap B S' b)
    (pT : T →ₐ[A] T') (pS : S →ₐ[B] S')
    (hp : ∀ t b, pS (e (t ⊗ₜ[A] b)) = e' (pT t ⊗ₜ[A] b))
    (x : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    pointsMulEquivOfBaseChange A B H e' he' (AlgHom.mapValue pT x) =
      AlgHom.mapValue pS (pointsMulEquivOfBaseChange A B H e he x) := by
  simp only [pointsMulEquivOfBaseChange, MulEquiv.trans_apply, AlgEquiv.mapValueMulEquiv_apply]
  refine mapValue_pointsMulEquiv_comm pT (e.ofCommRight he : B ⊗[A] T →ₐ[B] S)
    (e'.ofCommRight he' : B ⊗[A] T' →ₐ[B] S') pS (AlgHom.ext fun z ↦ ?_) x
  induction z using TensorProduct.inductionOn with
  | tmul b t => simp [hp]
  | add y z hy hz => simp only [map_add, hy, hz]

end Single

/-- **Naturality in bialgebra morphisms.** `pointsMulEquivOfBaseChange` commutes with morphisms
`φ : H₁ →ₐc[B] H₂` of coordinate bialgebras. -/
theorem pointsMulEquivOfBaseChange_mapDomain_mapBialgHom {A B H₁ H₂ T S : Type*}
    [CommRing A] [CommRing B] [CommRing H₁] [CommRing H₂] [CommRing T] [CommRing S]
    [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    [Bialgebra B H₁] [Bialgebra B H₂] [Algebra A T] [Algebra B S] [Algebra T S]
    (e : T ⊗[A] B ≃ₐ[T] S) (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b)
    (φ : H₁ →ₐc[B] H₂) (x : WithConv (WeilRestriction A B H₂ →ₐ[A] T)) :
    pointsMulEquivOfBaseChange A B H₁ e he (BialgHom.mapDomain (mapBialgHom A B φ) x) =
      BialgHom.mapDomain φ (pointsMulEquivOfBaseChange A B H₂ e he x) := by
  simp only [pointsMulEquivOfBaseChange, MulEquiv.trans_apply, AlgEquiv.mapValueMulEquiv_apply,
    pointsMulEquiv_mapDomain_mapBialgHom]
  exact (DFunLike.congr_fun
    (BialgHom.mapValue_mapDomain φ (e.ofCommRight he : B ⊗[A] T →ₐ[B] S))
    (pointsMulEquiv A B H₂ T x)).symm

/-- **Tower compatibility of `pointsMulEquivOfBaseChange`.** In a tower `A → B → C` of finite
projective algebras, if `e₁₃ : T ⊗[A] C ≃ₐ[T] S₂` factors through `e₁₂ : T ⊗[A] B ≃ₐ[T] S₁` and
`e₂₃ : S₁ ⊗[B] C ≃ₐ[S₁] S₂` via `e₁₃ (t ⊗ c) = e₂₃ (e₁₂ (t ⊗ 1) ⊗ c)`, then restricting along
`compBialgEquiv` and applying `pointsMulEquivOfBaseChange` in two steps agrees with the direct
`C/A` comparison. -/
theorem pointsMulEquivOfBaseChange_mapDomain_compBialgEquiv {A B C H T S₁ S₂ : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing H] [CommRing T] [CommRing S₁] [CommRing S₂]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.Finite A B] [Module.Projective A B] [Module.Finite B C] [Module.Projective B C]
    [Module.Finite A C] [Module.Projective A C] [Bialgebra C H]
    [Algebra A T] [Algebra B S₁] [Algebra T S₁] [Algebra C S₂] [Algebra S₁ S₂] [Algebra T S₂]
    (e₁₂ : T ⊗[A] B ≃ₐ[T] S₁) (he₁₂ : ∀ b : B, e₁₂ (1 ⊗ₜ[A] b) = algebraMap B S₁ b)
    (e₂₃ : S₁ ⊗[B] C ≃ₐ[S₁] S₂) (he₂₃ : ∀ c : C, e₂₃ (1 ⊗ₜ[B] c) = algebraMap C S₂ c)
    (e₁₃ : T ⊗[A] C ≃ₐ[T] S₂) (he₁₃ : ∀ c : C, e₁₃ (1 ⊗ₜ[A] c) = algebraMap C S₂ c)
    (htower : ∀ (t : T) (c : C), e₁₃ (t ⊗ₜ[A] c) = e₂₃ (e₁₂ (t ⊗ₜ[A] 1) ⊗ₜ[B] c))
    (x : WithConv (WeilRestriction A C H →ₐ[A] T)) :
    pointsMulEquivOfBaseChange B C H e₂₃ he₂₃
        (pointsMulEquivOfBaseChange A B (WeilRestriction B C H) e₁₂ he₁₂
          (BialgHom.mapDomain (compBialgEquiv A B C H).toBialgHom x)) =
      pointsMulEquivOfBaseChange A C H e₁₃ he₁₃ x := by
  let ψ₁₂ : B ⊗[A] T →ₐ[B] S₁ := e₁₂.ofCommRight he₁₂
  let ψ₂₃ : C ⊗[B] S₁ →ₐ[C] S₂ := e₂₃.ofCommRight he₂₃
  let ψ₁₃ : C ⊗[A] T →ₐ[C] S₂ := e₁₃.ofCommRight he₁₃
  let w : WithConv (WeilRestriction B C H →ₐ[B] B ⊗[A] T) :=
    pointsMulEquiv A B (WeilRestriction B C H) T
      (BialgHom.mapDomain (compBialgEquiv A B C H).toBialgHom x)
  have hw : (Algebra.TensorProduct.cancelBaseChange A B C C T).mapValueMulEquiv
      (pointsMulEquiv B C H (B ⊗[A] T) w) = pointsMulEquiv A C H T x :=
    pointsMulEquiv_mapDomain_compBialgEquiv (B := B) x
  refine WithConv.ofConv_injective ?_
  calc
    (pointsMulEquivOfBaseChange B C H e₂₃ he₂₃
        (pointsMulEquivOfBaseChange A B (WeilRestriction B C H) e₁₂ he₁₂
          (BialgHom.mapDomain (compBialgEquiv A B C H).toBialgHom x))).ofConv
      = ψ₂₃.comp (pointsMulEquiv B C H S₁ (toConv (ψ₁₂.comp w.ofConv))).ofConv := by
          simp [pointsMulEquivOfBaseChange, ψ₁₂, ψ₂₃, w]
    _ = ψ₂₃.comp ((Algebra.TensorProduct.lTensor (S := C) C ψ₁₂).comp
          (pointsMulEquiv B C H (B ⊗[A] T) w).ofConv) := by
          simp [pointsMulEquiv_naturality]
    _ = (ψ₂₃.comp (Algebra.TensorProduct.lTensor (S := C) C ψ₁₂)).comp
          (pointsMulEquiv B C H (B ⊗[A] T) w).ofConv :=
          (AlgHom.comp_assoc _ _ _).symm
    _ = (ψ₁₃.comp (Algebra.TensorProduct.cancelBaseChange A B C C T).toAlgHom).comp
          (pointsMulEquiv B C H (B ⊗[A] T) w).ofConv := by
          rw [AlgEquiv.ofCommRight_comp_lTensor e₁₂ he₁₂ e₂₃ he₂₃ e₁₃ he₁₃ htower]
    _ = ψ₁₃.comp ((Algebra.TensorProduct.cancelBaseChange A B C C T).mapValueMulEquiv
          (pointsMulEquiv B C H (B ⊗[A] T) w)).ofConv := by
          simp [AlgHom.comp_assoc]
    _ = ψ₁₃.comp (pointsMulEquiv A C H T x).ofConv := by
          rw [hw]
    _ = (pointsMulEquivOfBaseChange A C H e₁₃ he₁₃ x).ofConv := by
          simp [pointsMulEquivOfBaseChange, ψ₁₃]

end BaseChange

section BaseChangeBialgEquiv

variable (A B H A' B' : Type*) [CommRing A] [CommRing B] [CommRing H] [CommRing A'] [CommRing B']
  [Algebra A B] [Module.Finite A B] [Module.Projective A B] [Bialgebra B H]
  [Algebra A A'] [Algebra A' B'] [Algebra A B'] [Algebra B B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [Algebra.IsPushout A B A' B']

-- The base change `B' ⊗[B] H → B' ⊗[B] (B ⊗[A] W)` of the universal point, where
-- `W = WeilRestriction A B H`, followed by the identifications of its target with `B' ⊗[A] W` and
-- then with `B' ⊗[A'] (A' ⊗[A] W)`.
private noncomputable def baseChangePointBialgHom :
    B' ⊗[B] H →ₐc[B'] B' ⊗[A'] (A' ⊗[A] WeilRestriction A B H) :=
  ((TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A A' (WeilRestriction A B H)
      B').symm.toBialgHom.comp
    (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A B (WeilRestriction A B H)
      B').toBialgHom).comp
    (Bialgebra.TensorProduct.map (.id B' B') (universalPointBialgHom A B H))

variable {H} in
private theorem baseChangePointBialgHom_one_tmul (h : H) :
    baseChangePointBialgHom A B H A' B' (1 ⊗ₜ[B] h) =
      (Algebra.IsPushout.cancelBaseChangeAlg A B A' B' _).symm
        (Algebra.TensorProduct.lTensor (S := B) B (Algebra.TensorProduct.includeRight :
          WeilRestriction A B H →ₐ[A] A' ⊗[A] WeilRestriction A B H) (universalPoint A B H h)) := by
  simp only [baseChangePointBialgHom, BialgHom.comp_apply, Bialgebra.TensorProduct.map_tmul,
    BialgHom.id_apply, universalPointBialgHom_apply]
  induction universalPoint A B H h with
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul b w => simp [Algebra.smul_def]

-- The value of `homEquiv_comp_baseChangeAlgEquiv` at `h`, stated without the algebra map of the
-- auxiliary `H`-algebra structure on `B' ⊗[B] H`.
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
variable {A B H A' B'} in
private theorem homEquiv_comp_baseChangeAlgEquiv_apply
    {hfin : Module.Finite A' B'} {hproj : Module.Projective A' B'}
    {T : Type*} [CommRing T] [Algebra A' T] [Algebra A T] [IsScalarTower A A' T]
    (g : WeilRestriction A' B' (B' ⊗[B] H) →ₐ[A'] T) (h : H) :
    homEquiv A B H T
        (((g.comp (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H) hfin hproj).toAlgHom).restrictScalars
          A).comp Algebra.TensorProduct.includeRight) h =
      Algebra.IsPushout.cancelBaseChangeAlg A B A' B' T
        (homEquiv A' B' (B' ⊗[B] H) T g (1 ⊗ₜ[B] h)) := by
  have key := DFunLike.congr_fun (homEquiv_comp_baseChangeAlgEquiv (A := A) (B := B) (C := H)
    (hfin := hfin) (hproj := hproj) g) h
  rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    Algebra.TensorProduct.right_algebraMap_apply] at key
  exact key

-- The bialgebra map classified by `baseChangePointBialgHom` is the inverse of the algebra
-- isomorphism `baseChangeAlgEquiv`.
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem bialgHomEquiv_symm_baseChangePointBialgHom
    (hfin : Module.Finite A' B') (hproj : Module.Projective A' B') :
    ((bialgHomEquiv A' B' (B' ⊗[B] H) (A' ⊗[A] WeilRestriction A B H)).symm
      (baseChangePointBialgHom A B H A' B') :
        WeilRestriction A' B' (B' ⊗[B] H) →ₐ[A'] A' ⊗[A] WeilRestriction A B H) =
      (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H)).symm.toAlgHom := by
  rw [bialgHomEquiv_symm_toAlgHom, Equiv.symm_apply_eq]
  -- compare the values of the two points at `1 ⊗ h`
  refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_)
  have hid : (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H)).symm.toAlgHom.comp
      (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H)).toAlgHom = .id A' _ := AlgEquiv.symm_comp _
  have key := homEquiv_comp_baseChangeAlgEquiv_apply (A := A) (hfin := hfin) (hproj := hproj)
    (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H)).symm.toAlgHom h
  rw [hid, ← AlgEquiv.symm_apply_eq] at key
  refine Eq.trans ((baseChangePointBialgHom_one_tmul A B A' B' h).trans ?_) key
  -- the two maps along which the universal point is base changed agree by definition, as
  -- restricting the identity of `A' ⊗[A] W` to scalars in `A` gives the identity
  rw [homEquiv_apply, AlgHom.comp_apply]
  rfl

/-- **The Weil restriction of an affine monoid or group scheme commutes with base change.** Let
`B' = B ⊗[A] A'`, as expressed by `Algebra.IsPushout A B A' B'`, and let `G = Spec H` be an affine
monoid (or group) scheme over `Spec B`. This is the isomorphism
`(Res_{B/A} G) ×_A A' ≅ Res_{B'/A'} (G ×_B B')` of monoid (or group) schemes over `Spec A'`, in
coordinates. Its underlying algebra isomorphism is `WeilRestriction.baseChangeAlgEquiv`. The finite
projective hypotheses on `B'` follow from its pushout, and are filled in by default. -/
noncomputable def baseChangeBialgEquiv (hfin : Module.Finite A' B' := .of_isPushout A B A' B')
    (hproj : Module.Projective A' B' := .of_isPushout A B A' B') :
    A' ⊗[A] WeilRestriction A B H ≃ₐc[A'] WeilRestriction A' B' (B' ⊗[B] H) :=
  (BialgEquiv.ofBijective ((bialgHomEquiv A' B' (B' ⊗[B] H) (A' ⊗[A] WeilRestriction A B H)).symm
    (baseChangePointBialgHom A B H A' B')) <| by
      let _ : Algebra H (B' ⊗[B] H) := Algebra.TensorProduct.rightAlgebra
      have h := congrArg DFunLike.coe
        (bialgHomEquiv_symm_baseChangePointBialgHom A B H A' B' hfin hproj)
      rw [BialgHom.coe_toAlgHom] at h
      rw [h]
      exact (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H)).symm.bijective).symm

variable {A B H A' B'}

section Points

variable {hfin : Module.Finite A' B'} {hproj : Module.Projective A' B'}

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The algebra homomorphism underlying the inverse of `WeilRestriction.baseChangeBialgEquiv` is
that of the inverse of `WeilRestriction.baseChangeAlgEquiv`. -/
@[simp]
theorem baseChangeBialgEquiv_symm_toAlgHom :
    ((baseChangeBialgEquiv A B H A' B' hfin hproj).symm.toBialgHom :
        WeilRestriction A' B' (B' ⊗[B] H) →ₐ[A'] A' ⊗[A] WeilRestriction A B H) =
      (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H) hfin hproj).symm.toAlgHom :=
  -- `baseChangeBialgEquiv` is by definition the inverse of the equivalence whose underlying map is
  -- the bialgebra map classified by `baseChangePointBialgHom`
  bialgHomEquiv_symm_baseChangePointBialgHom A B H A' B' hfin hproj

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The algebra isomorphism underlying `WeilRestriction.baseChangeBialgEquiv` is
`WeilRestriction.baseChangeAlgEquiv`, for the `H`-algebra structure
`Algebra.TensorProduct.rightAlgebra` on `B' ⊗[B] H`. -/
@[simp]
theorem baseChangeBialgEquiv_toAlgEquiv :
    (baseChangeBialgEquiv A B H A' B' hfin hproj : A' ⊗[A] WeilRestriction A B H ≃ₐ[A'] _) =
      baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H) hfin hproj :=
  AlgEquiv.symm_bijective.injective <| AlgEquiv.coe_toAlgHom_injective
    baseChangeBialgEquiv_symm_toAlgHom

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The algebra homomorphism underlying `WeilRestriction.baseChangeBialgEquiv` is that of
`WeilRestriction.baseChangeAlgEquiv`. -/
@[simp]
theorem baseChangeBialgEquiv_toAlgHom :
    ((baseChangeBialgEquiv A B H A' B' hfin hproj).toBialgHom :
        A' ⊗[A] WeilRestriction A B H →ₐ[A'] WeilRestriction A' B' (B' ⊗[B] H)) =
      (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H) hfin hproj).toAlgHom :=
  congrArg AlgEquiv.toAlgHom baseChangeBialgEquiv_toAlgEquiv

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- `WeilRestriction.baseChangeBialgEquiv` agrees pointwise with
`WeilRestriction.baseChangeAlgEquiv`. -/
@[simp]
theorem baseChangeBialgEquiv_apply (x : A' ⊗[A] WeilRestriction A B H) :
    baseChangeBialgEquiv A B H A' B' hfin hproj x =
      baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H) hfin hproj x :=
  DFunLike.congr_fun baseChangeBialgEquiv_toAlgEquiv x

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The inverse of `WeilRestriction.baseChangeBialgEquiv` agrees pointwise with the inverse of
`WeilRestriction.baseChangeAlgEquiv`. -/
@[simp]
theorem baseChangeBialgEquiv_symm_apply (x : WeilRestriction A' B' (B' ⊗[B] H)) :
    (baseChangeBialgEquiv A B H A' B' hfin hproj).symm x =
      (baseChangeAlgEquiv A B H A' B' (B' ⊗[B] H) hfin hproj).symm x :=
  DFunLike.congr_fun baseChangeBialgEquiv_symm_toAlgHom x

variable {T : Type*} [CommRing T] [Algebra A' T] [Algebra A T] [IsScalarTower A A' T]

/-- **The base change isomorphism on points.** Let `T` be an `A'`-algebra and `x` a point of
`Res_{B'/A'} (G ×_B B')` over `T`. The corresponding point of `Res_{B/A} G` over `T` classifies the
point of `G` over `B ⊗[A] T` obtained from the one classified by `x` through
`B' ⊗[A'] T ≃ B ⊗[A] T`. -/
theorem pointsMulEquiv_mapDomain_baseChangeBialgEquiv
    (x : WithConv (WeilRestriction A' B' (B' ⊗[B] H) →ₐ[A'] T)) (h : H) :
    (pointsMulEquiv A B H T ((AlgHom.baseChangePointsMulEquiv (k := A)).symm
      (BialgHom.mapDomain (baseChangeBialgEquiv A B H A' B' hfin hproj).toBialgHom x))).ofConv h =
      Algebra.IsPushout.cancelBaseChangeAlg A B A' B' T
        ((pointsMulEquiv A' B' (B' ⊗[B] H) T x).ofConv (1 ⊗ₜ[B] h)) := by
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply,
    ← homEquiv_comp_baseChangeAlgEquiv_apply (hfin := hfin) (hproj := hproj)]
  refine DFunLike.congr_fun (congrArg _ (AlgHom.ext fun w ↦ ?_)) h
  simp

end Points

/-- `WeilRestriction.baseChangeBialgEquiv` is natural in bialgebra maps `φ : H →ₐc[B] H'`. -/
theorem baseChangeBialgEquiv_naturality {H' : Type*} [CommRing H'] [Bialgebra B H']
    (φ : H →ₐc[B] H') {hfin : Module.Finite A' B'} {hproj : Module.Projective A' B'} :
    (baseChangeBialgEquiv A B H' A' B' hfin hproj).toBialgHom.comp
        (Bialgebra.TensorProduct.map (.id A' A') (mapBialgHom A B φ)) =
      (mapBialgHom A' B' (Bialgebra.TensorProduct.map (.id B' B') φ)).comp
        (baseChangeBialgEquiv A B H A' B' hfin hproj).toBialgHom := by
  let _ : Algebra A (WeilRestriction A' B' (B' ⊗[B] H')) := Algebra.compHom _ (algebraMap A A')
  have _ : IsScalarTower A A' (WeilRestriction A' B' (B' ⊗[B] H')) := .of_algebraMap_eq' rfl
  refine BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext_ring <|
    (homEquiv A B H _).injective <| AlgHom.ext fun h ↦ ?_
  have h₁ := homEquiv_comp_baseChangeAlgEquiv_apply (A := A) (B := B) (H := H) (A' := A')
    (B' := B') (hfin := hfin) (hproj := hproj) (T := WeilRestriction A' B' (B' ⊗[B] H'))
    (mapBialgHom A' B' (Bialgebra.TensorProduct.map (.id B' B') φ) : _ →ₐ[A'] _) h
  have h₂ := homEquiv_comp_baseChangeAlgEquiv_apply (A := A) (B := B) (H := H') (A' := A')
    (B' := B') (hfin := hfin) (hproj := hproj) (T := WeilRestriction A' B' (B' ⊗[B] H'))
    (.id A' _) (φ h)
  rw [← baseChangeBialgEquiv_toAlgHom] at h₁ h₂
  -- the left-hand side is classified by `φ`, followed by the point classifying the isomorphism
  -- for `H'`
  have h₃ : ((((baseChangeBialgEquiv A B H' A' B' hfin hproj).toBialgHom.comp
        (Bialgebra.TensorProduct.map (.id A' A')
          (mapBialgHom A B φ))).toAlgHom).restrictScalars A).comp
          Algebra.TensorProduct.includeRight =
      ((((AlgHom.id A' _).comp
        (baseChangeBialgEquiv A B H' A' B' hfin hproj).toBialgHom.toAlgHom).restrictScalars A).comp
          Algebra.TensorProduct.includeRight).comp (map A B (φ : H →ₐ[B] H')) :=
    AlgHom.ext fun w ↦ by simp
  rw [h₃, homEquiv_comp_map]
  -- `h₂` and `h₁` are the two sides evaluated at `h`, with composites of algebra maps applied to
  -- elements, which is by definition
  refine Eq.trans h₂ (Eq.trans ?_ h₁.symm)
  simp

end BaseChangeBialgEquiv

section Evaluation

variable {A B H T S : Type*} [CommRing A] [CommRing B] [CommRing H] [CommRing T] [CommRing S]
  [Algebra A B] [Module.Finite A B] [Module.Projective A B] [Bialgebra B H]
  [Algebra A T] [Algebra A S] [Algebra B S] [IsScalarTower A B S]

variable (H) in
/-- **Evaluation of the points of a Weil restriction.** Let `ψ : T → S` be a homomorphism over `A`
from an `A`-algebra to a `B`-algebra. A point of `Res_{B/A} G` over `T` is a point of `G` over
`B ⊗[A] T`, and `evalPoints H ψ` sends it to its image under `B ⊗[A] T → S`, `b ⊗ t ↦ b * ψ t`. -/
noncomputable def evalPoints (ψ : T →ₐ[A] S) :
    WithConv (WeilRestriction A B H →ₐ[A] T) →* WithConv (H →ₐ[B] S) :=
  (AlgHom.mapValue (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B S) ψ)).comp
    (pointsMulEquiv A B H T : _ →* _)

/-- The evaluation is the map on points along `b ⊗ t ↦ b * ψ t`, after the universal bijection of
the Weil restriction. -/
theorem evalPoints_apply (ψ : T →ₐ[A] S) (f : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    evalPoints H ψ f = AlgHom.mapValue
      (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B S) ψ) (pointsMulEquiv A B H T f) :=
  (rfl)

/-- The evaluation is natural in the source of `ψ`. -/
theorem evalPoints_mapValue {T' : Type*} [CommRing T'] [Algebra A T'] (ψ : T' →ₐ[A] S)
    (φ : T →ₐ[A] T') (f : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    evalPoints H ψ (AlgHom.mapValue φ f) = evalPoints H (ψ.comp φ) f := by
  rw [evalPoints_apply, evalPoints_apply, mapValue_pointsMulEquiv_comm φ
    (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B S) (ψ.comp φ)) _ (.id B S)
    (by ext; simp), AlgHom.mapValue_id, MonoidHom.id_apply]

/-- The evaluation is natural in the target of `ψ`. -/
theorem mapValue_evalPoints {S' : Type*} [CommRing S'] [Algebra A S'] [Algebra B S']
    [IsScalarTower A B S'] (φ : S →ₐ[B] S') (ψ : T →ₐ[A] S)
    (f : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    AlgHom.mapValue φ (evalPoints H ψ f) = evalPoints H ((φ.restrictScalars A).comp ψ) f := by
  rw [evalPoints_apply, evalPoints_apply, AlgHom.mapValue_mapValue]
  congr 2
  ext; simp

open _root_.Algebra.TensorProduct (congrInsertBaseChangeLeft includeRight) in
/-- The evaluation commutes with extension of coefficients to an `A`-algebra `C`, for the
isomorphism `C ⊗[A] T ≃ (B ⊗[A] C) ⊗[B] S`, `c ⊗ t ↦ (1 ⊗ c) ⊗ ψ t`. -/
theorem evalPoints_congrInsertBaseChangeLeft_mapValue_includeRight (C : Type*) [CommRing C]
    [Algebra A C] (ψ : T ≃ₐ[A] S) (f : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    evalPoints H (congrInsertBaseChangeLeft B C ψ : C ⊗[A] T →ₐ[A] (B ⊗[A] C) ⊗[B] S)
        (AlgHom.mapValue (includeRight : T →ₐ[A] C ⊗[A] T) f) =
      AlgHom.mapValue (includeRight : S →ₐ[B] (B ⊗[A] C) ⊗[B] S)
        (evalPoints H (ψ : T →ₐ[A] S) f) := by
  rw [evalPoints_mapValue, mapValue_evalPoints]
  refine congrArg (evalPoints H · f) (AlgHom.ext fun t ↦ ?_)
  simp [_root_.Algebra.TensorProduct.one_def]

/-- The evaluation is natural in the group `G`. -/
theorem evalPoints_mapDomain_mapBialgHom {H' : Type*} [CommRing H'] [Bialgebra B H']
    (φ : H →ₐc[B] H') (ψ : T →ₐ[A] S) (f : WithConv (WeilRestriction A B H' →ₐ[A] T)) :
    evalPoints H ψ (BialgHom.mapDomain (mapBialgHom A B φ) f) =
      BialgHom.mapDomain φ (evalPoints H' ψ f) := by
  rw [evalPoints_apply, evalPoints_apply, pointsMulEquiv_mapDomain_mapBialgHom,
    BialgHom.mapDomain_mapValue_apply]

/-- If `ψ` carries `σ ^ n` to an endomorphism `φ` over `B`, the evaluation intertwines the `n`-th
iterate of the action of `σ` on points with the action of `φ`. -/
theorem evalPoints_iterate_mapValue {ψ : T →ₐ[A] S} {σ : T →ₐ[A] T} {φ : S →ₐ[B] S} {n : ℕ}
    (hφ : ∀ t, φ (ψ t) = ψ ((⇑σ)^[n] t)) (f : WithConv (WeilRestriction A B H →ₐ[A] T)) :
    evalPoints H ψ ((⇑(AlgHom.mapValue σ))^[n] f) = AlgHom.mapValue φ (evalPoints H ψ f) := by
  rw [AlgHom.iterate_mapValue, evalPoints_mapValue, mapValue_evalPoints]
  refine congrArg (evalPoints H · f) (AlgHom.ext fun t ↦ ?_)
  simpa using (hφ t).symm

end Evaluation

end TauCeti.Algebra.WeilRestriction
