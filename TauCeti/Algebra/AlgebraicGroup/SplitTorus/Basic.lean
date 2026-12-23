/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.Category.CommGrpCat.FiniteGeneration
public import TauCeti.Algebra.Group.FreeAbelianCharacter
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The split torus and its functor of points

The split torus on an index type `σ` is the diagonalizable group `D(M)` of the free abelian
group `M = Multiplicative (σ →₀ ℤ)`; its character lattice is `σ →₀ ℤ`, the free `ℤ`-module on
`σ`. Concretely it is `Spec R[Multiplicative (σ →₀ ℤ)]`, and for `σ = Fin n` it is the rank-`n`
split torus `𝔾ₘⁿ`.

This file computes its functor of points: for every commutative `R`-algebra `A`, the convolution
group of `R`-algebra homomorphisms `R[Multiplicative (σ →₀ ℤ)] →ₐ[R] A` is the product group
`σ → Aˣ` (with `Fin n → Aˣ = (Aˣ)ⁿ` in the finite-rank case), under pointwise multiplication.
The equivalence sends a point to its values on the standard characters `ofAdd (single i 1)`,
equivalently the basis monomials `single (ofAdd (single i 1)) 1`.

This combines two existing pieces: the diagonalizable-group points calculation
`TauCeti.DiagonalizableGroup.pointsMulEquiv`, computing the points of `D(M)` as the character
group `M →* Aˣ`, and the free-abelian-group universal property
`TauCeti.freeAbelianCharEquiv`, identifying characters of `Multiplicative (σ →₀ ℤ)` with
families `σ → Aˣ`.

## Main definitions

* `TauCeti.SplitTorus.characterGroup`: the finitely generated character group of a finite-rank
  split torus.
* `TauCeti.SplitTorus.pointsMulEquiv`: the multiplicative equivalence from the convolution
  group of `A`-points of the rank-`σ` split torus to `σ → Aˣ`.
* `TauCeti.SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv`: this equivalence factors through
  the free-abelian character equivalence.
* `TauCeti.SplitTorus.pointsMulEquiv_apply_coe`: a point is sent to its values on the standard
  generators `single (ofAdd (single i 1)) 1`.
* `TauCeti.SplitTorus.pointsMulEquiv_mapValue`: the points equivalence is natural in the value
  algebra.
* `TauCeti.SplitTorus.liftGroupLike`: the bialgebra map from the coordinate ring of the split torus
  to a commutative Hopf algebra that a family of group-like elements, that is, of characters,
  defines. `TauCeti.SplitTorus.bialgHom_ext`: such a map is determined by its values on the standard
  generators.

## References

The diagonalizable-group points calculation is Tau Ceti's
`DiagonalizableGroup.pointsMulEquiv`; the free-abelian-group character identification is
`TauCeti.freeAbelianCharEquiv`, which reuses Mathlib's `Finsupp.liftAddHom` and `zmultiplesHom`.
-/

public section

open WithConv

namespace TauCeti

namespace SplitTorus

universe u v w

variable {R : Type u} {A : Type v} {σ : Type w}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- A finite-rank free character lattice, written multiplicatively, is finitely generated. -/
instance instFGMultiplicativeFinsuppInt {sigma : Type u} [Finite sigma] :
    Group.FG (Multiplicative (sigma →₀ ℤ)) := by
  exact AddGroup.fg_iff_mul_fg.mp
    (Module.Finite.iff_addGroup_fg.mp
      (inferInstance : Module.Finite ℤ (sigma →₀ ℤ)))

/-- The finitely generated character group of the split torus indexed by `sigma`. -/
noncomputable abbrev characterGroup (sigma : Type u) [Finite sigma] : FGCommGrpCat.{u} :=
  FGCommGrpCat.of (Multiplicative (sigma →₀ ℤ))

/-- The functor of points of the rank-`σ` split torus `D(Multiplicative (σ →₀ ℤ))`: for every
commutative `R`-algebra `A`, the convolution group of `R`-algebra maps out of
`R[Multiplicative (σ →₀ ℤ)]` is the product group `σ → Aˣ`, under pointwise multiplication. -/
noncomputable def pointsMulEquiv :
    WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A) ≃* (σ → Aˣ) :=
  DiagonalizableGroup.pointsMulEquiv.trans freeAbelianCharEquiv

/-- The split-torus points equivalence is the free-abelian character equivalence applied to the
underlying diagonalizable-group character. -/
theorem pointsMulEquiv_eq_freeAbelianCharEquiv
    (f : WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A)) :
    pointsMulEquiv f =
      freeAbelianCharEquiv (DiagonalizableGroup.pointsMulEquiv f) := by
  rw [pointsMulEquiv, MulEquiv.trans_apply]

/-- The points equivalence reads off the value of a point on the `i`-th standard generator
`single (ofAdd (single i 1)) 1` of `R[Multiplicative (σ →₀ ℤ)]`. -/
@[simp]
theorem pointsMulEquiv_apply_coe
    (f : WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A)) (i : σ) :
    (pointsMulEquiv f i : A) =
      f.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) := by
  rw [pointsMulEquiv, MulEquiv.trans_apply, freeAbelianCharEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_apply, DiagonalizableGroup.charOfPoint_apply_coe]

/-- The inverse points equivalence sends a family `c : σ → Aˣ` to the point extending the
character of `Multiplicative (σ →₀ ℤ)` determined by `c`. -/
@[simp]
theorem pointsMulEquiv_symm_apply (c : σ → Aˣ) :
    (pointsMulEquiv (R := R) (A := A)).symm c =
      toConv (DiagonalizableGroup.point (freeAbelianCharEquiv.symm c)) := by
  rw [pointsMulEquiv, MulEquiv.symm_trans_apply, DiagonalizableGroup.pointsMulEquiv_symm_apply]

/-- The inverse points equivalence sends a coordinate family to the point taking the `i`-th
standard generator to the `i`-th coordinate. -/
theorem pointsMulEquiv_symm_apply_single (c : σ → Aˣ) (i : σ) :
    ((pointsMulEquiv (R := R) (A := A)).symm c).ofConv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) =
      (c i : A) := by
  rw [pointsMulEquiv_symm_apply, ofConv_toConv, DiagonalizableGroup.point_single_one,
    freeAbelianCharEquiv_symm_apply_ofAdd_single]

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- The split-torus points equivalence is natural in the value algebra: post-composing a point
with an `R`-algebra map `φ : A →ₐ[R] B` sends each coordinate through the induced map on
units. -/
theorem pointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A)) (i : σ) :
    pointsMulEquiv (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) φ f) i =
      Units.map φ.toMonoidHom (pointsMulEquiv f i) := by
  simp only [pointsMulEquiv, MulEquiv.trans_apply, DiagonalizableGroup.pointsMulEquiv_mapValue,
    freeAbelianCharEquiv_comp]

/-- Naturality of the inverse split-torus points equivalence in the value algebra. -/
theorem mapValue_pointsMulEquiv_symm_apply (φ : A →ₐ[R] B) (c : σ → Aˣ) :
    AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) φ
        ((pointsMulEquiv (R := R) (A := A)).symm c) =
      (pointsMulEquiv (R := R) (A := B)).symm
        (fun i => Units.map φ.toMonoidHom (c i)) := by
  apply (pointsMulEquiv (R := R) (A := B)).injective
  funext i
  rw [pointsMulEquiv_mapValue]
  simp only [MulEquiv.apply_symm_apply]

section GroupLike

variable {H : Type*} [CommSemiring H] [HopfAlgebra R H]

/-- **A family of characters gives a map to a split torus.** The bialgebra map
`R[Multiplicative (σ →₀ ℤ)] →ₐc[R] H` that sends the `i`-th standard generator to the group-like
element `χ i`. -/
noncomputable def liftGroupLike (χ : σ → GroupLike R H) :
    MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐc[R] H :=
  (MonoidAlgebra.liftGroupLikeBialgHom (R := R)).comp <|
    MonoidAlgebra.mapDomainBialgHom R (freeAbelianCharEquiv.symm χ)

/-- `liftGroupLike χ` sends the basis element of `m : σ →₀ ℤ` to the product of the powers
`χ i ^ m i`. -/
@[simp]
theorem liftGroupLike_single_one (χ : σ → GroupLike R H) (m : σ →₀ ℤ) :
    liftGroupLike χ (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) =
      (m.prod fun i n ↦ χ i ^ n).val := by
  simp [liftGroupLike]

/-- A bialgebra map from the coordinate ring of a split torus is determined by its values on the
standard generators. -/
theorem bialgHom_ext {f g : MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐc[R] H}
    (h : ∀ i, f (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) =
      g (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) : f = g := by
  refine BialgHom.coe_toAlgHom_injective (toConv_injective (pointsMulEquiv.injective ?_))
  ext i
  simpa only [pointsMulEquiv_apply_coe, ofConv_toConv, BialgHom.coe_toAlgHom] using h i

end GroupLike

/-- The rank-`n` split torus `𝔾ₘⁿ`: its `A`-points are `Fin n → Aˣ = (Aˣ)ⁿ`. -/
noncomputable example (n : ℕ) :
    WithConv (MonoidAlgebra R (Multiplicative (Fin n →₀ ℤ)) →ₐ[R] A) ≃* (Fin n → Aˣ) :=
  pointsMulEquiv

end SplitTorus

end TauCeti
