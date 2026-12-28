/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.Algebra.Polynomial.Laurent.Smooth
public import TauCeti.RingTheory.WeilRestriction.Smooth

/-!
# The Weil restriction of the multiplicative group

Let `B` be a commutative `A`-algebra that is finitely generated and projective as an `A`-module.
The Weil restriction `Res_{B/A} 𝔾ₘ` of the multiplicative group of `B` is the affine group over
`A` with coordinate Hopf algebra `WeilRestriction A B B[T;T⁻¹]`. Its points over a commutative
`A`-algebra `T` are the units of `B ⊗[A] T`
(`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints`), naturally in `T`. The unit
attached to a point is the value at `T` of the point of `𝔾ₘ` over `B ⊗[A] T` that it classifies.
When `U` is a commutative `A`-bialgebra, the unit of `B ⊗[A] U` classifying a bialgebra map
`WeilRestriction A B B[T;T⁻¹] →ₐc[A] U` is group-like over `B`
(`TauCeti.Algebra.WeilRestriction.isGroupLikeElem_multiplicativeGroupPoints_toConv`).

The group `Res_{B/A} 𝔾ₘ` is commutative, and it is smooth over `A`: the corresponding instances
`TauCeti.Algebra.WeilRestriction.instIsCocomm` and `TauCeti.Algebra.WeilRestriction.instSmooth`
apply because `B[T;T⁻¹]` is cocommutative and smooth over `B`
(`LaurentPolynomial.instSmooth`).

For a nontrivial finite purely inseparable field extension `K/k`, the group `Res_{K/k} 𝔾ₘ` is
the standard example of a commutative pseudo-reductive group which is not reductive; neither of
these two properties is proved in this file.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints`: the group isomorphism
  `(Res_{B/A} 𝔾ₘ)(T) ≃* (B ⊗[A] T)ˣ`.
* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_apply` and
  `TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_symm_apply`: the unit attached to a
  point is the value of the classified point of `𝔾ₘ` at the coordinate `T`, and the point attached
  to a unit classifies evaluation at that unit.
* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_naturality`: the isomorphism is
  natural in `T`.
* `TauCeti.Algebra.WeilRestriction.unitsPointsHom`: the homomorphism `Bˣ → G(A)` induced on rational
  points by a homomorphism `Res_{B/A} 𝔾ₘ → G`.
* `TauCeti.Algebra.WeilRestriction.isGroupLikeElem_multiplicativeGroupPoints_toConv`: the unit of
  `B ⊗[A] U` classifying a bialgebra map `WeilRestriction A B B[T;T⁻¹] →ₐc[A] U` is group-like
  over `B`.
* `TauCeti.Algebra.WeilRestriction.sum_tmul_universalCoefficient_T`: in a finite basis `b` of `B`,
  the universal point is `∑ᵢ bᵢ ⊗ cᵢ`, where the `cᵢ` are the universal coefficients of `T`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §1.1.
-/

public section

open WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

/-! ### Instances on the coordinate ring

The instances on `WeilRestriction A B H` use the `B`-algebra structure of `H` that comes from its
bialgebra structure. For `H = B[T;T⁻¹]` instance search must first find that bialgebra structure.
This exceeds the default `maxSynthPendingDepth` when the search starts at the group of characters
of `Ω ⊗[A] WeilRestriction A B B[T;T⁻¹]`. The two shortcuts below are the general instances. -/

section Instances

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  [Module.Projective A B]

/-- The bialgebra structure of `Res_{B/A} 𝔾ₘ`, as a shortcut for instance search. -/
noncomputable instance instBialgebraLaurentPolynomial :
    Bialgebra A (WeilRestriction A B B[T;T⁻¹]) :=
  instBialgebra

/-- The Hopf algebra structure of `Res_{B/A} 𝔾ₘ`, as a shortcut for instance search. -/
noncomputable instance instHopfAlgebraLaurentPolynomial :
    HopfAlgebra A (WeilRestriction A B B[T;T⁻¹]) :=
  instHopfAlgebra

end Instances

/-! ### The points -/

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]
variable (T : Type*) [CommRing T] [Algebra A T]

/-- **The points of the Weil restriction of `𝔾ₘ` are units.** For every commutative `A`-algebra
`T`, the points of `Res_{B/A} 𝔾ₘ` over `T` form a group isomorphic to the unit group of
`B ⊗[A] T`. -/
noncomputable def multiplicativeGroupPoints :
    WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] T) ≃* (B ⊗[A] T)ˣ :=
  (pointsMulEquiv A B B[T;T⁻¹] T).trans MultiplicativeGroup.pointsMulEquiv

variable {A B T}

/-- The unit attached to a point `f` of `Res_{B/A} 𝔾ₘ` is the unit attached to the point of `𝔾ₘ`
over `B ⊗[A] T` that `f` classifies. -/
theorem multiplicativeGroupPoints_eq_pointsMulEquiv
    (f : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] T)) :
    multiplicativeGroupPoints A B T f =
      MultiplicativeGroup.pointsMulEquiv (pointsMulEquiv A B B[T;T⁻¹] T f) :=
  (rfl)

/-- The unit attached to a point of `Res_{B/A} 𝔾ₘ` is the value at the coordinate `T` of the
point of `𝔾ₘ` over `B ⊗[A] T` that it classifies. -/
@[simp]
theorem multiplicativeGroupPoints_apply (f : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] T)) :
    (multiplicativeGroupPoints A B T f : B ⊗[A] T) =
      homEquiv A B B[T;T⁻¹] T f.ofConv (LaurentPolynomial.T 1) := by
  simp [multiplicativeGroupPoints]

/-- **Rational points as units.** The point of `Res_{B/A} 𝔾ₘ` over `A` that classifies a unit `b` of
`B` has the unit `b ⊗ 1` of `B ⊗[A] A`. -/
@[simp]
theorem multiplicativeGroupPoints_basePointsMulEquiv_symm (b : Bˣ) :
    multiplicativeGroupPoints A B A
        ((basePointsMulEquiv A B B[T;T⁻¹]).symm (toConv (laurentEval b))) =
      Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] A) b := by
  rw [← MultiplicativeGroup.pointsMulEquiv_symm_apply, multiplicativeGroupPoints,
    MulEquiv.trans_apply, pointsMulEquiv_basePointsMulEquiv_symm,
    MultiplicativeGroup.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
  ext
  simp

section UnitsPointsHom

variable {H : Type*} [Semiring H] [Bialgebra A H]

/-- **A homomorphism out of `Res_{B/A} 𝔾ₘ` on rational points.** A homomorphism
`f : Res_{B/A} 𝔾ₘ → Spec H` over `A` induces a homomorphism `Bˣ → (Spec H)(A)`. -/
noncomputable def unitsPointsHom (f : H →ₐc[A] WeilRestriction A B B[T;T⁻¹]) :
    Bˣ →* WithConv (H →ₐ[A] A) :=
  (BialgHom.mapDomain f).comp
    ((basePointsMulEquiv A B B[T;T⁻¹]).trans MultiplicativeGroup.pointsMulEquiv).symm.toMonoidHom

/-- The value of `unitsPointsHom f` at `b` is the value of `f` at the point of `Res_{B/A} 𝔾ₘ` that
classifies `b`. -/
theorem unitsPointsHom_apply (f : H →ₐc[A] WeilRestriction A B B[T;T⁻¹]) (b : Bˣ) :
    unitsPointsHom f b = BialgHom.mapDomain f
      ((basePointsMulEquiv A B B[T;T⁻¹]).symm (MultiplicativeGroup.pointsMulEquiv.symm b)) :=
  (rfl)

end UnitsPointsHom

variable (A B) in
/-- **The coordinates of the universal point.** The universal point of `Res_{B/A} 𝔾ₘ`, a unit of
`B ⊗[A] Res_{B/A} 𝔾ₘ`, is `∑ᵢ bᵢ ⊗ cᵢ` for a finite basis `b` of `B`, where `cᵢ` is the universal
coefficient of the coordinate `T` of `𝔾ₘ` extracted by the `i`-th coordinate functional of `b`. -/
theorem sum_tmul_universalCoefficient_T {ι : Type*} [Fintype ι] (b : Module.Basis ι A B) :
    ∑ i, b i ⊗ₜ[A] universalCoefficient (b.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹]) =
      (multiplicativeGroupPoints A B _ (toConv (AlgHom.id A (WeilRestriction A B B[T;T⁻¹]))) :
        B ⊗[A] WeilRestriction A B B[T;T⁻¹]) := by
  rw [b.sum_tmul_universalCoefficient, multiplicativeGroupPoints_apply, ofConv_toConv,
    homEquiv_apply, AlgHom.comp_apply]
  simp

/-- The point of `Res_{B/A} 𝔾ₘ` attached to a unit `u` of `B ⊗[A] T` is the one classifying
evaluation of Laurent polynomials at `u`. -/
@[simp]
theorem multiplicativeGroupPoints_symm_apply (u : (B ⊗[A] T)ˣ) :
    ((multiplicativeGroupPoints A B T).symm u).ofConv =
      (homEquiv A B B[T;T⁻¹] T).symm (laurentEval u) := by
  simp [multiplicativeGroupPoints]

/-- Naturality of `WeilRestriction.multiplicativeGroupPoints` in the `A`-algebra `T`:
post-composing with `h : T →ₐ[A] T'` corresponds to applying `B ⊗[A] h` to units. -/
theorem multiplicativeGroupPoints_naturality {T' : Type*} [CommRing T'] [Algebra A T']
    (h : T →ₐ[A] T') (f : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] T)) :
    multiplicativeGroupPoints A B T' (toConv (h.comp f.ofConv)) =
      Units.map (Algebra.TensorProduct.lTensor (S := B) B h : B ⊗[A] T →* B ⊗[A] T')
        (multiplicativeGroupPoints A B T f) := by
  simp only [multiplicativeGroupPoints, MulEquiv.trans_apply, pointsMulEquiv_naturality,
    ← MultiplicativeGroup.pointsMulEquiv_mapValue, AlgHom.mapValue_apply]

/-- The unit of `B ⊗[A] U` classifying a bialgebra map `WeilRestriction A B B[T;T⁻¹] →ₐc[A] U`
is group-like over `B`. -/
theorem isGroupLikeElem_multiplicativeGroupPoints_toConv
    {U : Type*} [CommRing U] [Bialgebra A U] (φ : WeilRestriction A B B[T;T⁻¹] →ₐc[A] U) :
    IsGroupLikeElem B
      (multiplicativeGroupPoints A B U (toConv (φ : WeilRestriction A B B[T;T⁻¹] →ₐ[A] U)) :
        B ⊗[A] U) := by
  -- the unit is the image of the group-like coordinate `T` of `𝔾ₘ` under the bialgebra maps
  -- `universalPointBialgHom : B[T;T⁻¹] → B ⊗[A] Res_{B/A} 𝔾ₘ` and `B ⊗ φ`
  have hT : IsGroupLikeElem B (LaurentPolynomial.T 1 : B[T;T⁻¹]) :=
    MultiplicativeGroup.groupLikeT_val B ▸ (MultiplicativeGroup.groupLikeT B).isGroupLikeElem_val
  have h := (hT.map (universalPointBialgHom A B B[T;T⁻¹])).map
    (Bialgebra.TensorProduct.map (BialgHom.id B B) φ)
  convert h using 1
  rw [multiplicativeGroupPoints_apply, homEquiv_apply, AlgHom.comp_apply,
    universalPointBialgHom_apply, ← BialgHom.coe_toAlgHom, Bialgebra.TensorProduct.map_toAlgHom,
    BialgHom.id_toAlgHom]

end TauCeti.Algebra.WeilRestriction
