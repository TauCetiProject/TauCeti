/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.GroupTheory.Subgroup.Elliptic
public import TauCeti.LinearAlgebra.Eigenspace.Weight.Filtration
public import TauCeti.NumberTheory.WeilNumber.GradedPure
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Purity
import TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Criterion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Basic

/-!
# Purity for elliptic subgroups

Let `J` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, let `N` be a normal closed subgroup of `J` whose points have finite index in `J(k)`, and let
`Γ` be a subgroup of `J(k)` that is elliptic in `N(k)` (`Subgroup.IsEllipticIn`) and acts
semisimply on `Lie N`. The group `J` need not be connected. In the motivating example `J` is the
`L`-group of a reductive group over a function field, `N` is the dual group and `Γ` is the image of
a semisimple elliptic Langlands parameter `σ`.

Let `γ` be a point of `J`, such as the image of a Frobenius element at an unramified place, and
suppose that `Γ` preserves the weight filtration of `γ` on one faithful representation of `J`. This
file proves:

* `γ` has a single weight on every simple representation of `J`;
* if `N` is semisimple, **then `γ` is pure of weight `0` on every representation of `J`**, and the
  real part of its semisimple part vanishes. For a parameter `σ` the second statement says that the
  Satake parameter at the place is tempered.

A cocharacter `λ` of `J` takes values in `N`, because `kˣ` is divisible and `N(k)` has finite index.
If `Γ` lies in the dynamic parabolic subgroup `P(λ)`, then `λ` is central by
`Subgroup.IsEllipticIn.levi_eq_top_of_le_parabolic`. So the subgroup `Γ` is irreducible in `J`, and
the results of `TauCeti.Algebra.AlgebraicGroup.Dynamic.Purity` apply. If `N` is semisimple, it has
finite centre, so only finitely many points of `N` commute with `Γ`, and `λ` is trivial.

Semisimplicity of `N` cannot be omitted in the second statement. For `J = N = 𝔾ₘ` every subgroup is
elliptic and acts trivially on `Lie N`, and the point `q` has weight `2` on the standard
representation. If `N` is reductive with finite centralizer of `Γ` in `N(k)`, then the argument
still works: combine `Subgroup.eq_trivialCocharacter_of_le_parabolic` with
`TauCeti.HopfAlgebra.isPure_zero_of_forall_le_parabolic_imp_eq_trivialCocharacter`.

## Main results

* `Subgroup.isEllipticIn_quotientPointsSubgroup_iff_finite_centralizer`: in a semisimple group `N`,
  ellipticity means that the centralizer in `N(k)` is finite.
* `Subgroup.IsEllipticIn.parabolicDefiningHopfIdeal_eq_bot_of_le_parabolic` and
  `Subgroup.IsEllipticIn.eq_trivialCocharacter_of_le_parabolic`: the cocharacters `λ` with
  `Γ ≤ P(λ)`.
* `Subgroup.IsEllipticIn.exists_isIotaPure` and `Subgroup.IsEllipticIn.exists_isPure`: a single
  weight on each simple representation.
* `Subgroup.IsEllipticIn.isIotaPure_zero` and `Subgroup.IsEllipticIn.isPure_zero`: weight zero if
  `N` is semisimple.
* `Subgroup.IsEllipticIn.eq_zero_of_hasRealPart`: the vanishing of the real part.

## References

* W. Sawin, N. Templier, *On the Ramanujan conjecture for automorphic forms over function fields I.
  Geometry*, J. Amer. Math. Soc. 34 (2021), arXiv:1805.12231v4, §11, Lemmas 11.4 and 11.5.
* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §§1–3.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5.
-/

public section

open WithConv BialgHom TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra Module

universe u

namespace Subgroup

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {I : HopfIdeal k H} {Γ : Subgroup (WithConv (H →ₐ[k] k))}

/-- **Ellipticity in a semisimple group.** Over an algebraically closed field, a subgroup `Γ` of
`J(k)` is elliptic in a semisimple closed subgroup `N` exactly when only finitely many points of `N`
commute with `Γ`. -/
theorem isEllipticIn_quotientPointsSubgroup_iff_finite_centralizer
    (hN : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ↔
      Finite ↥(centralizer (Γ : Set (WithConv (H →ₐ[k] k))) ⊓
        CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) := by
  rw [finite_centralizer_inf_iff, iff_self_and]
  intro _
  -- The points of `N` that are central in `J(k)` are central in the group of points of `N`.
  have := hN.finite_center_points
  let f := (CommHopfAlgCat.quotientPointsHom H.obj I (CommAlgCat.of k k)).hom
  refine Set.finite_coe_iff.mpr ((Set.toFinite (center (WithConv
    (FiniteTypeCommHopfAlgCat.quotient H I →ₐ[k] k)) : Set _)).image f |>.subset ?_)
  rintro _ ⟨hz, y, rfl⟩
  refine ⟨y, mem_center_iff.mpr fun g ↦
    CommHopfAlgCat.quotientPointsHom_injective H.obj I (CommAlgCat.of k k) ?_, rfl⟩
  exact (map_mul f g y).trans ((mem_center_iff.mp hz (f g)).trans (map_mul f y g).symm)

namespace IsEllipticIn

section CharZero

variable [CharZero k]
  [(CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)).FiniteIndex]

/-- **An elliptic subgroup lies in no proper parabolic subgroup.** Let `N` be a normal closed
subgroup of finite index in `J`, and let `Γ` be elliptic in `N` with semisimple action on `Lie N`.
If the parabolic subgroup `P(λ)` of a cocharacter `λ` of `J` contains `Γ`, then it is all of `J`, as
a closed subgroup scheme. -/
theorem parabolicDefiningHopfIdeal_eq_bot_of_le_parabolic (hI : I.IsNormal)
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    (h : IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)))
    {l : H →ₐc[k] LaurentPolynomial k} (hP : Γ ≤ parabolic k l) :
    parabolicDefiningHopfIdeal l = ⊥ := by
  have : IsReduced H.obj := HopfAlgebra.isReduced_of_charZero k H.obj
  refine HopfIdeal.eq_bot_of_quotientPointsSubgroup_eq_top (H := H.obj) (K := k) ?_
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal, eq_top_iff,
    ← h.levi_eq_top_of_le_parabolic hI hΓ ((pointsHom k l).range_le_of_isRootableBy _) hP]
  exact levi_le_parabolic

/-- **An elliptic subgroup lies in no parabolic subgroup of a nontrivial cocharacter.** Let `N` be a
semisimple normal closed subgroup of finite index in `J`, and let `Γ` be elliptic in `N` with
semisimple action on `Lie N`. If the parabolic subgroup `P(λ)` of a cocharacter `λ` of `J` contains
`Γ`, then `λ` is trivial. -/
theorem eq_trivialCocharacter_of_le_parabolic (hI : I.IsNormal)
    (hN : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    (h : IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)))
    {l : H →ₐc[k] LaurentPolynomial k} (hP : Γ ≤ parabolic k l) : l = trivialCocharacter k H :=
  Subgroup.eq_trivialCocharacter_of_le_parabolic hI hΓ
    ((isEllipticIn_quotientPointsSubgroup_iff_finite_centralizer hN).mp h)
    ((pointsHom k l).range_le_of_isRootableBy _) hP

end CharZero

variable {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] {γ : WithConv (H →ₐ[k] k)}
  [(CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)).FiniteIndex]

/-! ### Weights with respect to an embedding into the complex numbers -/

section Iota

variable {ι : k →+* ℂ} {q : ℝ}

/-- **Ellipticity implies `ι`-purity.** Let `Γ` be elliptic in the normal subgroup `N` of finite
index in `J`, with semisimple action on `Lie N`. If `Γ` preserves the filtration by `ι`-weights of
the point `γ` on a faithful representation of `J`, then `γ` is `ι`-pure of some weight on each
simple representation of `J`. -/
theorem exists_isIotaPure (hI : I.IsNormal)
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    (h : IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hγ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ β, ∀ μ, (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ →
      IsIotaPure ι q β μ :=
  have : CharZero k := ι.charZero
  exists_isIotaPure_of_forall_le_parabolic_imp_eq_bot ι q
    (fun _ ↦ h.parabolicDefiningHopfIdeal_eq_bot_of_le_parabolic hI hΓ) hV hγ M

/-- **Ellipticity in a semisimple group implies `ι`-purity of weight zero.** Let `Γ` be elliptic in
the semisimple normal subgroup `N` of finite index in `J`, with semisimple action on `Lie N`. If `Γ`
preserves the filtration by `ι`-weights of the point `γ` on a faithful representation of `J`, then
`γ` is `ι`-pure of weight zero on every representation of `J`. -/
theorem isIotaPure_zero (hI : I.IsNormal)
    (hN : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    (h : IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hγ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r))
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ) :
    IsIotaPure ι q 0 μ :=
  have : CharZero k := ι.charZero
  isIotaPure_zero_of_forall_le_parabolic_imp_eq_trivialCocharacter ι q
    (fun _ ↦ h.eq_trivialCocharacter_of_le_parabolic hI hN hΓ) hV hγ hμ

/-- **Elliptic parameters are tempered.** Let `Γ` be elliptic in the semisimple normal subgroup `N`
of finite index in `J`, with semisimple action on `Lie N`, and let `Γ` preserve the filtration by
`ι`-weights of the point `γ` on a faithful representation of `J`. If a conjugate of the semisimple
part of `γ` has real part `ν` along a closed diagonalizable subgroup of `J`, then `ν = 0`. -/
theorem eq_zero_of_hasRealPart (hI : I.IsNormal)
    (hN : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    (h : IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hγ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r))
    {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)
    {x : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}
    (hν : DiagonalizableGroup.HasRealPart ι q π (x * Point.semisimplePart k H k γ * x⁻¹) ν) :
    ν = 0 := by
  have := hV.finite
  refine (hν.forall_isIotaPure_zero_iff_eq_zero
    (hV.closure_setOf_weightSpace_ne_bot_eq_top hπ)).mp fun μ hμ ↦ ?_
  -- A point has the same eigenvalues as its semisimple part and as its conjugates.
  let ρ := Comodule.basePointsRepresentation (R := k) (H := H) V
  have hconj : spectrum k (ρ (x * Point.semisimplePart k H k γ * x⁻¹)) =
      spectrum k (ρ (Point.semisimplePart k H k γ)) := by
    rw [map_mul, map_mul]
    exact spectrum.units_conjugate (u := (toUnits x).map ρ)
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, hconj, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    hasEigenvalue_basePointsRepresentation_semisimplePart_iff] at hμ
  exact h.isIotaPure_zero hI hN hΓ hV hγ hμ

end Iota

/-! ### Integral weights -/

section WeilNumber

variable [Algebra ℚ k] {q : ℝ} {w a₀ b₀ : ℤ} {F : ℤ → Submodule k V}

/-- **Ellipticity implies purity.** Let `Γ` be elliptic in the normal subgroup `N` of finite index
in `J`, with semisimple action on `Lie N`. On a faithful representation of `J` let the point `γ` be
pure on the graded pieces of a finite increasing filtration that `Γ` preserves. Then `γ` is pure of
some integral weight on each simple representation of `J`. -/
theorem exists_isPure [FiniteDimensional k V] (hq : 1 < q) (hI : I.IsNormal)
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    (h : IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F)
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (hγ : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (hΓF : ∀ g ∈ Γ, ∀ a,
      Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g) (F a) (F a))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ n, IsPure q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ) :=
  have : CharZero k := algebraRat.charZero k
  exists_isPure_of_forall_le_parabolic_imp_eq_bot hq
    (fun _ ↦ h.parabolicDefiningHopfIdeal_eq_bot_of_le_parabolic hI hΓ) hV hF ha₀ hb₀ hγ hΓF M

/-- **Ellipticity in a semisimple group implies purity of weight zero.** Let `Γ` be elliptic in the
semisimple normal subgroup `N` of finite index in `J`, with semisimple action on `Lie N`. On a
faithful representation of `J` let the point `γ` be pure on the graded pieces of a finite increasing
filtration that `Γ` preserves. Then `γ` is pure of weight zero on every finite-dimensional
representation of `J`. -/
theorem isPure_zero [FiniteDimensional k V] (hq : 1 < q) (hI : I.IsNormal)
    (hN : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    (h : IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F)
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (hγ : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (hΓF : ∀ g ∈ Γ, ∀ a,
      Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g) (F a) (F a))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) M γ) :=
  have : CharZero k := algebraRat.charZero k
  isPure_zero_of_forall_le_parabolic_imp_eq_trivialCocharacter hq
    (fun _ ↦ h.eq_trivialCocharacter_of_le_parabolic hI hN hΓ) hV hF ha₀ hb₀ hγ hΓF M

end WeilNumber

end IsEllipticIn

end Subgroup
