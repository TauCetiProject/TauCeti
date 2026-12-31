/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.GroupTheory.Subgroup.Elliptic
public import TauCeti.NumberTheory.WeilNumber.Pure
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Purity
import TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Levi
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Basic

/-!
# Purity for elliptic parameters from their irreducible constituents

Let `J` be an affine group over an algebraically closed field `k`, let `N` be a subgroup of finite
index in `J(k)`, and let `σ : Γ → J(k)` be a homomorphism whose image is elliptic in `N`
(`Subgroup.IsEllipticIn`). In the motivating example `J` is the `L`-group of a reductive group over
a function field, `N` is the dual group, and `σ` is a semisimple elliptic Langlands parameter. Let
`V` be a faithful representation of `J` such that `V ∘ σ` is semisimple.

A cocharacter of `J` takes values in `N`, because `kˣ` is divisible. So if its Levi subgroup
contains the image of `σ`, then this Levi subgroup is all of `J`, and the cocharacter is trivial if
only finitely many points of `N` are central in `J(k)`. Hence the results of
`TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Purity` apply:

* if each irreducible constituent of `V ∘ σ` is `ι`-pure at `g ∈ Γ`, then `σ g` is `ι`-pure of some
  weight on every simple representation of `J`;
* if moreover only finitely many points of `N` are central in `J(k)`, then this weight is `0`, and
  the real part of the semisimple part of `σ g` vanishes. For a parameter `σ` and a Frobenius
  element `g` at an unramified place this says that the Satake parameter is tempered;
* if only finitely many points of `N` are central in `J(k)` and each irreducible constituent of
  `V ∘ σ` is the twist by a character of a representation that is pure of weight `0` at a family of
  Frobenius elements, then so is `M ∘ σ` for every finite-dimensional representation `M` of `J`.

In contrast to `TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Purity`, no weight filtration on `V`
is assumed, `N` need not be normal or closed, and there is no hypothesis on the adjoint action.

The condition on central points cannot be omitted. For `J = N = 𝔾ₘ` every subgroup is elliptic, and
the point `q` has weight `2` on the standard representation.

## Main results

* `Subgroup.IsEllipticIn.eq_trivialCocharacter_of_le_levi` and
  `Subgroup.IsEllipticIn.parabolicDefiningHopfIdeal_eq_bot_of_le_levi`: the cocharacters whose Levi
  subgroup contains an elliptic subgroup.
* `Subgroup.IsEllipticIn.exists_isIotaPure_of_forall_exists_isIotaPure`: a single weight on each
  simple representation.
* `Subgroup.IsEllipticIn.isIotaPure_zero_of_forall_exists_isIotaPure` and
  `Subgroup.IsEllipticIn.isPure_zero_of_forall_isPure_zero_charTwist`: weight zero.
* `Subgroup.IsEllipticIn.eq_zero_of_hasRealPart_of_forall_exists_isIotaPure`: the vanishing of the
  real part.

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

namespace IsEllipticIn

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  {N : Subgroup (WithConv (H →ₐ[k] k))} [N.FiniteIndex]

/-- **An elliptic subgroup lies in no Levi subgroup of a nontrivial cocharacter.** Let `N` have
finite index in `J(k)`, with only finitely many elements that are central in `J(k)`, and let `Γ` be
elliptic in `N`. If the Levi subgroup `Z(λ)` of a cocharacter `λ` of `J` contains `Γ`, then `λ` is
trivial. -/
theorem eq_trivialCocharacter_of_le_levi {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsEllipticIn Γ N) (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N))
    {l : H →ₐc[k] LaurentPolynomial k} (hΓ : Γ ≤ levi k l) : l = trivialCocharacter k H :=
  eq_trivialCocharacter_of_finite_centralizer_of_le_levi (finite_centralizer_inf_iff.mpr ⟨h, hZ⟩)
    ((pointsHom k l).range_le_of_isRootableBy _) hΓ

/-- **The dynamic parabolic of a cocharacter centralized by an elliptic subgroup.** Let `J` be of
finite type over a field of characteristic zero, and let `Γ` be elliptic in a subgroup of finite
index in `J(k)`. If the Levi subgroup `Z(λ)` of a cocharacter `λ` of `J` contains `Γ`, then `P(λ)`
is all of `J`, as a closed subgroup scheme. -/
theorem parabolicDefiningHopfIdeal_eq_bot_of_le_levi [CharZero k] [Algebra.FiniteType k H]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} (h : IsEllipticIn Γ N)
    {l : H →ₐc[k] LaurentPolynomial k} (hΓ : Γ ≤ levi k l) : parabolicDefiningHopfIdeal l = ⊥ := by
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero k H
  refine HopfIdeal.eq_bot_of_quotientPointsSubgroup_eq_top (H := .of k H) (K := k) ?_
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal, eq_top_iff,
    ← h.levi_eq_top ((pointsHom k l).range_le_of_isRootableBy _) hΓ]
  exact levi_le_parabolic

variable {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] {Γ : Type*} [Group Γ]
  {σ : Γ →* WithConv (H →ₐ[k] k)}

section Iota

variable {ι : k →+* ℂ} {q : ℝ} {g : Γ}

/-- **Ellipticity implies `ι`-purity on simple representations.** Let the image of `σ` be elliptic
in a subgroup of finite index in `J(k)`. Let `V` be a faithful representation of `J` with `V ∘ σ`
semisimple, and let `g` be `ι`-pure of some weight on each irreducible subrepresentation of `V ∘ σ`.
Then `σ g` is `ι`-pure of some weight on each simple representation of `J`. -/
theorem exists_isIotaPure_of_forall_exists_isIotaPure (h : IsEllipticIn σ.range N)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ β : ℝ, ∀ μ : k,
        End.HasEigenvalue (τ.toRepresentation g) μ → IsIotaPure ι q β μ)
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ β : ℝ, ∀ μ : k,
      (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue μ →
        IsIotaPure ι q β μ :=
  have : CharZero k := ι.charZero
  have := hV.finiteType
  exists_isIotaPure_of_forall_range_le_levi_imp_eq_bot
    (fun _ ↦ h.parabolicDefiningHopfIdeal_eq_bot_of_le_levi) hV hss hg M

/-- **Ellipticity implies `ι`-purity of weight zero.** Let the image of `σ` be elliptic in the
subgroup `N` of finite index in `J(k)`, and let only finitely many points of `N` be central in
`J(k)`. Let `V` be a faithful representation of `J` with `V ∘ σ` semisimple, and let `g` be `ι`-pure
of some weight on each irreducible subrepresentation of `V ∘ σ`. Then `σ g` is `ι`-pure of weight
zero on every representation of `J`. -/
theorem isIotaPure_zero_of_forall_exists_isIotaPure (h : IsEllipticIn σ.range N)
    (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ β : ℝ, ∀ μ : k,
        End.HasEigenvalue (τ.toRepresentation g) μ → IsIotaPure ι q β μ)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue μ) :
    IsIotaPure ι q 0 μ :=
  isIotaPure_zero_of_forall_range_le_levi_imp_eq_trivialCocharacter
    (fun _ ↦ h.eq_trivialCocharacter_of_le_levi hZ) hV hss hg hμ

/-- **Ellipticity forces the real part to vanish.** Under the hypotheses of
`Subgroup.IsEllipticIn.isIotaPure_zero_of_forall_exists_isIotaPure`, if a conjugate of the
semisimple part of `σ g` has real part `ν` along a closed diagonalizable subgroup of `J`, then
`ν = 0`. -/
theorem eq_zero_of_hasRealPart_of_forall_exists_isIotaPure (h : IsEllipticIn σ.range N)
    (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ β : ℝ, ∀ μ : k,
        End.HasEigenvalue (τ.toRepresentation g) μ → IsIotaPure ι q β μ)
    {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)
    {x : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}
    (hν : DiagonalizableGroup.HasRealPart ι q π (x * Point.semisimplePart k H k (σ g) * x⁻¹) ν) :
    ν = 0 := by
  have := hV.finite
  refine (hν.forall_isIotaPure_zero_iff_eq_zero
    (hV.closure_setOf_weightSpace_ne_bot_eq_top hπ)).mp fun μ hμ ↦ ?_
  exact h.isIotaPure_zero_of_forall_exists_isIotaPure hZ hV hss hg
    ((hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff _ _ _ x).mp hμ)

end Iota

section WeilNumber

variable [Algebra ℚ k] {q : ℝ} {X : Type*} {Φ : X → Γ} {d : X → ℕ+}

/-- **Ellipticity implies purity of weight zero.** Let the image of `σ` be elliptic in the subgroup
`N` of finite index in `J(k)`, and let only finitely many points of `N` be central in `J(k)`. Let
`V` be a faithful representation of `J` with `V ∘ σ` semisimple, such that each irreducible
subrepresentation of `V ∘ σ` is the twist by a character of a representation that is pure of weight
zero at every `Φ x`, relative to `q ^ d x`. Then every finite-dimensional representation of `J` is
pure of weight zero at every `σ (Φ x)`. -/
theorem isPure_zero_of_forall_isPure_zero_charTwist [FiniteDimensional k V]
    (h : IsEllipticIn σ.range N) (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N)) (hq : 1 < q)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hΦ : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ χ : Γ →* kˣ,
        ∀ x, IsPure (q ^ (d x : ℕ)) 0 (Representation.charTwist χ⁻¹ τ.toRepresentation (Φ x)))
    (x : X) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsPure (q ^ (d x : ℕ)) 0 (Comodule.basePointsRepresentation (R := k) (H := H) M (σ (Φ x))) :=
  HopfAlgebra.isPure_zero_of_forall_isPure_zero_charTwist hq
    (fun _ ↦ h.eq_trivialCocharacter_of_le_levi hZ) hV hss hΦ x M

end WeilNumber

end IsEllipticIn

end Subgroup
