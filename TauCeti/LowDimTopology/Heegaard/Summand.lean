/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.MinusDifferential

/-!
# The summands of the Heegaard Floer complexes indexed by `ε`-classes

Let `(Σ, α, β, z)` be a pointed Heegaard diagram of a closed `3`-manifold `Y`. Ozsváth and Szabó
attach to two generators `x`, `y` a class `ε(x, y) ∈ H₁(Y; ℤ)`
(`TauCeti.HeegaardRegionSystem.epsilon`), and show that the spin^c structures of the generators
differ by its Poincaré dual, `s_z(y) - s_z(x) = PD(ε(x, y))`. A domain, and so a holomorphic disk,
can only connect generators with `ε(x, y) = 0`. Consequently each Heegaard Floer chain complex is
the direct sum of the subcomplexes spanned by the generators of one spin^c structure, and its
homology splits accordingly.

This file develops that splitting for the incidence data `TauCeti.HeegaardRegionSystem`. The
relation `ε(x, y) = 0` is an equivalence relation on generators (`epsilonSetoid`), since `ε` is
additive along chains of generators, and its classes are the **`ε`-classes**
`TauCeti.HeegaardRegionSystem.EpsilonClass`. Two generators lie in the same `ε`-class exactly
when some domain connects them
(`TauCeti.HeegaardRegionSystem.epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween`). On an
actual diagram the `ε`-classes are the spin^c structures that are represented by generators. A
spin^c structure need not be represented by any generator of a given diagram, so the `ε`-classes
of a diagram are in general fewer than the spin^c structures of `Y`; they are not a definition of
the spin^c structures.

The difference `ε(x, y)` only depends on the `ε`-classes of `x` and `y`, and descends to a
difference `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon c d` of classes, valued in the group
`TauCeti.HeegaardRegionSystem.CurveHomology`. It vanishes exactly when `c = d`, and it is additive,
`c.epsilon d + d.epsilon e = c.epsilon e`. So after choosing one class `c₀`, the map
`d ↦ c₀.epsilon d` embeds the `ε`-classes into `CurveHomology`, the combinatorial shadow of the
affine action of `H₁(Y; ℤ) ≅ H²(Y; ℤ)` on the spin^c structures.

For a ring `R`, the chains supported on the generators of one class `c` form the submodule
`TauCeti.HeegaardRegionSystem.epsilonSummand R c` of the free module on generators, and the free
module is the internal direct sum of these summands
(`TauCeti.HeegaardRegionSystem.isInternal_epsilonSummand`). The hat, minus and infinity
differentials count domains, so their coefficients vanish between generators of different classes
(`TauCeti.HeegaardRegionSystem.epsilonClass_eq_of_hatCoefficient_ne_zero`,
`TauCeti.HeegaardRegionSystem.epsilonClass_eq_of_minusCoefficient_ne_zero`). Hence each of them
maps every summand to itself and commutes with the projection of a chain onto a summand
(`TauCeti.HeegaardRegionSystem.hatDifferential_filter`,
`TauCeti.HeegaardRegionSystem.minusDifferential_filter`,
`TauCeti.HeegaardRegionSystem.infinityDifferential_filter`): the complexes `CF̂`, `CF⁻` and
`CF^∞` are the direct sums of their summands over the `ε`-classes.

The compatibility of the `ε`-classes with stabilization and with adding a basepoint is in
`TauCeti.LowDimTopology.Heegaard.Stabilization.Summand` and
`TauCeti.LowDimTopology.Heegaard.AddBasepoint.Summand`, and the `ε`-classes of the genus-one
diagram of a lens space are counted in `TauCeti.LowDimTopology.Heegaard.LensSpace.Summand`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.EpsilonClass`: the classes of generators under `ε(x, y) = 0`.
* `TauCeti.HeegaardRegionSystem.epsilonClass`: the class of a generator.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.lift`: a function on generators that is constant on
  `ε`-classes, as a function on classes.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.equivOfSurjective`: the identification of the
  `ε`-classes of two diagrams by a map of generators that preserves and reflects classes.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.embedding`: the embedding of the `ε`-classes of one
  diagram into those of another by such a map, not necessarily meeting every class.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon`: the difference `ε` of two classes.
* `TauCeti.HeegaardRegionSystem.epsilonSummand`: the chains supported on one class.
* `TauCeti.HeegaardRegionSystem.epsilonProjection`: the projection of a chain onto the summand of
  one class.

## Main results

* `TauCeti.HeegaardRegionSystem.epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween`: two
  generators lie in the same class exactly when a domain connects them.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_eq_zero_iff`,
  `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_right_injective`: the difference of classes
  vanishes only on equal classes, and the classes embed into `CurveHomology`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_eq_epsilonClass_iff_of_epsilon_eq`,
  `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_embedding`: a map of generators along which
  an injective homomorphism of curve homology groups carries `ε(x, y)` to `ε(f x, f y)` preserves
  and reflects the `ε`-classes, and the induced embedding of classes transports their differences.
* `TauCeti.HeegaardRegionSystem.isInternal_epsilonSummand`: the chain group is the internal direct
  sum of the summands.
* `TauCeti.HeegaardRegionSystem.hatDifferential_mem_epsilonSummand`,
  `TauCeti.HeegaardRegionSystem.minusDifferential_mem_epsilonSummand`,
  `TauCeti.HeegaardRegionSystem.infinityDifferential_mem_epsilonSummand`: the differentials
  preserve the summands.
* `TauCeti.HeegaardRegionSystem.hatDifferential_filter`,
  `TauCeti.HeegaardRegionSystem.minusDifferential_filter`,
  `TauCeti.HeegaardRegionSystem.infinityDifferential_filter`: the differentials commute with the
  projections onto the summands.
* `TauCeti.HeegaardRegionSystem.epsilonProjection_comp_hatDifferential`: the same for the hat
  differential, as an identity of linear maps.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (Definition 2.11 of `ε(x, y)`,
  Proposition 2.15 and Lemma 2.19) and §4 (the splitting of the chain complexes along spin^c
  structures).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section EpsilonClass

/-- The relation `ε(x, y) = 0` on the generators of a Heegaard diagram. It is an equivalence
relation since `ε(x, x) = 0`, `ε(y, x) = -ε(x, y)` and `ε(x, y) + ε(y, w) = ε(x, w)`. -/
def epsilonSetoid : Setoid H.Generator where
  r x y := H.epsilon x y = 0
  iseqv :=
    { refl := H.epsilon_self
      symm := fun {x y} h => by rw [← neg_epsilon, h, neg_zero]
      trans := fun {x y w} h₁ h₂ => by rw [← H.epsilon_add_epsilon x y w, h₁, h₂, add_zero] }

/-- The **`ε`-classes** of generators: the classes of the relation `ε(x, y) = 0`. On an actual
diagram these are the spin^c structures represented by generators. -/
def EpsilonClass : Type u :=
  Quotient H.epsilonSetoid

/-- The `ε`-class of a generator. -/
def epsilonClass (x : H.Generator) : H.EpsilonClass :=
  Quotient.mk H.epsilonSetoid x

variable {H} in
/-- The relation of `epsilonSetoid` is `ε(x, y) = 0`. -/
theorem epsilonSetoid_apply {x y : H.Generator} : H.epsilonSetoid x y ↔ H.epsilon x y = 0 :=
  Iff.rfl

instance : Finite H.EpsilonClass :=
  inferInstanceAs (Finite (Quotient H.epsilonSetoid))

variable {H} {x y : H.Generator}

/-- Two generators lie in the same `ε`-class exactly when `ε(x, y) = 0`. -/
theorem epsilonClass_eq_epsilonClass_iff :
    H.epsilonClass x = H.epsilonClass y ↔ H.epsilon x y = 0 :=
  Quotient.eq

/-- Two generators lie in the same `ε`-class exactly when some domain connects them. -/
theorem epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween :
    H.epsilonClass x = H.epsilonClass y ↔ ∃ D, H.IsDomainBetween x y D := by
  rw [epsilonClass_eq_epsilonClass_iff, epsilon_eq_zero_iff]

/-- Generators joined by a domain lie in the same `ε`-class. -/
theorem IsDomainBetween.epsilonClass_eq {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff.mpr hD.epsilon_eq_zero

variable (H) in
/-- Every `ε`-class is the class of a generator. -/
theorem epsilonClass_surjective : Function.Surjective H.epsilonClass :=
  Quotient.mk_surjective

/-- Induction on `ε`-classes: a property of all classes of generators holds for all classes. -/
@[elab_as_elim]
theorem EpsilonClass.ind {motive : H.EpsilonClass → Prop} (h : ∀ x, motive (H.epsilonClass x))
    (c : H.EpsilonClass) : motive c :=
  Quotient.ind h c

/-- A function on generators that is constant on `ε`-classes descends to the `ε`-classes. -/
def EpsilonClass.lift {β : Sort*} (f : H.Generator → β)
    (hf : ∀ x y, H.epsilonClass x = H.epsilonClass y → f x = f y) : H.EpsilonClass → β :=
  Quotient.lift f fun x y h => hf x y (Quotient.sound h)

/-- The descended function takes the value `f x` on the class of `x`. -/
@[simp]
theorem EpsilonClass.lift_epsilonClass {β : Sort*} (f : H.Generator → β)
    (hf : ∀ x y, H.epsilonClass x = H.epsilonClass y → f x = f y) (x : H.Generator) :
    EpsilonClass.lift f hf (H.epsilonClass x) = f x :=
  (rfl)

section Equiv

variable {n' : ℕ} {Point' Region' Basepoint' : Type*}
  {H' : HeegaardRegionSystem n' Point' Region' Basepoint'}

/-- A map of generators that preserves and reflects lying in the same `ε`-class embeds the
`ε`-classes of the first diagram into those of the second. -/
def EpsilonClass.embedding (f : H.Generator → H'.Generator)
    (hf : ∀ x y, H'.epsilonClass (f x) = H'.epsilonClass (f y) ↔
      H.epsilonClass x = H.epsilonClass y) : H.EpsilonClass ↪ H'.EpsilonClass where
  toFun := EpsilonClass.lift (H'.epsilonClass ∘ f) fun x y => (hf x y).mpr
  inj' c d := by
    induction c using EpsilonClass.ind with
    | h x =>
      induction d using EpsilonClass.ind with
      | h y => exact (hf x y).mp

/-- The embedding sends the class of `x` to the class of `f x`. -/
@[simp]
theorem EpsilonClass.embedding_epsilonClass (f : H.Generator → H'.Generator)
    (hf : ∀ x y, H'.epsilonClass (f x) = H'.epsilonClass (f y) ↔
      H.epsilonClass x = H.epsilonClass y) (x : H.Generator) :
    EpsilonClass.embedding f hf (H.epsilonClass x) = H'.epsilonClass (f x) :=
  (rfl)

/-- A map of generators that preserves and reflects lying in the same `ε`-class, and meets every
`ε`-class of the target, identifies the `ε`-classes of the two diagrams. -/
noncomputable def EpsilonClass.equivOfSurjective (f : H.Generator → H'.Generator)
    (hf : ∀ x y, H'.epsilonClass (f x) = H'.epsilonClass (f y) ↔
      H.epsilonClass x = H.epsilonClass y)
    (hs : Function.Surjective (H'.epsilonClass ∘ f)) : H.EpsilonClass ≃ H'.EpsilonClass :=
  Equiv.ofBijective (EpsilonClass.embedding f hf)
    ⟨(EpsilonClass.embedding f hf).injective, fun c =>
      (hs c).elim fun x hx => ⟨H.epsilonClass x, hx⟩⟩

/-- The identification sends the class of `x` to the class of `f x`. -/
@[simp]
theorem EpsilonClass.equivOfSurjective_epsilonClass (f : H.Generator → H'.Generator)
    (hf : ∀ x y, H'.epsilonClass (f x) = H'.epsilonClass (f y) ↔
      H.epsilonClass x = H.epsilonClass y)
    (hs : Function.Surjective (H'.epsilonClass ∘ f)) (x : H.Generator) :
    EpsilonClass.equivOfSurjective f hf hs (H.epsilonClass x) = H'.epsilonClass (f x) :=
  (rfl)

end Equiv

variable (H) in
/-- The difference `ε(c, d) ∈ CurveHomology` of two `ε`-classes: the class `ε(x, y)` of any
generators `x` of `c` and `y` of `d`. -/
noncomputable def EpsilonClass.epsilon (c d : H.EpsilonClass) : H.CurveHomology :=
  Quotient.lift₂ H.epsilon (fun x₁ y₁ x₂ y₂ (hx : H.epsilon x₁ x₂ = 0)
      (hy : H.epsilon y₁ y₂ = 0) => by
    rw [← H.epsilon_add_epsilon x₂ x₁ y₂, ← H.epsilon_add_epsilon x₁ y₁ y₂, ← neg_epsilon x₁ x₂,
      hx, hy, neg_zero, zero_add, add_zero]) c d

namespace EpsilonClass

variable {c d e : H.EpsilonClass}

/-- The difference of the classes of `x` and `y` is `ε(x, y)`. -/
@[simp]
theorem epsilon_epsilonClass (x y : H.Generator) :
    EpsilonClass.epsilon H (H.epsilonClass x) (H.epsilonClass y) = H.epsilon x y :=
  (rfl)

/-- The difference of a class with itself vanishes. -/
@[simp]
theorem epsilon_self (c : H.EpsilonClass) : EpsilonClass.epsilon H c c = 0 := by
  induction c using EpsilonClass.ind with
  | h x => simp

/-- Differences of classes add: `ε(c, d) + ε(d, e) = ε(c, e)`. -/
@[simp]
theorem epsilon_add_epsilon (c d e : H.EpsilonClass) :
    EpsilonClass.epsilon H c d + EpsilonClass.epsilon H d e = EpsilonClass.epsilon H c e := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y =>
      induction e using EpsilonClass.ind with
      | h w => simp

/-- Exchanging the classes negates their difference. -/
@[simp]
theorem neg_epsilon (c d : H.EpsilonClass) :
    -EpsilonClass.epsilon H c d = EpsilonClass.epsilon H d c :=
  neg_eq_of_add_eq_zero_right (by rw [epsilon_add_epsilon, epsilon_self])

/-- The difference of two classes vanishes exactly when they are equal. -/
@[simp]
theorem epsilon_eq_zero_iff : EpsilonClass.epsilon H c d = 0 ↔ c = d := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y => rw [epsilon_epsilonClass, epsilonClass_eq_epsilonClass_iff]

/-- Two classes have the same difference from a third one only if they are equal: after choosing
a class `c`, the map `d ↦ ε(c, d)` embeds the `ε`-classes into `CurveHomology`. -/
theorem epsilon_right_injective (c : H.EpsilonClass) :
    Function.Injective (EpsilonClass.epsilon H c) := fun d e h => by
  rw [← epsilon_eq_zero_iff, ← epsilon_add_epsilon d c e, ← neg_epsilon c d, h, neg_add_cancel]

/-- The difference to a fixed class determines the class. -/
theorem epsilon_left_injective (d : H.EpsilonClass) :
    Function.Injective (EpsilonClass.epsilon H · d) := fun c e h => by
  simp only at h
  rw [← neg_epsilon, ← neg_epsilon d e, neg_inj] at h
  exact epsilon_right_injective d h

end EpsilonClass

section Transport

variable {n' : ℕ} {Point' Region' Basepoint' : Type*}
  {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {f : H.Generator → H'.Generator}

/-- A map of generators along which an injective homomorphism of curve homology groups carries
`ε(x, y)` to `ε(f x, f y)` preserves and reflects lying in the same `ε`-class. -/
theorem epsilonClass_eq_epsilonClass_iff_of_epsilon_eq {F : Type*}
    [FunLike F H.CurveHomology H'.CurveHomology]
    [AddMonoidHomClass F H.CurveHomology H'.CurveHomology] {φ : F} (hφ : Function.Injective φ)
    (hf : ∀ x y, H'.epsilon (f x) (f y) = φ (H.epsilon x y)) :
    H'.epsilonClass (f x) = H'.epsilonClass (f y) ↔ H.epsilonClass x = H.epsilonClass y := by
  rw [epsilonClass_eq_epsilonClass_iff, epsilonClass_eq_epsilonClass_iff, hf, map_eq_zero_iff _ hφ]

namespace EpsilonClass

/-- **Transport of the differences of `ε`-classes.** If a map `φ` of curve homology groups carries
`ε(x, y)` to `ε(f x, f y)`, then it carries the difference of two classes to the difference of
their images under the embedding induced by `f`. -/
theorem epsilon_embedding
    (hf : ∀ x y, H'.epsilonClass (f x) = H'.epsilonClass (f y) ↔
      H.epsilonClass x = H.epsilonClass y)
    {φ : H.CurveHomology → H'.CurveHomology}
    (hφ : ∀ x y, H'.epsilon (f x) (f y) = φ (H.epsilon x y)) (c d : H.EpsilonClass) :
    EpsilonClass.epsilon H' (EpsilonClass.embedding f hf c) (EpsilonClass.embedding f hf d) =
      φ (EpsilonClass.epsilon H c d) := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y => exact hφ x y

/-- **Transport of the differences of `ε`-classes** under the identification induced by a map of
generators meeting every class. -/
theorem epsilon_equivOfSurjective
    (hf : ∀ x y, H'.epsilonClass (f x) = H'.epsilonClass (f y) ↔
      H.epsilonClass x = H.epsilonClass y)
    (hs : Function.Surjective (H'.epsilonClass ∘ f)) {φ : H.CurveHomology → H'.CurveHomology}
    (hφ : ∀ x y, H'.epsilon (f x) (f y) = φ (H.epsilon x y)) (c d : H.EpsilonClass) :
    EpsilonClass.epsilon H' (EpsilonClass.equivOfSurjective f hf hs c)
        (EpsilonClass.equivOfSurjective f hf hs d) =
      φ (EpsilonClass.epsilon H c d) :=
  epsilon_embedding hf hφ c d

end EpsilonClass

end Transport

end EpsilonClass

section Summand

variable (R : Type*) [Semiring R]

/-- The summand of the chain group on generators spanned by the generators of the `ε`-class `c`:
the chains supported on `c`. -/
@[expose] def epsilonSummand (c : H.EpsilonClass) : Submodule R (H.Generator →₀ R) :=
  Finsupp.supported R R {x | H.epsilonClass x = c}

variable {H R}

/-- The summand of `c` is the submodule of chains supported on the generators of `c`. -/
theorem epsilonSummand_eq_supported (c : H.EpsilonClass) :
    H.epsilonSummand R c = Finsupp.supported R R {x | H.epsilonClass x = c} :=
  (rfl)

/-- A chain lies in the summand of `c` exactly when it vanishes on the generators outside `c`. -/
theorem mem_epsilonSummand_iff {c : H.EpsilonClass} {v : H.Generator →₀ R} :
    v ∈ H.epsilonSummand R c ↔ ∀ x, H.epsilonClass x ≠ c → v x = 0 :=
  Finsupp.mem_supported' R v

/-- A generator lies in the summand of its class. -/
theorem single_mem_epsilonSummand (x : H.Generator) (a : R) :
    Finsupp.single x a ∈ H.epsilonSummand R (H.epsilonClass x) :=
  Finsupp.single_mem_supported R a rfl

variable (H R)

/-- The summands of distinct `ε`-classes are independent. -/
theorem iSupIndep_epsilonSummand : iSupIndep (H.epsilonSummand R) := fun c =>
  (Finsupp.disjoint_supported_supported (s := {x | H.epsilonClass x = c})
    (t := {x | H.epsilonClass x ≠ c}) (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ h₁)).mono_right
    (iSup₂_le fun d hd =>
      Finsupp.supported_mono fun _ hx => (hx : H.epsilonClass _ = d).trans_ne hd)

/-- The summands span the chain group. -/
theorem iSup_epsilonSummand : ⨆ c, H.epsilonSummand R c = ⊤ := by
  simp_rw [epsilonSummand]
  rw [← Finsupp.supported_iUnion,
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨H.epsilonClass x, rfl⟩, Finsupp.supported_univ]

/-- **The splitting of the chain group along `ε`-classes.** The free module on generators is the
internal direct sum of the summands spanned by the `ε`-classes. -/
theorem isInternal_epsilonSummand (R : Type*) [Ring R] [DecidableEq H.EpsilonClass] :
    DirectSum.IsInternal (H.epsilonSummand R) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (H.iSupIndep_epsilonSummand R)
    (H.iSup_epsilonSummand R)

section Projection

variable (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M] [DecidableEq H.EpsilonClass]

/-- The projection of the chains with coefficients in `M` onto the summand of the `ε`-class `c`:
it keeps the terms of a chain on the generators of `c` and discards the others. It is
`Finsupp.restrictDom` to these generators, followed by the inclusion of the chains supported on
them. -/
noncomputable def epsilonProjection (c : H.EpsilonClass) :
    (H.Generator →₀ M) →ₗ[S] H.Generator →₀ M :=
  (Finsupp.supported M S {x | H.epsilonClass x = c}).subtype ∘ₗ
    Finsupp.restrictDom M S {x | H.epsilonClass x = c}

variable {H S M}

@[simp]
theorem epsilonProjection_apply (c : H.EpsilonClass) (v : H.Generator →₀ M) :
    H.epsilonProjection S M c v = v.filter fun x => H.epsilonClass x = c :=
  Finsupp.restrictDom_apply _ v

/-- The projection onto the summand of `c` fixes the chains supported on `c`. -/
theorem epsilonProjection_eq_self_iff {c : H.EpsilonClass} {v : H.Generator →₀ M} :
    H.epsilonProjection S M c v = v ↔ ∀ x, H.epsilonClass x ≠ c → v x = 0 := by
  rw [epsilonProjection_apply, Finsupp.filter_eq_self_iff]
  exact forall_congr' fun x => not_imp_comm

/-- The projections onto the summands are idempotent. -/
theorem epsilonProjection_epsilonProjection (c : H.EpsilonClass) (v : H.Generator →₀ M) :
    H.epsilonProjection S M c (H.epsilonProjection S M c v) = H.epsilonProjection S M c v :=
  congr(((Finsupp.supported M S {x | H.epsilonClass x = c}).subtype
    ($(Finsupp.restrictDom_comp_subtype (M := M) (R := S) {x | H.epsilonClass x = c})
      (Finsupp.restrictDom M S {x | H.epsilonClass x = c} v))))

variable (S) in
/-- The projection onto the summand of `c` lands in the summand of `c`. -/
theorem epsilonProjection_mem_epsilonSummand (c : H.EpsilonClass) (v : H.Generator →₀ S) :
    H.epsilonProjection S S c v ∈ H.epsilonSummand S c :=
  (Finsupp.restrictDom S S {x | H.epsilonClass x = c} v).property

variable (S) in
/-- **The projection onto the summand of `c` has image the summand of `c`.** -/
theorem range_epsilonProjection (c : H.EpsilonClass) :
    LinearMap.range (H.epsilonProjection S S c) = H.epsilonSummand S c := by
  rw [epsilonProjection, LinearMap.range_comp, Finsupp.range_restrictDom, Submodule.map_top,
    Submodule.range_subtype, epsilonSummand_eq_supported]

/-- The projection onto the summand of `c` fixes exactly the chains of the summand of `c`. -/
theorem epsilonProjection_eq_self_iff_mem {c : H.EpsilonClass} {v : H.Generator →₀ S} :
    H.epsilonProjection S S c v = v ↔ v ∈ H.epsilonSummand S c :=
  epsilonProjection_eq_self_iff.trans mem_epsilonSummand_iff.symm

/-- The projections onto the summands of distinct classes are orthogonal. -/
theorem epsilonProjection_epsilonProjection_of_ne {c d : H.EpsilonClass} (h : c ≠ d)
    (v : H.Generator →₀ M) :
    H.epsilonProjection S M c (H.epsilonProjection S M d v) = 0 := by
  ext x
  by_cases hx : H.epsilonClass x = c
  · simp [hx, h]
  · simp [hx]

/-- The projections onto the summands add up to the identity. -/
theorem sum_epsilonProjection [Fintype H.EpsilonClass] (v : H.Generator →₀ M) :
    ∑ c, H.epsilonProjection S M c v = v := by
  ext x
  simp [Finsupp.filter_apply]

/-- The projections onto the summands add up to the identity map. -/
theorem sum_epsilonProjection_eq_id [Fintype H.EpsilonClass] :
    ∑ c, H.epsilonProjection S M c = LinearMap.id :=
  LinearMap.ext fun v => (LinearMap.sum_apply _ _ v).trans (sum_epsilonProjection v)

end Projection

end Summand

section Differentials

variable {H} [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {x y : H.Generator}

/-- The hat differential only counts domains, so its coefficients vanish between generators of
different `ε`-classes. -/
theorem epsilonClass_eq_of_hatCoefficient_ne_zero (h : H.hatCoefficient χ x y ≠ 0) :
    H.epsilonClass x = H.epsilonClass y := by
  obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero h
  exact (mem_hatDomains_iff.mp hD).1.epsilonClass_eq

/-- The hat differential maps the summand of each `ε`-class to itself. -/
theorem hatDifferential_mem_epsilonSummand {c : H.EpsilonClass} {v : H.Generator →₀ ZMod 2}
    (hv : v ∈ H.epsilonSummand (ZMod 2) c) :
    H.hatDifferential χ v ∈ H.epsilonSummand (ZMod 2) c :=
  hatDifferential_mem_supported
    (fun _ hx _ h => (epsilonClass_eq_of_hatCoefficient_ne_zero h).symm.trans hx) hv

/-- **The splitting of `CF̂` along `ε`-classes.** The hat differential commutes with the
projection of a chain onto the summand of each `ε`-class. -/
theorem hatDifferential_filter [DecidableEq H.EpsilonClass] (c : H.EpsilonClass)
    (v : H.Generator →₀ ZMod 2) :
    H.hatDifferential χ (v.filter fun x => H.epsilonClass x = c) =
      (H.hatDifferential χ v).filter fun y => H.epsilonClass y = c :=
  Finsupp.filter_of_apply_eq_sum hatDifferential_apply
    (fun _ _ h => by rw [epsilonClass_eq_of_hatCoefficient_ne_zero h]) v

/-- The projection of `CF̂` onto the summand of an `ε`-class commutes with the hat
differential. -/
theorem epsilonProjection_comp_hatDifferential [DecidableEq H.EpsilonClass] (c : H.EpsilonClass) :
    H.epsilonProjection (ZMod 2) (ZMod 2) c ∘ₗ H.hatDifferential χ =
      H.hatDifferential χ ∘ₗ H.epsilonProjection (ZMod 2) (ZMod 2) c :=
  LinearMap.ext fun v => by simp [hatDifferential_filter]

variable [Fintype Basepoint]

/-- The minus differential only counts domains, so its coefficients vanish between generators of
different `ε`-classes. -/
theorem epsilonClass_eq_of_minusCoefficient_ne_zero (h : H.minusCoefficient χ x y ≠ 0) :
    H.epsilonClass x = H.epsilonClass y := by
  by_contra hne
  exact h (minusCoefficient_eq_zero_of_minusDomains_eq_empty
    (Set.eq_empty_of_forall_notMem fun _ hD => hne (mem_minusDomains_iff.mp hD).1.epsilonClass_eq))

/-- The minus differential maps the summand of each `ε`-class to itself. -/
theorem minusDifferential_mem_epsilonSummand {c : H.EpsilonClass}
    {v : H.Generator →₀ (ZMod 2)[X]} (hv : v ∈ H.epsilonSummand (ZMod 2)[X] c) :
    H.minusDifferential χ v ∈ H.epsilonSummand (ZMod 2)[X] c :=
  Finsupp.mem_supported_of_apply_eq_sum minusDifferential_apply
    (fun _ hx _ h => (epsilonClass_eq_of_minusCoefficient_ne_zero h).symm.trans hx) hv

/-- **The splitting of `CF⁻` along `ε`-classes.** The minus differential commutes with the
projection of a chain onto the summand of each `ε`-class. -/
theorem minusDifferential_filter [DecidableEq H.EpsilonClass] (c : H.EpsilonClass)
    (v : H.Generator →₀ (ZMod 2)[X]) :
    H.minusDifferential χ (v.filter fun x => H.epsilonClass x = c) =
      (H.minusDifferential χ v).filter fun y => H.epsilonClass y = c :=
  Finsupp.filter_of_apply_eq_sum minusDifferential_apply
    (fun _ _ h => by rw [epsilonClass_eq_of_minusCoefficient_ne_zero h]) v

/-- The coefficients of the infinity differential, the minus coefficients read as Laurent
polynomials, vanish between generators of different `ε`-classes. -/
private theorem epsilonClass_eq_of_toLaurent_minusCoefficient_ne_zero
    (h : toLaurent (H.minusCoefficient χ x y) ≠ 0) : H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_of_minusCoefficient_ne_zero fun h' => h (by rw [h', map_zero])

/-- The infinity differential maps the summand of each `ε`-class to itself. -/
theorem infinityDifferential_mem_epsilonSummand {c : H.EpsilonClass}
    {v : H.Generator →₀ (ZMod 2)[T;T⁻¹]} (hv : v ∈ H.epsilonSummand (ZMod 2)[T;T⁻¹] c) :
    H.infinityDifferential χ v ∈ H.epsilonSummand (ZMod 2)[T;T⁻¹] c :=
  Finsupp.mem_supported_of_apply_eq_sum infinityDifferential_apply
    (fun _ hx _ h => (epsilonClass_eq_of_toLaurent_minusCoefficient_ne_zero h).symm.trans hx) hv

/-- **The splitting of `CF^∞` along `ε`-classes.** The infinity differential commutes with the
projection of a chain onto the summand of each `ε`-class. -/
theorem infinityDifferential_filter [DecidableEq H.EpsilonClass] (c : H.EpsilonClass)
    (v : H.Generator →₀ (ZMod 2)[T;T⁻¹]) :
    H.infinityDifferential χ (v.filter fun x => H.epsilonClass x = c) =
      (H.infinityDifferential χ v).filter fun y => H.epsilonClass y = c :=
  Finsupp.filter_of_apply_eq_sum infinityDifferential_apply
    (fun _ _ h => by rw [epsilonClass_eq_of_toLaurent_minusCoefficient_ne_zero h]) v

end Differentials

end HeegaardRegionSystem

end TauCeti
