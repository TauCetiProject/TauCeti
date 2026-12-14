/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The first cohomology of a lattice quotient

Let `L` be a discrete additive subgroup of a simply connected topological additive commutative
group `E`, for instance a lattice in a finite-dimensional real or complex vector space, and let
`E / L` be the orbit space `AddAction.orbitRel.Quotient L E`. For every abelian group `M`, the
first singular cohomology group of `E / L` with coefficients in `M` is the group of homomorphisms
`L → M` (`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv`): the universal coefficient theorem
in degree one identifies `H¹(E / L; M)` with `Hom(H₁(E / L; ℤ), M)`
(`TopCat.singularKroneckerEquivOne`), and `H₁(E / L; ℤ)` is `L`
(`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`).

For `M = ℤ / 2`, the classes of `H¹(E / L; ℤ / 2)` are thus the characters `L → ℤ / 2`, the
holonomies of the flat real lines over `E / L`: on a torus `C = ℂ / Λ`, these are the sign
characters `π₁(C) → {±1}` of `C`, by which the normal operator of a square-zero torus is twisted.

The class corresponding to `χ : L → M` takes the value `χ (Γ 1 - Γ 0)` on the homology class of a
loop with lift `Γ`
(`AddSubgroup.singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm_loopClass`).
The identification is natural: pulling a class back along a continuous map of quotients induced by
a continuous additive map `f : E → E'` carrying `L` into `L'` composes its homomorphism with the
restriction of `f` to the lattices
(`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap`). For `E = E'`,
`f = id` and `L' ≤ L`, this describes the pullback of classes to the covering `E / L' → E / L` as
the restriction of homomorphisms from `L` to `L'`
(`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le`). For a lattice of
finite rank `r`, `H¹(E / L; M)` has `Nat.card M ^ r` elements
(`AddSubgroup.natCard_orbitRelQuotient_singularCohomology_one`).

Singular chains with integer coefficients are defined on spaces in the lowest universe, so `E` is a
type in `Type`.

## Main declarations

* `AddSubgroup.orbitRelQuotientFirstCohomologyEquiv`: the isomorphism `H¹(E / L; M) ≃+ (L →+ M)`.
* `AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_apply`: its value at `l ∈ L` is the Kronecker
  pairing with the homology class corresponding to `l`.
* `AddSubgroup.singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm_loopClass`: the class of
  a homomorphism evaluated on a loop is the homomorphism evaluated on its period displacement.
* `AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap`: naturality in
  lattice-preserving maps.
* `AddSubgroup.apply_mem_of_orbitRelQuotient_mk`: an additive map inducing a map of orbit spaces
  carries the lattices into each other.
* `AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le`: pullback to a
  covering restricts homomorphisms to the sublattice.
* `AddSubgroup.natCard_orbitRelQuotient_singularCohomology_one`: the order of `H¹(E / L; M)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.2 (universal coefficients) and Theorem 2A.1 (Hurewicz in degree one).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology unitInterval TauCeti TauCeti.HurewiczOne

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

namespace AddSubgroup

/-- A map `φ : E / L → E' / L'` of orbit spaces induced by an additive map `f : E → E'` forces `f`
to carry `L` into `L'`: for `l ∈ L`, `f l` and `f 0 = 0` have the same image `φ [l] = φ [0]`. -/
theorem apply_mem_of_orbitRelQuotient_mk {E E' : Type*} [AddGroup E] [AddGroup E']
    {L : AddSubgroup E} {L' : AddSubgroup E'} (f : E →+ E')
    (φ : AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient L' E')
    (hφ : ∀ v, φ (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L' E') (f v))
    {l : E} (hl : l ∈ L) : f l ∈ L' := by
  have h : _root_.Quotient.mk (AddAction.orbitRel L E) l = _root_.Quotient.mk _ 0 :=
    Quotient.sound (AddAction.orbitRel_apply.mpr (AddAction.mem_orbit_iff.mpr ⟨⟨l, hl⟩, by simp⟩))
  obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp
    (Quotient.exact ((hφ l).symm.trans ((congrArg φ h).trans (hφ 0)))))
  rw [← hg, map_zero, AddSubgroup.vadd_def, vadd_eq_add, add_zero]
  exact g.property

variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [SimplyConnectedSpace E] (L : AddSubgroup E) [DiscreteTopology L] (M : ModuleCat.{0} ℤ)

/-- `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`, on the first homology written as a value of
the singular homology functor, the source of the Kronecker map. -/
private def firstHomologyEquiv :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj
      (TopCat.of (AddAction.orbitRel.Quotient L E)) ≃ₗ[ℤ] L :=
  L.orbitRelQuotientFirstHomologyEquiv

/-- **The first cohomology of a lattice quotient.** For a discrete additive subgroup `L` of a
simply connected topological additive commutative group `E` and an abelian group `M`, the first
singular cohomology group `H¹(E / L; M)` is the group of homomorphisms `L → M`: a class is sent to
its Kronecker pairing with the first homology `H₁(E / L; ℤ) = L`. -/
def orbitRelQuotientFirstCohomologyEquiv :
    (TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1
      ≃+ (L →+ M) where
  toFun α := (((TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1 α).hom ∘ₗ
    (firstHomologyEquiv L).symm.toLinearMap).toAddMonoidHom
  invFun χ := ((TopCat.of (AddAction.orbitRel.Quotient L E)).singularKroneckerEquivOne M).symm
    (ModuleCat.ofHom (intLinearMapAddEquivAddMonoidHom.symm χ ∘ₗ
      (firstHomologyEquiv L).toLinearMap))
  left_inv α := ((TopCat.of (AddAction.orbitRel.Quotient L E)).singularKroneckerEquivOne
      M).injective <| by
    refine (LinearEquiv.apply_symm_apply _ _).trans ?_
    rw [TopCat.singularKroneckerEquivOne_apply]
    ext c
    exact (intLinearMapAddEquivAddMonoidHom_symm_apply_apply _ _).trans
      (congrArg ((TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1 α).hom
        ((firstHomologyEquiv L).symm_apply_apply c))
  right_inv χ := by
    ext l
    have h := congr(ModuleCat.Hom.hom $(LinearEquiv.apply_symm_apply
      ((TopCat.of (AddAction.orbitRel.Quotient L E)).singularKroneckerEquivOne M)
      (ModuleCat.ofHom (intLinearMapAddEquivAddMonoidHom.symm χ ∘ₗ
        (firstHomologyEquiv L).toLinearMap)))
      ((firstHomologyEquiv L).symm l))
    rw [TopCat.singularKroneckerEquivOne_apply] at h
    exact h.trans ((intLinearMapAddEquivAddMonoidHom_symm_apply_apply χ _).trans
      (congrArg χ ((firstHomologyEquiv L).apply_symm_apply l)))
  map_add' α β := by
    ext l
    simp

/-- The homomorphism of a class `α ∈ H¹(E / L; M)` takes `l ∈ L` to the Kronecker pairing of `α`
with the homology class corresponding to `l`. -/
theorem orbitRelQuotientFirstCohomologyEquiv_apply
    (α : (TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ))
      ℤ M 1) (l : L) :
    L.orbitRelQuotientFirstCohomologyEquiv M α l =
      (TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1 α
        (L.orbitRelQuotientFirstHomologyEquiv.symm l) :=
  (rfl)

/-- The Kronecker pairing of the class of a homomorphism `χ : L → M` with a homology class `c` is
`χ` evaluated at the element of `L` corresponding to `c`. -/
@[simp]
theorem singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm (χ : L →+ M)
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1) :
    (TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1
        ((L.orbitRelQuotientFirstCohomologyEquiv M).symm χ) c =
      χ (L.orbitRelQuotientFirstHomologyEquiv c) := by
  have h := orbitRelQuotientFirstCohomologyEquiv_apply L M
    ((L.orbitRelQuotientFirstCohomologyEquiv M).symm χ) (L.orbitRelQuotientFirstHomologyEquiv c)
  rw [AddEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- **Evaluation on loops.** The class of a homomorphism `χ : L → M` takes the value `χ l` on
the homology class of a loop `γ` in `E / L`, where `l = Γ 1 - Γ 0` is the period displacement of
any continuous lift `Γ : I → E` of `γ`. -/
theorem singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm_loopClass (χ : L →+ M)
    {x : AddAction.orbitRel.Quotient L E} (γ : Path x x) (Γ : C(I, E))
    (hΓ : _root_.Quotient.mk (AddAction.orbitRel L E) ∘ Γ = γ) (l : L)
    (hl : (l : E) = Γ 1 - Γ 0) :
    (TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1
        ((L.orbitRelQuotientFirstCohomologyEquiv M).symm χ)
        (H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (AddAction.orbitRel.Quotient L E)) γ)) = χ l := by
  rw [singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm]
  congr 1
  exact Subtype.ext ((L.orbitRelQuotientFirstHomologyEquiv_loopClass γ Γ hΓ).trans hl.symm)

/-- **Naturality.** Let `f : E → E'` be a continuous additive map and `φ : E / L → E' / L'` a
continuous map induced by `f`, so that `f` carries `L` into `L'`
(`AddSubgroup.apply_mem_of_orbitRelQuotient_mk`). Pulling a class of
`H¹(E' / L'; M)` back along `φ` composes its homomorphism `L' → M` with the restriction
`L → L'` of `f`. -/
theorem orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap {E' : Type} [AddCommGroup E']
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [SimplyConnectedSpace E']
    (L' : AddSubgroup E') [DiscreteTopology L'] (f : E →+ E') (hf : Continuous f)
    (φ : C(AddAction.orbitRel.Quotient L E, AddAction.orbitRel.Quotient L' E'))
    (hφ : ∀ v, φ (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L' E') (f v))
    (α : (TopCat.of (AddAction.orbitRel.Quotient L' E')).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1) :
    L.orbitRelQuotientFirstCohomologyEquiv M
        (TopCat.singularCohomologyMap (TopCat.ofHom φ) 1 α) =
      (L'.orbitRelQuotientFirstCohomologyEquiv M α).comp
        ((f.comp L.subtype).codRestrict L' fun l ↦
          apply_mem_of_orbitRelQuotient_mk f φ hφ l.property) := by
  ext l
  rw [orbitRelQuotientFirstCohomologyEquiv_apply, TopCat.singularKronecker_naturality,
    AddMonoidHom.comp_apply, orbitRelQuotientFirstCohomologyEquiv_apply]
  refine (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_)
  apply L'.orbitRelQuotientFirstHomologyEquiv.injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply]
  exact (L.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap L' f hf φ hφ _).trans
    (congrArg (fun l : L ↦ f l) (L.orbitRelQuotientFirstHomologyEquiv.apply_symm_apply l))

/-- **Pullback to a covering.** For a discrete subgroup `L' ≤ L` and the covering
`π : E / L' → E / L`, pulling a class of `H¹(E / L; M)` back along `π` restricts its homomorphism
from `L` to `L'`. -/
theorem orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le {L' : AddSubgroup E}
    [DiscreteTopology L'] (h : L' ≤ L)
    (π : C(AddAction.orbitRel.Quotient L' E, AddAction.orbitRel.Quotient L E))
    (hπ : ∀ v, π (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L E) v)
    (α : (TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1) :
    L'.orbitRelQuotientFirstCohomologyEquiv M (TopCat.singularCohomologyMap (TopCat.ofHom π) 1 α) =
      (L.orbitRelQuotientFirstCohomologyEquiv M α).comp (AddSubgroup.inclusion h) := by
  rw [L'.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap M L (AddMonoidHom.id E)
    continuous_id π hπ]
  -- the restriction of the identity of `E` to `L' → L` is the inclusion
  rfl

/-- **The order of `H¹`.** For a lattice `L` of finite rank `r`, `H¹(E / L; M)` has
`Nat.card M ^ r` elements. -/
theorem natCard_orbitRelQuotient_singularCohomology_one [Module.Free ℤ L] [Module.Finite ℤ L] :
    Nat.card ((TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1) = Nat.card M ^ Module.finrank ℤ L :=
  (Nat.card_congr (L.orbitRelQuotientFirstCohomologyEquiv M).toEquiv).trans
    (natCard_addMonoidHom_eq_pow_finrank L M)

end AddSubgroup
