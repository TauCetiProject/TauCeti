/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Dominance
public import TauCeti.RepresentationTheory.HeckeAlgebra.ConstantTerm.Triangular
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan
import TauCeti.Algebra.AlgebraicGroup.Chevalley.IntegralBorel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Commensurator
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Triangularity of the constant terms of spherical functions on a Chevalley group

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T` and positive unipotent
subgroup `U`. Let `O` be a discrete valuation ring with fraction field `K` and uniformizer `π`, and
let `f` be a spherical function on `𝒢(K)`, that is, a Hecke function of level `𝒢(O)`, with values in
a commutative semiring `A`. Its constant term at `π^{-l}`, for a cocharacter `l` of `T`, is the
finite sum

`∑ f (π^{-l} u)`, over `u` in `U(K) ⧸ U(O)`,

a coefficient of the unnormalized Satake transform of `f`.

By the Cartan decomposition, `f` is determined by its values `f (π^{-m})` at the *dominant*
cocharacters `m`. The matrix from values to constant terms is triangular for the dominance order:
the constant term at `π^{-l}` only involves the values `f (π^{-m})` with `m` dominant and above `l`,
and for dominant `l` the coefficient of `f (π^{-l})` is `1`. Only finitely many constant terms of
`f` are nonzero, and if addition in `A` is cancellative, then those at dominant cocharacters
determine `f`. If the residue field is finite and `A` is a commutative ring, they identify the
spherical Hecke algebra, as an `A`-module, with the finitely supported functions on dominant
cocharacters.

The sign matters. For dominant `l` the group `π^{-l} U(O) π^l` contains `U(O)`. If the residue field
is finite, then the index is finite, a power of the residue cardinality, and it is the coefficient
of `f (π^l)` in the constant term at `π^l`. With the sign chosen here this power does not have to be
inverted.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.constantTermDominantEquiv`: the linear equivalence from the
  spherical Hecke algebra to the finitely supported functions on dominant cocharacters.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isTriangularFamily_torusPoints_zpow_inv`: the triangularity.
  The general consequences are in the namespace `Subgroup.IsTriangularFamily`.
* `TauCeti.DynkinType.ChevalleyDatum.finite_support_constantTerm`: finiteness of the support.
* `TauCeti.DynkinType.ChevalleyDatum.eq_of_constantTerm_eq`: the constant terms at dominant
  cocharacters determine a spherical function.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33 (1979),
  part 1, §4.2, for the triangularity argument.
-/

public section

open DoubleCoset Subgroup Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {O : Type w} {K : Type v} [CommRing O]

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) (algebraMap O K)

section CommRing

variable [CommRing K] [Algebra O K]

/-- If `T(s)⁻¹ u` lies in the double coset of `T(s')⁻¹`, then `T(s) (T(s)⁻¹ u⁻¹ T(s))` lies in the
double coset of `T(s')`. -/
private theorem torusPoints_mul_conj_mem_doubleCoset {s s' : Fin t.rank → Kˣ} {u : D.points K}
    (h : (D.torusPoints K s)⁻¹ * u ∈
      doubleCoset (D.torusPoints K s')⁻¹ (φ).range (φ).range) :
    D.torusPoints K s * ((D.torusPoints K s)⁻¹ * u⁻¹ * D.torusPoints K s) ∈
      doubleCoset (D.torusPoints K s') (φ).range (φ).range := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
    inv_mem_doubleCoset_inv_iff.mpr h

/-- Only finitely many of the constant terms of a spherical function at the points `π^{-l}`, for `l`
an arbitrary cocharacter, are nonzero. Here `O` embeds in the commutative ring `K`, and `π` is the
image of any nonunit of `O` that becomes a unit in `K`. -/
theorem finite_support_constantTerm [FaithfulSMul O K] {A : Type*} [CommSemiring A] {p : O} {π : Kˣ}
    (hp : ¬IsUnit p) (hπ : (π : K) = algebraMap O K p) (f : (φ).range.HeckeFunctionAlgebra A) :
    (Function.support fun l : Fin t.rank → ℤ ↦
      constantTerm (D.positivePoints K) f (D.torusPoints K fun i ↦ π ^ l i)⁻¹).Finite := by
  have hinj := FaithfulSMul.algebraMap_injective O K
  refine finite_support_constantTerm_comp _ (fun l m u u' hu hu' h ↦ ?_) f
  obtain ⟨k, hk⟩ := h
  -- `T(π^l (π^m)⁻¹)` is integral up to `U(K)`, so its coordinates are units of `O`.
  let s : Fin t.rank → Kˣ := (fun i ↦ π ^ l i) * (fun i ↦ π ^ m i)⁻¹
  obtain ⟨u₁, hu₁, hs⟩ := D.exists_mem_subsystemPoints_torusPoints_mul_eq
    ((D.positivePoints_def K).le hu') s
  rw [← positivePoints_def] at hu₁
  obtain ⟨r, hr⟩ := (D.exists_mul_torusPoints_mul_map_eq_iff hinj
    (s := s) (s' := 1)).mp ⟨u⁻¹ * u₁, mul_mem (inv_mem hu) hu₁, k⁻¹, by
      rw [mul_assoc u⁻¹, ← hs, map_inv, hk, map_one, map_mul, map_inv]
      group⟩
  funext i
  have hi : Units.map (algebraMap O K).toMonoidHom (r i) = π ^ (m i - l i) := by
    have h1 := (congrFun hr i).symm
    rw [Pi.mul_apply, Pi.one_apply] at h1
    rw [eq_inv_of_mul_eq_one_right h1]
    simp [s, zpow_sub]
  exact (sub_eq_zero.mp (hinj.eq_zero_of_algebraMap_eq_val_zpow hπ.symm hp (r i).isUnit
    (by rw [← hi]; simp))).symm

end CommRing

variable [Field K] [Algebra O K] [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  {p : O} {π : Kˣ}

/-- **Triangularity of the constant terms along `U`.** The points `π^{-l}`, for `l` a dominant
cocharacter, represent the double cosets of `𝒢(O)` in `𝒢(K)`. If `π^{-l} U(K)` meets the double
coset of `π^{-m}`, with `m` dominant, then `l` is below `m` in the dominance order. If moreover
`l = m`, they meet only in the coset of `π^{-l}`. -/
theorem isTriangularFamily_torusPoints_zpow_inv (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) :
    IsTriangularFamily (φ).range (D.positivePoints K) D.DominanceLE D.dominantCocharacters
      fun l ↦ (D.torusPoints K fun i ↦ π ^ l i)⁻¹ where
  exists_mem_doubleCoset g := by
    obtain ⟨⟨l, hl⟩, h, -⟩ := D.existsUnique_dominantCocharacters_mem_doubleCoset hp hπ g⁻¹
    exact ⟨l, hl, inv_inv g ▸ inv_mem_doubleCoset_inv_iff.mpr h⟩
  rel_of_mem_doubleCoset hm _ hu h :=
    D.dominanceLE_of_torusPoints_zpow_mul_mem_doubleCoset (IsFractionRing.injective O K)
      hp.not_isUnit hπ hm (D.inv_mul_inv_mul_mem_positivePoints hu _)
      (D.torusPoints_mul_conj_mem_doubleCoset h)
  mem_of_mem_doubleCoset {l} hl u hu h := by
    have h := (D.torusPoints_zpow_mul_mem_doubleCoset_self_iff hπ hl
      (D.inv_mul_inv_mul_mem_positivePoints hu _)).mp (D.torusPoints_mul_conj_mem_doubleCoset h)
    rwa [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left, inv_mem_iff] at h
  trans _ _ _ := DominanceLE.trans
  antisymm _ _ := DominanceLE.antisymm

/-- **Injectivity of the unnormalized Satake transform.** If addition in the coefficient semiring is
cancellative, a spherical function is determined by its constant terms at the points `π^{-l}`, for
`l` dominant. The residue field may be infinite, and its cardinality need not be invertible in the
coefficients. -/
theorem eq_of_constantTerm_eq {A : Type*} [CommSemiring A] [IsCancelAdd A] (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) {f f' : (φ).range.HeckeFunctionAlgebra A}
    (h : ∀ l ∈ D.dominantCocharacters,
      constantTerm (D.positivePoints K) f (D.torusPoints K fun i ↦ π ^ l i)⁻¹ =
        constantTerm (D.positivePoints K) f' (D.torusPoints K fun i ↦ π ^ l i)⁻¹) : f = f' :=
  (D.isTriangularFamily_torusPoints_zpow_inv hp hπ).eq_of_constantTerm_eq fun l hl ↦
    h l (SetLike.mem_coe.mp hl)

section Ring

variable {A : Type*} [CommRing A] [Ring.HasFiniteQuotients O]

/-- **The unnormalized Satake isomorphism for a split semisimple Chevalley group, on underlying
modules.** Over a discrete valuation ring with finite quotients and any commutative ring `A` of
coefficients, sending a spherical function to its constant terms at the points `π^{-l}`, for `l`
dominant, is an `A`-linear equivalence from the spherical Hecke algebra to the finitely supported
functions on dominant cocharacters. -/
noncomputable def constantTermDominantEquiv (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) :
    (φ).range.HeckeFunctionAlgebra A ≃ₗ[A] (D.dominantCocharacters →₀ A) :=
  ((D.isTriangularFamily_torusPoints_zpow_inv hp hπ).constantTermEquiv
    (fun l _ ↦ D.finite_setOf_dominanceLE l)
    fun _ _ ↦ Commensurable.commensurator_eq_top_iff.mp
      ((D.pointsPresentation O).commensurator_range_map_eq_top (D.pointsPresentation K)) _).trans
    (Finsupp.domLCongr (Equiv.subtypeEquivRight fun _ ↦ SetLike.mem_coe))

/-- The value of `constantTermDominantEquiv` at `l` is the constant term at `π^{-l}`. -/
@[simp]
theorem constantTermDominantEquiv_apply (hp : Irreducible p) (hπ : (π : K) = algebraMap O K p)
    (f : (φ).range.HeckeFunctionAlgebra A) (l : D.dominantCocharacters) :
    D.constantTermDominantEquiv hp hπ f l =
      constantTerm (D.positivePoints K) f
        (D.torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i)⁻¹ := by
  rw [constantTermDominantEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  exact ((D.isTriangularFamily_torusPoints_zpow_inv hp hπ).constantTermEquiv_apply _ _ f _).trans
    (by rw [Equiv.subtypeEquivRight_symm_apply])

end Ring

end TauCeti.DynkinType.ChevalleyDatum
