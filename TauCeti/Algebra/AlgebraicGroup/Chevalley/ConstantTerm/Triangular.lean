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
import TauCeti.Algebra.Algebra.Operations
import TauCeti.GroupTheory.Commensurable
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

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

The sign matters. For dominant `l` the group `π^{-l} U(O) π^l` contains `U(O)`, and the coefficient
of `f (π^l)` in the constant term at `π^l` is the index, a power of the residue cardinality. With
the sign chosen here this power does not have to be inverted.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.constantTermDominantEquiv`: the linear equivalence from the
  spherical Hecke algebra to the finitely supported functions on dominant cocharacters.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isTriangularFamily_torusPoints_zpow_inv`: the triangularity.
  The general consequences are in the namespace `Subgroup.IsTriangularFamily`.
* `TauCeti.DynkinType.ChevalleyDatum.finite_support_constantTerm`: finiteness of the support.
* `TauCeti.DynkinType.ChevalleyDatum.eq_of_constantTerm_eq`: the constant terms at dominant
  cocharacters determine a spherical function.
* `TauCeti.DynkinType.ChevalleyDatum.commensurator_range_map_eq_top`: the group `𝒢(K)` commensurates
  `𝒢(O)`, for every integral domain `O` with finite quotients.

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
  {O : Type w} {K : Type v} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) (algebraMap O K)

/-- **Every point of `𝒢(K)` commensurates `𝒢(O)`**, for an integral domain `O` with fraction field
`K` and finite quotients. -/
theorem commensurator_range_map_eq_top [Ring.HasFiniteQuotients O] :
    Commensurable.commensurator (φ).range = ⊤ := by
  -- `𝒢(O)` is the intersection of `𝒢(K)` with the group of invertible matrices over `O`.
  have h : (φ).range =
      (HeckeRing.GLn.integralGL O K (Fin D.dim)).comap (D.points K).subtype := by
    ext g
    rw [mem_comap, subtype_apply]
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, (GeneralLinear.IntegralPointsPresentation.coe_map _ _ _ _).symm⟩
    · have hmem := ((D.pointsPresentation O).map_mem_iff_of_injective (D.pointsPresentation K)
        (IsFractionRing.injective O K)).mp (hx ▸ g.property)
      exact ⟨⟨x, hmem⟩, Subtype.ext
        ((GeneralLinear.IntegralPointsPresentation.coe_map _ _ _ _).trans hx)⟩
  rw [h, eq_top_iff]
  refine le_trans ?_ (Commensurable.comap_commensurator_le _ _)
  rw [HeckeRing.GLn.commensurator_integralGL_eq_top, comap_top]

variable [IsDomain O] [IsDiscreteValuationRing O] {p : O} {π : Kˣ}

omit [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O] in
/-- If `T(s)⁻¹ u` lies in the double coset of `T(s')⁻¹`, then `T(s) (T(s)⁻¹ u⁻¹ T(s))` lies in the
double coset of `T(s')`. -/
private theorem torusPoints_mul_conj_mem_doubleCoset {s s' : Fin t.rank → Kˣ} {u : D.points K}
    (h : (D.torusPoints K s)⁻¹ * u ∈
      doubleCoset (D.torusPoints K s')⁻¹ (φ).range (φ).range) :
    D.torusPoints K s * ((D.torusPoints K s)⁻¹ * u⁻¹ * D.torusPoints K s) ∈
      doubleCoset (D.torusPoints K s') (φ).range (φ).range := by
  obtain ⟨k, hk, k', hk', h⟩ := mem_doubleCoset.mp h
  refine mem_doubleCoset.mpr ⟨k'⁻¹, inv_mem hk', k⁻¹, inv_mem hk, ?_⟩
  rw [← inv_inj, ← mul_assoc, mul_inv_cancel_left, mul_inv_rev, inv_inv, h]
  group

private theorem conj_mem_positivePoints (s : Fin t.rank → Kˣ) {u : D.points K}
    (hu : u ∈ D.positivePoints K) :
    (D.torusPoints K s)⁻¹ * u⁻¹ * D.torusPoints K s ∈ D.positivePoints K := by
  simpa using (Subgroup.mem_normalizer_iff.mp (D.range_torusPoints_le_normalizer_positivePoints K
    (inv_mem ⟨s, rfl⟩)) u⁻¹).mp (inv_mem hu)

/-- **Triangularity of the constant terms along `U`.** The points `π^{-l}`, for `l` a dominant
cocharacter, represent the double cosets of `𝒢(O)` in `𝒢(K)`. If `π^{-l} U(K)` meets the double
coset of `π^{-m}`, with `m` dominant, then `l` is below `m` in the dominance order. If moreover
`l = m`, they meet only in the coset of `π^{-l}`. -/
theorem isTriangularFamily_torusPoints_zpow_inv (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) :
    IsTriangularFamily (φ).range (D.positivePoints K) D.DominanceLE D.dominantCocharacters
      fun l ↦ (D.torusPoints K fun i ↦ π ^ l i)⁻¹ where
  exists_mem_doubleCoset g := by
    obtain ⟨l, hl, k, k', h⟩ := D.exists_eq_map_mul_torusPoints_zpow_mul_map hp hπ g⁻¹
    refine ⟨l, hl, mem_doubleCoset.mpr ⟨_, ⟨k'⁻¹, rfl⟩, _, ⟨k⁻¹, rfl⟩, ?_⟩⟩
    rw [← inv_inv g, h]
    simp [mul_assoc]
  rel_of_mem_doubleCoset hm _ hu h :=
    D.dominanceLE_of_torusPoints_zpow_mul_mem_doubleCoset (IsFractionRing.injective O K)
      hp.not_isUnit hπ hm (D.conj_mem_positivePoints _ hu)
      (D.torusPoints_mul_conj_mem_doubleCoset h)
  mem_of_mem_doubleCoset {l} hl u hu h := by
    have h := (D.torusPoints_zpow_mul_mem_doubleCoset_self_iff (IsFractionRing.injective O K)
      hp.not_isUnit hπ hl (D.conj_mem_positivePoints _ hu)).mp
        (D.torusPoints_mul_conj_mem_doubleCoset h)
    rwa [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left, inv_mem_iff] at h
  trans _ _ _ := DominanceLE.trans
  antisymm _ _ := DominanceLE.antisymm

section Semiring

variable {A : Type*} [CommSemiring A]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Only finitely many of the constant terms of a spherical function at the points `π^{-l}`, for `l`
an arbitrary cocharacter, are nonzero. Here `π` is the image of any nonunit of `O` that becomes a
unit in `K`. -/
theorem finite_support_constantTerm (hp : ¬IsUnit p) (hπ : (π : K) = algebraMap O K p)
    (f : (φ).range.HeckeFunctionAlgebra A) :
    (Function.support fun l : Fin t.rank → ℤ ↦
      constantTerm (D.positivePoints K) f (D.torusPoints K fun i ↦ π ^ l i)⁻¹).Finite := by
  refine finite_support_constantTerm_comp _ (fun l m u u' hu hu' h ↦ ?_) f
  obtain ⟨k, hk⟩ := h
  -- `T(π^l (π^m)⁻¹)` is integral up to `U(K)`, so its coordinates are units of `O`.
  let s : Fin t.rank → Kˣ := (fun i ↦ π ^ l i) * (fun i ↦ π ^ m i)⁻¹
  obtain ⟨u₁, hu₁, hs⟩ := D.exists_mem_subsystemPoints_torusPoints_mul_eq
    ((D.positivePoints_def K).le hu') s
  rw [← positivePoints_def] at hu₁
  obtain ⟨r, hr⟩ := (D.exists_mul_torusPoints_mul_map_eq_iff (IsFractionRing.injective O K)
    (s := s) (s' := 1)).mp ⟨u⁻¹ * u₁, mul_mem (inv_mem hu) hu₁, k⁻¹, by
      rw [mul_assoc u⁻¹, ← hs, map_inv, hk, map_one, map_mul, map_inv]
      group⟩
  funext i
  have hi : algebraMap O K p ^ (l i - m i) * algebraMap O K (r i) = 1 := by
    have := congrArg Units.val (congrFun hr i)
    simpa [s, ← hπ, zpow_sub₀, div_eq_mul_inv] using this.symm
  have hp0 : p ≠ 0 := fun h ↦ π.ne_zero (by rw [hπ, h, map_zero])
  have hle (n : ℤ) (c : O) (h : algebraMap O K p ^ n = algebraMap O K c) : 0 ≤ n := by
    rw [← Submodule.algebraMap_zpow_mem_one_iff (E := K) hp0 hp, h,
      Submodule.mem_one]
    exact ⟨c, rfl⟩
  have h₁ := hle (l i - m i) ↑(r i)⁻¹ (by
    rw [eq_comm, ← mul_one (algebraMap O K _), ← hi, mul_left_comm, ← map_mul, Units.inv_mul,
      map_one, mul_one])
  have h₂ := hle (-(l i - m i)) (r i) (by rw [zpow_neg, inv_eq_of_mul_eq_one_right hi])
  lia

/-- **Injectivity of the unnormalized Satake transform.** If addition in the coefficient semiring is
cancellative, a spherical function is determined by its constant terms at the points `π^{-l}`, for
`l` dominant. The residue field may be infinite, and its cardinality need not be invertible in the
coefficients. -/
theorem eq_of_constantTerm_eq [IsCancelAdd A] (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) {f f' : (φ).range.HeckeFunctionAlgebra A}
    (h : ∀ l ∈ D.dominantCocharacters,
      constantTerm (D.positivePoints K) f (D.torusPoints K fun i ↦ π ^ l i)⁻¹ =
        constantTerm (D.positivePoints K) f' (D.torusPoints K fun i ↦ π ^ l i)⁻¹) : f = f' :=
  (D.isTriangularFamily_torusPoints_zpow_inv hp hπ).eq_of_constantTerm_eq h

end Semiring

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
  (D.isTriangularFamily_torusPoints_zpow_inv hp hπ).constantTermEquiv
    (fun l _ ↦ D.finite_setOf_dominanceLE l)
    fun _ _ ↦ Commensurable.commensurator_eq_top_iff.mp D.commensurator_range_map_eq_top _

/-- The value of `constantTermDominantEquiv` at `l` is the constant term at `π^{-l}`. -/
@[simp]
theorem constantTermDominantEquiv_apply (hp : Irreducible p) (hπ : (π : K) = algebraMap O K p)
    (f : (φ).range.HeckeFunctionAlgebra A) (l : D.dominantCocharacters) :
    D.constantTermDominantEquiv hp hπ f l =
      constantTerm (D.positivePoints K) f (D.torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i)⁻¹ :=
  (D.isTriangularFamily_torusPoints_zpow_inv hp hπ).constantTermEquiv_apply _ _ f l

end Ring

end TauCeti.DynkinType.ChevalleyDatum
