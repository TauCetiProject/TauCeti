/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Torus
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Torus
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Weakly admissible pairs for unramified tori

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the Frobenius of `Breve E` over `E`. Let `T = Spec H` be a torus over `E` which
splits over `Breve E`, and let `X` be its group of characters over `Breve E`. For a point
`b ∈ T(Breve E)` and a cocharacter `l` of `T` over an extension `K` of `Breve E`, this file compares
three conditions.

* The pair `(b, l)` is weakly admissible.
* The rational Kottwitz equality: the Newton point of the class of `b` in Kottwitz's set `B(T)` is
  the average of `l` over the powers of `σ`.
* The integral Kottwitz equality: the Kottwitz invariant of `b` is the class of `l` in the
  coinvariants of `σ` on `Hom(X, ℤ)`.

The first two are equivalent
(`TauCeti.MaxUnramifiedCompletion.isWeaklyAdmissiblePair_iff_torusNewtonPoint_eq`), and the third
implies them. The converse of this implication fails. If `σ` acts on `X` by inversion, as for the
norm-one torus of the unramified quadratic extension of `E`, then all averages vanish and every pair
is weakly admissible, but if `X` is nontrivial the integral equality fails for some `b`, whatever
`l` is.

## Main results

* `TauCeti.MaxUnramifiedCompletion.isWeaklyAdmissiblePair_iff_torusNewtonPoint_eq`: weak
  admissibility is the rational Kottwitz equality.
* `TauCeti.MaxUnramifiedCompletion.isWeaklyAdmissiblePair_of_torusKottwitzEquiv_eq`: the integral
  Kottwitz equality implies weak admissibility.
* `TauCeti.MaxUnramifiedCompletion.isWeaklyAdmissiblePair_of_smul_eq_inv`,
  `TauCeti.MaxUnramifiedCompletion.exists_isWeaklyAdmissiblePair_torusKottwitzEquiv_ne`: if `σ`
  acts by inversion, all pairs are weakly admissible, and the integral equality fails for some of
  them.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Representation ValuativeRel WithConv
open TauCeti.MultiplicativeType
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

/-- If the group of characters is nontrivial, finitely generated and torsion-free, every cocharacter
differs modulo `2` from some other cocharacter. -/
private theorem exists_forall_add_self_add_ne {k L H : Type*} [CommRing k] [CommRing L]
    [Algebra k L] [CommRing H] [HopfAlgebra k H] [Group.FG (CharacterGroup k L H)]
    [IsMulTorsionFree (CharacterGroup k L H)] [Nontrivial (CharacterGroup k L H)]
    (c : CocharacterGroup k L H) : ∃ c' : CocharacterGroup k L H, ∀ m, m + m + c' ≠ c := by
  have := Module.free_int_of_isAddTorsionFree (Additive (CharacterGroup k L H))
  let e := Module.Free.chooseBasis ℤ (Additive (CharacterGroup k L H))
  obtain ⟨i⟩ := e.index_nonempty
  refine ⟨c + e.coord i, fun m h ↦ ?_⟩
  have := LinearMap.congr_fun h (e i)
  simp only [LinearMap.add_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at this
  omega

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {K : Type*} [Field K] [Algebra E K] [Algebra (Breve E) K]
  [IsScalarTower E (Breve E) K] {H : Type*} [CommRing H] [HopfAlgebra E H]
  (hsplit : SplitsOver E (Breve E) H) [Group.FG (CharacterGroup E (Breve E) H)]
  {b : WithConv (H →ₐ[E] Breve E)} {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

/-- **Weak admissibility for unramified tori.** The pair of `b ∈ T(Breve E)` and a cocharacter `l`
of `T` over `K` is weakly admissible if and only if the Newton point of the class of `b` is the
average of `l` over the powers of Frobenius. -/
theorem isWeaklyAdmissiblePair_iff_torusNewtonPoint_eq :
    IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b l ↔
      torusNewtonPoint hsplit (.mk _ b) =
        cocharacterAverage (frobenius E) (cocharacterOfBialgHom (Breve E) l) := by
  rw [torusNewtonPoint_mk]
  exact isWeaklyAdmissiblePair_iff_cocharacterAverage_eq hsplit (discreteNormalization_frobenius E)
    fun u ↦ by rw [Valuation.toAdd_normalizedValuation_apply, Valuation.ord_def]

variable (b l) in
include hsplit in
/-- If Frobenius acts on the characters by inversion, as for the norm-one torus of the unramified
quadratic extension of `E`, every pair `(b, l)` is weakly admissible. -/
theorem isWeaklyAdmissiblePair_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹) :
    IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
      (frobenius E : Breve E →ₐ[E] Breve E) b l := by
  rw [isWeaklyAdmissiblePair_iff_torusNewtonPoint_eq hsplit,
    torusNewtonPoint_eq_zero_of_smul_eq_inv hsplit hinv,
    cocharacterAverage_eq_zero_of_smul_eq_inv hinv]

variable [IsMulTorsionFree (CharacterGroup E (Breve E) H)]

/-- **The integral Kottwitz equality implies weak admissibility.** If the Kottwitz invariant of `b`
is the class of `l` in the coinvariants of Frobenius, the pair `(b, l)` is weakly admissible. The
converse fails; see `exists_isWeaklyAdmissiblePair_torusKottwitzEquiv_ne`. -/
theorem isWeaklyAdmissiblePair_of_torusKottwitzEquiv_eq
    (h : torusKottwitzEquiv hsplit (.mk _ b) =
      Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation
        (cocharacterOfBialgHom (Breve E) l)) :
    IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
      (frobenius E : Breve E →ₐ[E] Breve E) b l := by
  rw [isWeaklyAdmissiblePair_iff_torusNewtonPoint_eq hsplit,
    ← torusNewtonPoint_torusKottwitzEquiv_symm_mk hsplit, ← h, Equiv.symm_apply_apply]

variable (l) in
/-- **Weak admissibility does not imply the integral Kottwitz equality.** Let Frobenius act by
inversion on the group of characters, and let this group be nontrivial. Then for every cocharacter
`l` there is a point `b` such that `(b, l)` is weakly admissible although the Kottwitz invariant of
`b` is not the class of `l`. -/
theorem exists_isWeaklyAdmissiblePair_torusKottwitzEquiv_ne
    [Nontrivial (CharacterGroup E (Breve E) H)]
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹) :
    ∃ b : WithConv (H →ₐ[E] Breve E),
      IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b l ∧
      torusKottwitzEquiv hsplit (.mk _ b) ≠
        Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation
          (cocharacterOfBialgHom (Breve E) l) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer E
  obtain ⟨c', hc'⟩ := exists_forall_add_self_add_ne (cocharacterOfBialgHom (Breve E) l)
  refine ⟨pointOfCocharacter hsplit (Units.map (algebraMap E (Breve E) : E →* Breve E) π)
    (.ofAdd c'), isWeaklyAdmissiblePair_of_smul_eq_inv hsplit _ l hinv, fun h ↦ ?_⟩
  rw [← torusKottwitzEquiv_symm_mk hsplit hπ, ← Equiv.eq_symm_apply,
    torusKottwitzEquiv_symm_mk hsplit hπ, torusKottwitzEquiv_symm_mk hsplit hπ,
    kottwitzSet_mk_eq_mk_iff_of_smul_eq_inv hsplit hinv] at h
  obtain ⟨m, hm⟩ := h
  rw [cocharacterOfPoint_pointOfCocharacter hsplit
      (normalizedValuation_algebraMap_of_isUniformizer hπ),
    cocharacterOfPoint_pointOfCocharacter hsplit
      (normalizedValuation_algebraMap_of_isUniformizer hπ)] at hm
  exact hc' m hm

end TauCeti.MaxUnramifiedCompletion
