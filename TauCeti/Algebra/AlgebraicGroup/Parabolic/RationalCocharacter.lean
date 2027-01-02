/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Center
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Descent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Product
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Dynamic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Existence
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Connected
import TauCeti.Algebra.AlgebraicGroup.Parabolic.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.WeylInvariant
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.Algebra.BigOperators.Group.Finset.Equiv

/-!
# Parabolic subgroups over a field and rational cocharacters

Let `G` be a reductive group over a field `k` of characteristic zero, which need not be split or
quasi-split. This file proves that every parabolic subgroup `P` of `G` defined over `k` is the
dynamic subgroup `P(λ)` of a cocharacter `λ : 𝔾ₘ → G` defined over `k`. More precisely, for every
Levi decomposition `P = N ⋊ M` over `k` there is a `λ` over `k` with `P(λ) = P`, `Z(λ) = M` and
`U(λ) = N`. For a Borel subgroup containing a given maximal torus this is
`TauCeti.HopfIdeal.IsBorel.exists_parabolicDefiningHopfIdeal_eq`.

A reductive group whose cocharacters over `k` are all central therefore has no proper parabolic
subgroup over `k`.

## The proof

Over an algebraically closed field, let `T` be a maximal torus of `M`. It is a maximal torus of `G`,
and it lies in a Borel subgroup `B ⊆ P` of `G`, which is `P(ψ)` for a cocharacter `ψ` of `T`. Let
`μ` be the product of the translates `ψ ∘ w` of `ψ` by the Weyl group `W` of `T` in `M`.

* Each `P(ψ ∘ w)` is a conjugate of `B` by a point of `M`, so it lies in `P`, and hence
  `P(μ) ⊆ P`.
* The group `N` is the unipotent radical of `P`, so it lies in the unipotent radical `U(ψ ∘ w)` of
  each of these Borel subgroups, and hence `N ⊆ U(μ)`.
* The cocharacter `μ` of `M` is fixed by `W`, so it is central in `M`, that is, `M ⊆ Z(μ)`.

Now `P = N M ⊆ U(μ) Z(μ) = P(μ) ⊆ P`, and since `U(μ)` and `Z(μ)` meet trivially, all these
inclusions are equalities.

If `k` is not algebraically closed and `T` is a split maximal torus over `k`, then the cocharacters
of `T` are those of its base change to the algebraic closure, and the equalities descend to `k`.

In general, this gives a cocharacter over the algebraic closure which factors through the center of
`M`. The center is a group of multiplicative type defined over `k`, so the sum of the Galois
conjugates of the cocharacter is defined over `k` and has the same dynamic subgroups
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_parabolicDefiningHopfIdeal_comp_eq`).

## Main results

* `TauCeti.HopfIdeal.IsLeviDecomposition.exists_parabolicDefiningHopfIdeal_cocharacter_eq`: the
  cocharacter of a split maximal torus of `G` contained in `M`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.exists_parabolicDefiningHopfIdeal_eq`: the cocharacter over
  `k` for a Levi decomposition over `k`.
* `TauCeti.HopfIdeal.IsParabolic.exists_parabolicDefiningHopfIdeal_eq`: every parabolic subgroup
  over `k` is `P(λ)` for a cocharacter `λ` over `k`.
* `TauCeti.HopfIdeal.IsParabolic.eq_bot_of_isAnisotropicModCenter`: a reductive group which is
  anisotropic modulo its center has no proper parabolic subgroup over `k`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), Proposition 2.2.9.
* B. Conrad, T. Feng, *Reductive Groups over Fields*, Example H.1.2, p. 238.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13, 17 and 21.
-/

public section

open CategoryTheory WithConv TauCeti.Cocharacter
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P N M : HopfIdeal k G}

/-- Let `ψ` be a regular cocharacter of a split maximal torus of a reductive group in characteristic
zero, and let `P(ψ)` be a Borel subgroup contained in the closed subgroup `P`. Then
`R_u(P) ⊆ U(ψ)`, since `Z(ψ)` is the torus and hence `U(ψ)` is the unipotent radical of `P(ψ)`. -/
private theorem unipotentDefiningHopfIdeal_cocharacter_le_unipotentRadical [CharZero k]
    (hG : reductiveCommHopfAlgProperty k G) {r : ℕ} (T : SplitMaximalTorus k G.obj r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      DiagonalizableGroup.pairing α ψ ≠ 0)
    (hB : IsBorelOverAlgClosed k G (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)))
    (hPψ : P ≤ parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) :
    (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal ≤ P.unipotentRadical := by
  have := hG.smooth
  have hψ' : (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).unipotentRadical =
      (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal := by
    apply BialgHom.unipotentRadical_parabolicDefiningHopfIdeal_eq_of_reductive
    rw [T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hG hψ]
    exact T.isMaximalTorus_definingIdeal.torus.reductive
  have hP : IsParabolicOverAlgClosed k G _ := hB.isParabolicOverAlgClosed
  rw [← hψ', unipotentRadical_le_unipotentRadical_iff hPψ]
  exact hP.le_unipotentRadical_of_le hPψ

/-- Let `D(X)` be a diagonalizable subgroup of a closed subgroup `M` of `G`. The translate of a
cocharacter `ψ` of `D(X)` by an element of the Weyl group of `D(X)` in `M` is, as a cocharacter of
`G`, the conjugate of `ψ` by a rational point of `M`. -/
private theorem exists_conjCocharacter_eq_of_mem_weylGroup {X : Type*} [CommGroup X]
    (π : CommHopfAlgCat.quotient G.obj M →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    {w : MulAut X} (hw : w ∈ BialgHom.weylGroup π hπ) (ψ : X →* Multiplicative ℤ) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj M (.of k k),
      ((π.comp (CommHopfAlgCat.mkQuotient G.obj M).hom).cocharacter ψ).conjCocharacter g =
        (π.comp (CommHopfAlgCat.mkQuotient G.obj M).hom).cocharacter
          (ψ.comp w.toMonoidHom) := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_conjugatesBy_mapDomain π hπ
    (CommHopfAlgCat.mkQuotient_surjective G.obj M)).mp hw
  exact ⟨_, CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ _ g,
    hg.conjCocharacter_cocharacter ψ⟩

/-- The case of an algebraically closed field of
`IsLeviDecomposition.exists_parabolicDefiningHopfIdeal_cocharacter_eq`. -/
private theorem IsLeviDecomposition.exists_cocharacter_eq_of_isAlgClosed [CharZero k]
    (hG : reductiveCommHopfAlgProperty k G) (hP : IsParabolicOverAlgClosed k G P)
    (h : P.IsLeviDecomposition N M) {r : ℕ} (T : SplitMaximalTorus k G.obj r)
    (hMT : M ≤ T.definingIdeal) :
    ∃ μ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter μ) = P ∧
      leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter μ) = M ∧
      (T.coordinateMap.hom.cocharacter μ).unipotentDefiningHopfIdeal = N := by
  have : IsAlgClosed k := hP.isAlgClosed
  have := hG.smooth
  have := hG.geometricallyConnected.connectedSpace
  -- The torus lies in a Borel subgroup `P(ψ)` contained in `P`.
  obtain ⟨C, hC, hPC⟩ := hP.exists_le_isBorelOverAlgClosed
  obtain ⟨B, hPB, hBT, hB⟩ := T.isMaximalTorus_definingIdeal.exists_isBorelOverAlgClosed_le_of_le
    (h.le_right.trans hMT) hC hPC
  obtain ⟨ψ, hψ, rfl⟩ := hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hG T hBT
  set π := T.coordinateMap.hom
  -- `N` lies in the unipotent radical `U(ψ)` of the Borel subgroup `P(ψ)`.
  have hNψ : (π.cocharacter ψ).unipotentDefiningHopfIdeal ≤ N :=
    (unipotentDefiningHopfIdeal_cocharacter_le_unipotentRadical hG T hψ hB hPB).trans_eq
      (h.eq_unipotentRadical hP.geometricallyConnected).symm
  have hker : M.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom :=
    fun x hx ↦ (T.mem_definingIdeal x).mp (hMT hx)
  let πM := (CommHopfAlgCat.liftQuotient M T.coordinateMap hker).hom
  have hπM : πM.comp (CommHopfAlgCat.mkQuotient G.obj M).hom = π :=
    congrArg CommHopfAlgCat.Hom.hom (CommHopfAlgCat.mkQuotient_comp_liftQuotient M _ hker)
  have hπMs : Function.Surjective πM :=
    CommHopfAlgCat.liftQuotient_surjective_of_surjective M _ hker T.surjective
  let := Fintype.ofFinite (BialgHom.weylGroup πM hπMs)
  -- The product of the translates of `ψ` by the Weyl group of `T` in `M`.
  let μ := ∏ w : BialgHom.weylGroup πM hπMs, ψ.comp (w : MulAut _).toMonoidHom
  -- The translates are conjugates of `ψ` by points of `M`, hence of `P`.
  have hW (w : BialgHom.weylGroup πM hπMs) :
      ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj P (.of k k),
        (π.cocharacter ψ).conjCocharacter g =
          π.cocharacter (ψ.comp (w : MulAut _).toMonoidHom) := by
    obtain ⟨g, hg, hgw⟩ := exists_conjCocharacter_eq_of_mem_weylGroup πM hπMs w.property ψ
    exact ⟨g, CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_right _ hg, hπM ▸ hgw⟩
  refine ⟨μ, h.parabolicDefiningHopfIdeal_eq_of_le ?_ ?_ ?_⟩
  · have : Algebra.Smooth k (G ⧸ P.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hP.smooth
    refine BialgHom.le_parabolicDefiningHopfIdeal_cocharacter_prod
      Finset.univ_nonempty fun w _ ↦ ?_
    obtain ⟨g, hg, hgw⟩ := hW w
    rw [← hgw, BialgHom.parabolicDefiningHopfIdeal_conjCocharacter]
    exact (conjugate_eq_self_of_mem_quotientPointsSubgroup P hg).ge.trans (conjugate_mono g hPB)
  · refine BialgHom.unipotentDefiningHopfIdeal_cocharacter_prod_le Finset.univ_nonempty
      fun w _ ↦ ?_
    obtain ⟨g, hg, hgw⟩ := hW w
    rw [← hgw, BialgHom.unipotentDefiningHopfIdeal_conjCocharacter]
    refine (conjugate_mono g hNψ).trans_eq ?_
    rw [h.eq_unipotentRadical hP.geometricallyConnected, ← unipotentRadical_conjugate,
      conjugate_eq_self_of_mem_quotientPointsSubgroup P hg]
  · rw [← hπM]
    refine h.reductive.leviDefiningHopfIdeal_cocharacter_le_of_forall_comp_eq πM hπMs ?_
      fun _ ↦ ψ.prod_comp_toMonoidHom_comp_eq_self _
    rw [CommHopfAlgCat.kerOfSurjective_liftQuotient M _ hker T.surjective,
      ← T.definingIdeal_eq_kerOfSurjective]
    exact T.isMaximalTorus_definingIdeal.map_of_le hMT

/-- **Levi decompositions whose Levi factor contains a split maximal torus are dynamic.** Let
`P = N ⋊ M` be a Levi decomposition of a parabolic subgroup of a reductive group `G` over a field of
characteristic zero, and let `T` be a split maximal torus of `G` contained in `M`. Then there is a
cocharacter `μ` of `T` with `P(μ) = P`, `Z(μ) = M` and `U(μ) = N`. -/
theorem IsLeviDecomposition.exists_parabolicDefiningHopfIdeal_cocharacter_eq [CharZero k]
    (hG : reductiveCommHopfAlgProperty k G) (hP : IsParabolic k G.obj P)
    (h : P.IsLeviDecomposition N M) {r : ℕ} (T : SplitMaximalTorus k G.obj r)
    (hMT : M ≤ T.definingIdeal) :
    ∃ μ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter μ) = P ∧
      leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter μ) = M ∧
      (T.coordinateMap.hom.cocharacter μ).unipotentDefiningHopfIdeal = N := by
  let K := AlgebraicClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hTK : CommHopfAlgCat.baseChangeHopfIdeal (K := K) M ≤ (T.baseChange K).definingIdeal := by
    rw [T.definingIdeal_baseChange K]
    exact CommHopfAlgCat.baseChangeHopfIdeal_mono hMT
  obtain ⟨μ, hμP, hμM, hμN⟩ := (h.baseChange K).exists_cocharacter_eq_of_isAlgClosed
    hG.baseChange ((isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj P).mp hP)
    (T.baseChange K) hTK
  -- The cocharacter `μ` of `T_K` is the base change of the cocharacter `μ` of `T`.
  rw [T.hom_baseChange_coordinateMap K, BialgHom.cocharacter_monoidAlgebraBaseChange] at hμP hμM hμN
  refine ⟨μ, ?_, ?_, ?_⟩ <;> apply CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K)
  · exact (baseChangeHopfIdeal_parabolicDefiningHopfIdeal _).trans hμP
  · exact (baseChangeHopfIdeal_leviDefiningHopfIdeal _).trans hμM
  · exact (baseChangeHopfIdeal_unipotentDefiningHopfIdeal _).trans hμN

/-- **Levi decompositions of parabolic subgroups are dynamic.** Let `P` cut out a parabolic subgroup
of a reductive group `G` over a field `k` of characteristic zero, and let `P = N ⋊ M` be a Levi
decomposition over `k`. Then there is a cocharacter `l` of `G` over `k` with `P(l) = P`, `Z(l) = M`
and `U(l) = N`. The group `G` need not contain a split maximal torus or a Borel subgroup
over `k`. -/
theorem IsLeviDecomposition.exists_parabolicDefiningHopfIdeal_eq [CharZero k]
    (hG : reductiveCommHopfAlgProperty k G) (hP : IsParabolic k G.obj P)
    (h : P.IsLeviDecomposition N M) :
    ∃ l : G →ₐc[k] LaurentPolynomial k, parabolicDefiningHopfIdeal l = P ∧
      leviDefiningHopfIdeal l = M ∧ l.unipotentDefiningHopfIdeal = N := by
  let K := AlgebraicClosure k
  have := hG.smooth
  have := hG.geometricallyConnected.connectedSpace
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hPK := (isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj P).mp hP
  have hK := h.baseChange K
  obtain ⟨B, hB, hPB⟩ := hPK.exists_le_isBorelOverAlgClosed
  obtain ⟨S, hBS, hS⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T', hMT, hT'⟩ := hK.exists_isMaximalTorus_ge_right hS (hPB.trans hBS)
  obtain ⟨T, hT⟩ := hT'.exists_splitMaximalTorus
  obtain ⟨μ, hμP, hμM, -⟩ := hK.exists_cocharacter_eq_of_isAlgClosed hG.baseChange hPK T
    (hMT.trans hT.ge)
  obtain ⟨g, hg⟩ := BialgHom.exists_comp_map_mkQuotient_centerDefiningIdeal_eq _
    ((toIdeal_le_toIdeal.mpr hμM.ge).trans (BialgHom.leviDefiningHopfIdeal_le_ker _)) hμM.le
  obtain ⟨l, hlP, hlM⟩ := h.reductive.multiplicativeType_center
    |>.exists_parabolicDefiningHopfIdeal_comp_eq _ g (hg.symm ▸ hμP.symm)
  have hlM := hlM M (hg.symm ▸ hμM.symm)
  refine ⟨_, hlP, hlM, ?_⟩
  -- The group `M` is reductive, so `U(l)` is the unipotent radical of `P(l) = P`, which is `N`.
  rw [h.eq_unipotentRadical (hP.geometricallyConnected hG.geometricallyConnected), ← hlP]
  exact (BialgHom.unipotentRadical_parabolicDefiningHopfIdeal_eq_of_reductive _
    (hlM.symm ▸ h.reductive)).symm

/-- **Every parabolic subgroup over `k` is the dynamic subgroup of a cocharacter over `k`.** Let `P`
cut out a parabolic subgroup of a reductive group `G` over a field `k` of characteristic zero. Then
`P = P(l)` for a cocharacter `l` of `G` over `k`, and `U(l)` is the unipotent radical of `P`. -/
theorem IsParabolic.exists_parabolicDefiningHopfIdeal_eq [CharZero k]
    (hG : reductiveCommHopfAlgProperty k G) (hP : IsParabolic k G.obj P) :
    ∃ l : G →ₐc[k] LaurentPolynomial k, parabolicDefiningHopfIdeal l = P ∧
      l.unipotentDefiningHopfIdeal = P.unipotentRadical := by
  have := hG.smooth
  obtain ⟨M, h⟩ := exists_isLeviDecomposition_unipotentRadical
    (hP.geometricallyConnected hG.geometricallyConnected)
  obtain ⟨l, h1, -, h2⟩ := h.exists_parabolicDefiningHopfIdeal_eq hG hP
  exact ⟨l, h1, h2⟩

/-- **A reductive group that is anisotropic modulo its center has no proper parabolic subgroup.**
Let `G` be a reductive group over a field `k` of characteristic zero whose cocharacters over `k` are
all central. Then the only parabolic subgroup of `G` defined over `k` is `G` itself, whose Hopf
ideal is `⊥`. -/
theorem IsParabolic.eq_bot_of_isAnisotropicModCenter [CharZero k]
    (hG : reductiveCommHopfAlgProperty k G) (ha : (BialgHom.id k G).IsAnisotropicModCenter)
    (hP : IsParabolic k G.obj P) : P = ⊥ := by
  obtain ⟨l, rfl, -⟩ := hP.exists_parabolicDefiningHopfIdeal_eq hG
  rw [← hG.leviDefiningHopfIdeal_eq_bot_iff,
    BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint]
  simpa using BialgHom.isAnisotropicModCenter_iff.mp ha l

end TauCeti.HopfIdeal
