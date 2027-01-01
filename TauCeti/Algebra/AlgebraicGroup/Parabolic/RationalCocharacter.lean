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
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Descent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Product
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Existence
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Connected
import TauCeti.Algebra.AlgebraicGroup.Parabolic.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.WeylInvariant
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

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

Over `k`, this gives a cocharacter over the algebraic closure which factors through the center of
`M`. The center is a group of multiplicative type defined over `k`, so the sum of the Galois
conjugates of the cocharacter is defined over `k` and has the same dynamic subgroups
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_parabolicDefiningHopfIdeal_comp_eq`).

## Main results

* `TauCeti.HopfIdeal.IsLeviDecomposition.dynamic_eq_of_le`: if `P(λ) ⊆ P`, `M ⊆ Z(λ)` and
  `N ⊆ U(λ)` for a Levi decomposition `P = N ⋊ M`, then these are equalities.
* `TauCeti.HopfIdeal.IsLeviDecomposition.exists_cocharacter_dynamic_eq`: the cocharacter of a split
  maximal torus of `M` over an algebraically closed field.
* `TauCeti.HopfIdeal.IsLeviDecomposition.exists_dynamic_eq`: the cocharacter over `k` for a Levi
  decomposition over `k`.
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

/-- **A Levi decomposition bounded by dynamic subgroups.** Let `P = N ⋊ M` be a Levi decomposition
and let `l` be a cocharacter with `P(l) ⊆ P`, `N ⊆ U(l)` and `M ⊆ Z(l)`. Then `P(l) = P`,
`Z(l) = M` and `U(l) = N`. The hypotheses are stated for Hopf ideals, which reverse the
inclusions. -/
theorem IsLeviDecomposition.dynamic_eq_of_le (h : P.IsLeviDecomposition N M)
    {l : G →ₐc[k] LaurentPolynomial k} (hP : P ≤ parabolicDefiningHopfIdeal l)
    (hN : l.unipotentDefiningHopfIdeal ≤ N) (hM : leviDefiningHopfIdeal l ≤ M) :
    parabolicDefiningHopfIdeal l = P ∧ leviDefiningHopfIdeal l = M ∧
      l.unipotentDefiningHopfIdeal = N := by
  have hNA (A : CommAlgCat.{u} k) := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj hN A
  have hMA (A : CommAlgCat.{u} k) := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj hM A
  have hle {I J : HopfIdeal k G} (hIJ : ∀ A : CommAlgCat.{u} k,
      CommHopfAlgCat.quotientPointsSubgroup G.obj J A ≤
        CommHopfAlgCat.quotientPointsSubgroup G.obj I A) : I ≤ J :=
    (le_iff_forall_quotientPointsSubgroup_le (H := G.obj) I J).mpr hIJ
  have hU (A : CommAlgCat.{u} k) :=
    BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := A) l
  have hZ (A : CommAlgCat.{u} k) := quotientPointsSubgroup_leviDefiningHopfIdeal (A := A) l
  have hPl : parabolicDefiningHopfIdeal l = P := by
    refine le_antisymm (hle fun A p hp ↦ ?_) hP
    obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A p hp
    exact mul_mem
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal A (hNA A hn))
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l) A (hMA A hm))
  have hdisj (A : CommAlgCat.{u} k) {g : HopfAlgebra.points (R := k) (H := G) A}
      (h1 : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj l.unipotentDefiningHopfIdeal A)
      (h2 : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (leviDefiningHopfIdeal l) A) :
      g = 1 :=
    Subgroup.mem_bot.mp ((unipotent_inf_levi (A := A) (l := l)).le ⟨(hU A).le h1, (hZ A).le h2⟩)
  refine ⟨hPl, le_antisymm hM (hle fun A z hz ↦ ?_), le_antisymm hN (hle fun A u hu ↦ ?_)⟩
  · obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A z
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        (hPl.ge.trans (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)) A hz)
    have hn1 : n = 1 := hdisj A (hNA A hn) ((Subgroup.mul_mem_cancel_right _ (hMA A hm)).mp hz)
    simpa [hn1] using hm
  · obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A u
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        (hPl.ge.trans l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal) A hu)
    have hm1 : m = 1 := hdisj A ((Subgroup.mul_mem_cancel_left _ (hNA A hn)).mp hu) (hMA A hm)
    simpa [hm1] using hn

/-- For a regular cocharacter `ψ` of a split maximal torus of a reductive group in characteristic
zero, `U(ψ)` is the unipotent radical of `P(ψ)`, since `Z(ψ)` is the torus. -/
private theorem unipotentRadical_parabolicDefiningHopfIdeal_cocharacter_eq [CharZero k]
    (hG : reductiveCommHopfAlgProperty k G) {r : ℕ} (T : SplitMaximalTorus k G.obj r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      DiagonalizableGroup.pairing α ψ ≠ 0) :
    (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).unipotentRadical =
      (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal := by
  have := hG.smooth
  rw [BialgHom.unipotentRadical_parabolicDefiningHopfIdeal_eq_iff,
    T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hG hψ,
    unipotentRadical_eq_augmentation_iff]
  exact T.isMaximalTorus_definingIdeal.torus.reductive.unipotentRadicalDefiningIdeal_eq_augmentation

/-- The coordinate map of the inclusion of a split maximal torus of `G` in a closed subgroup `M`
that contains it. -/
private theorem exists_comp_mkQuotient_eq_coordinateMap {r : ℕ} (T : SplitMaximalTorus k G.obj r)
    (hMT : M ≤ T.definingIdeal) :
    ∃ πM : CommHopfAlgCat.quotient G.obj M →ₐc[k]
        MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      πM.comp (CommHopfAlgCat.mkQuotient G.obj M).hom = T.coordinateMap.hom ∧
        Function.Surjective πM := by
  let πM := Bialgebra.Quotient.liftBialgHom M.toIdeal T.coordinateMap.hom
    fun x hx ↦ (T.mem_definingIdeal x).mp (hMT hx)
  have hπM : πM.comp (CommHopfAlgCat.mkQuotient G.obj M).hom = T.coordinateMap.hom :=
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  refine ⟨πM, hπM, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := T.surjective y
  exact ⟨(CommHopfAlgCat.mkQuotient G.obj M).hom x, by rw [← BialgHom.comp_apply, hπM, hx]⟩

/-- **A cocharacter fixed by the Weyl group of `M` centralizes `M`.** Let `M` cut out a reductive
closed subgroup of a group `G` over an algebraically closed field, containing the split maximal
torus `T` of `G`, and let `πM` be the coordinate map of the inclusion of `T` in `M`. If a
cocharacter `μ` of `T` is fixed by the Weyl group of `T` in `M`, then `M ⊆ Z(μ)`. -/
private theorem leviDefiningHopfIdeal_cocharacter_le_of_forall_comp_eq [IsAlgClosed k]
    (hM : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G M)) {r : ℕ}
    (T : SplitMaximalTorus k G.obj r)
    {πM : CommHopfAlgCat.quotient G.obj M →ₐc[k]
      MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hπM : πM.comp (CommHopfAlgCat.mkQuotient G.obj M).hom = T.coordinateMap.hom)
    (hπMs : Function.Surjective πM)
    {μ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hμ : ∀ w ∈ BialgHom.weylGroup πM hπMs, μ.comp w.toMonoidHom = μ) :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter μ) ≤ M := by
  have hmk := CommHopfAlgCat.mkQuotient_surjective G.obj M
  have hMT : M ≤ T.definingIdeal := fun x hx ↦ by
    rw [T.mem_definingIdeal, ← hπM, BialgHom.comp_apply,
      (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hx, map_zero]
  -- The torus `T` is a maximal torus of `M`.
  have hTM : IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient G M).obj
      (kerOfSurjective πM hπMs) := by
    convert T.isMaximalTorus_definingIdeal.map_of_le hMT
    refine le_antisymm (fun y hy ↦ ?_) (map_le_iff.mpr fun x hx ↦ ?_)
    · obtain ⟨x, rfl⟩ := hmk y
      rw [mem_kerOfSurjective, ← BialgHom.comp_apply, hπM] at hy
      exact mem_map_of_mem _ ((T.mem_definingIdeal x).mpr hy)
    · rw [mem_kerOfSurjective]
      exact (congr($hπM x)).trans ((T.mem_definingIdeal x).mp hx)
  have hc := hM.isCentralPoint_cocharacter_of_forall_comp_eq πM hπMs hTM hμ
  rw [← BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint,
    BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective _ hmk, BialgHom.cocharacter_comp,
    hπM] at hc
  exact ((map_eq_bot_iff_le_ker _ _ hmk).mp hc).trans_eq (kerOfSurjective_mkBialgHom M)

/-- **Parabolic subgroups over an algebraically closed field of characteristic zero are dynamic.**
Let `P = N ⋊ M` be a Levi decomposition of a parabolic subgroup of a reductive group `G`, and let
`T` be a split maximal torus of `G` contained in `M`. Then there is a cocharacter `μ` of `T` with
`P(μ) = P`, `Z(μ) = M` and `U(μ) = N`. -/
theorem IsLeviDecomposition.exists_cocharacter_dynamic_eq [CharZero k]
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
  have hNψ : (π.cocharacter ψ).unipotentDefiningHopfIdeal ≤ N := by
    rw [← unipotentRadical_parabolicDefiningHopfIdeal_cocharacter_eq hG T hψ,
      h.eq_unipotentRadical hP.geometricallyConnected, unipotentRadical_le_unipotentRadical_iff hPB]
    have hBP : IsParabolicOverAlgClosed k G _ := hB.isParabolicOverAlgClosed
    exact hBP.le_unipotentRadical_of_le hPB
  obtain ⟨πM, hπM, hπMs⟩ := exists_comp_mkQuotient_eq_coordinateMap T hMT
  let := Fintype.ofFinite (BialgHom.weylGroup πM hπMs)
  -- The product of the translates of `ψ` by the Weyl group of `T` in `M`, which is fixed by it.
  let μ := ∏ w : BialgHom.weylGroup πM hπMs, ψ.comp (w : MulAut _).toMonoidHom
  have hμ (w) (hw : w ∈ BialgHom.weylGroup πM hπMs) : μ.comp w.toMonoidHom = μ := by
    refine (map_prod (MonoidHom.compHom' w.toMonoidHom) _ _).trans ?_
    exact Fintype.prod_equiv (Equiv.mulRight ⟨w, hw⟩) _ _ fun _ ↦ rfl
  -- The translates are conjugates of `ψ` by points of `M`, hence of `P`.
  have hW (w : BialgHom.weylGroup πM hπMs) :
      ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj P (.of k k),
        (π.cocharacter ψ).conjCocharacter g =
          π.cocharacter (ψ.comp (w : MulAut _).toMonoidHom) := by
    obtain ⟨g, hg⟩ :=
      (BialgHom.mem_weylGroup_iff_exists_conjugatesBy_mapDomain πM hπMs
        (CommHopfAlgCat.mkQuotient_surjective G.obj M)).mp w.property
    rw [hπM] at hg
    exact ⟨_, CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_right _
      (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ _ g),
      hg.conjCocharacter_cocharacter ψ⟩
  refine ⟨μ, h.dynamic_eq_of_le ?_ ?_ ?_⟩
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
  · exact leviDefiningHopfIdeal_cocharacter_le_of_forall_comp_eq h.reductive T hπM hπMs hμ

/-- **A cocharacter centralized by `M` factors through the center of `M`, over the ground field.**
Let `M` cut out a closed subgroup of `G`, and let `f` be a cocharacter of `G_K` over an extension
field `K` of `k`, whose centralizer is `M_K`. Then `f` factors through the base change to `K` of the
center of `M`. -/
private theorem exists_comp_map_mkQuotient_centerDefiningIdeal_eq {K : Type u} [Field K]
    [Algebra k K] (f : K ⊗[k] G →ₐc[K] LaurentPolynomial K)
    (hf : leviDefiningHopfIdeal f = CommHopfAlgCat.baseChangeHopfIdeal (K := K) M) :
    ∃ g : K ⊗[k] (CommHopfAlgCat.quotient (CommHopfAlgCat.quotient G.obj M)
        (CommHopfAlgCat.centerDefiningIdeal (CommHopfAlgCat.quotient G.obj M))) →ₐc[K]
          LaurentPolynomial K,
      g.comp (Bialgebra.TensorProduct.map (.id K K)
        ((CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient G.obj M)
          (CommHopfAlgCat.centerDefiningIdeal _)).hom.comp
            (CommHopfAlgCat.mkQuotient G.obj M).hom)) = f := by
  let f' : CommHopfAlgCat.baseChange (K := K) G.obj ⟶ .of K (LaurentPolynomial K) :=
    CommHopfAlgCat.ofHom f
  let p := CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient G.obj M)
  have hp : Function.Surjective p.hom :=
    CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  have hMf : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) M).toIdeal ≤
      RingHom.ker f'.hom.toAlgHom.toRingHom := hf ▸ f.leviDefiningHopfIdeal_le_ker
  let g := CommHopfAlgCat.baseChangeLiftQuotient M f' hMf
  have hg : p ≫ g = f' :=
    CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient M f' hMf
  have hc : leviDefiningHopfIdeal g.hom = ⊥ := by
    rw [BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective p.hom hp,
      map_eq_bot_iff_le_ker _ _ hp, ← CommHopfAlgCat.hom_comp, hg]
    refine hf.trans_le fun x hx ↦ (mem_kerOfSurjective _ _).mpr <| RingHom.mem_ker.mp <|
      CommHopfAlgCat.baseChangeHopfIdeal_toIdeal_le_ker_baseChangeMap M _ (fun y hy ↦ ?_) hx
    exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hy
  rw [BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint,
    CommHopfAlgCat.isCentralPoint_iff_forall_mem_centerDefiningIdeal] at hc
  let Z := CommHopfAlgCat.centerDefiningIdeal (CommHopfAlgCat.quotient G.obj M)
  have hZ : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) Z).toIdeal ≤
      RingHom.ker g.hom.toAlgHom.toRingHom := by
    rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    exact fun x hx ↦ hc x hx
  refine ⟨(CommHopfAlgCat.baseChangeLiftQuotient Z g hZ).hom, ?_⟩
  rw [← CommHopfAlgCat.hom_comp, ← CommHopfAlgCat.hom_baseChangeMap, ← CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.baseChangeMap_comp, Category.assoc,
    CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient, hg]
  rfl

/-- **Levi decompositions of parabolic subgroups are dynamic.** Let `P` cut out a parabolic subgroup
of a reductive group `G` over a field `k` of characteristic zero, and let `P = N ⋊ M` be a Levi
decomposition over `k`. Then there is a cocharacter `l` of `G` over `k` with `P(l) = P`, `Z(l) = M`
and `U(l) = N`. The group `G` need not contain a split maximal torus or a Borel subgroup
over `k`. -/
theorem IsLeviDecomposition.exists_dynamic_eq [CharZero k]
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
  obtain ⟨μ, hμP, hμM, -⟩ := hK.exists_cocharacter_dynamic_eq hG.baseChange hPK T (hMT.trans hT.ge)
  obtain ⟨g, hg⟩ := exists_comp_map_mkQuotient_centerDefiningIdeal_eq _ hμM
  obtain ⟨l, hlP, hlM⟩ := h.reductive.multiplicativeType_center
    |>.exists_parabolicDefiningHopfIdeal_comp_eq _ g (hg.symm ▸ hμP.symm)
  have hlM := hlM M (hg.symm ▸ hμM.symm)
  refine ⟨_, hlP, hlM, ?_⟩
  -- The group `M` is reductive, so `U(l)` is the unipotent radical of `P(l) = P`, which is `N`.
  rw [h.eq_unipotentRadical (hP.geometricallyConnected hG.geometricallyConnected), ← hlP, eq_comm,
    BialgHom.unipotentRadical_parabolicDefiningHopfIdeal_eq_iff, hlM,
    unipotentRadical_eq_augmentation_iff]
  exact h.reductive.unipotentRadicalDefiningIdeal_eq_augmentation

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
  obtain ⟨l, h1, -, h2⟩ := h.exists_dynamic_eq hG hP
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
