/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Functions invariant under a parabolic subgroup

Let `G` be a reduced connected affine group of finite type over an algebraically closed field `k`,
let `N` be a closed subgroup, cut out by the Hopf ideal `I`, and write `O(G)^N` for the algebra of
functions on `G` invariant under right translation by `N`. If `N` contains a Borel subgroup, then
every `N`-invariant function on `G` is constant, whether or not `G/N` is affine. Indeed `G/N` is an
orbit in a projective space, it is proper and maps onto `Spec O(G)^N`, so `O(G)^N` is integral over
`k`, and it is a domain. For a parabolic subgroup of a smooth geometrically connected affine group
over an arbitrary field, the statement descends from the algebraic closure.

As everywhere for closed subgroups in Hopf coordinates, the order is reversed: `I ≤ B` says that
the subgroup cut out by `I` contains the subgroup cut out by `B`.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.coinvariants_eq_bot_of_le`: when `G` is reduced and
  connected and `N` contains a Borel subgroup, the invariants are the constants.
* `TauCeti.HopfIdeal.IsParabolic.coinvariants_eq_bot`: the functions on a smooth geometrically
  connected group invariant under a parabolic subgroup are the constants.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k]

/-- **Invariant functions of a subgroup containing a Borel subgroup are constant.** Let `N` be a
closed subgroup, cut out by `I`, of a reduced connected affine group `G` of finite type over an
algebraically closed field. If `N` contains a Borel subgroup of `G`, then every function on `G` that
is invariant under right translation by `N` is constant. The quotient `G/N` need not be affine. -/
theorem IsBorelOverAlgClosed.coinvariants_eq_bot_of_le {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    [IsReduced G] [ConnectedSpace (PrimeSpectrum G)] {I B : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) : I.coinvariants = ⊥ := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k G B).mp hB).1
  -- The coordinate algebra of a reduced connected affine group of finite type over `k` is a domain.
  have : IsDomain G :=
    _root_.CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k G.obj
  -- The quotient `X = G/N` is an orbit in a projective space, and it is proper.
  obtain ⟨V, _, _, _, _, v, hv, ⟨e⟩⟩ := I.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  let X := Over.mk (Comodule.projectiveOrbitToSpec (H := G) v hv)
  have hX : IsProper X.hom :=
    (isProper_overHom_iff_exists_le_isBorelOverAlgClosed (X := X) I e).mpr ⟨B, hB, hIB⟩
  -- Over `Spec k`, the morphism `q : G → Y = Spec O(G)^N` factors through `p : G → X`, as `p ≫ f`.
  -- The scheme `Y.left` is `Spec O(G)^N` by definition (`OverClass.asOver_left`).
  let Y := (Spec (CommRingCat.of I.coinvariants)).asOver (Spec (CommRingCat.of k))
  have hY : Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k I.coinvariants)) :=
    (OverClass.asOver_hom _ _).trans specOverSpec_over
  let q := (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
    (Spec (CommRingCat.of k))
  have hql : q.left = Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom) :=
    OverClass.asOverHom_left _ _
  have hq (A : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := G) A)
      (n : CommHopfAlgCat.quotientPointsSubgroup G.obj I A) :=
    I.mapMulEquiv_mul_comp_specMap_coinvariants g n
  let p := _root_.CommHopfAlgCat.representedQuotientProjection G.obj I (X := X) e
  let f : X ⟶ Y := _root_.CommHopfAlgCat.representedQuotientDesc G.obj I e q hq
  have hpf : p ≫ f = q :=
    _root_.CommHopfAlgCat.representedQuotientProjection_comp_desc G.obj I e q hq
  -- The morphism `f` is dominant, because `O(G)^N → O(G)` is injective, and it is closed. So it is
  -- surjective, `Spec O(G)^N` is universally closed over `k`, and `O(G)^N` is integral over `k`.
  have : IsDominant (p.left ≫ f.left) := by
    rw [← Over.comp_left, hpf, hql]
    exact ⟨RingHom.denseRange_comap_of_injective _ Subtype.val_injective⟩
  have : IsDominant f.left := .of_comp p.left f.left
  have : IsAffineHom Y.hom :=
    hY ▸ (inferInstance : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k I.coinvariants))))
  have : UniversallyClosed (f.left ≫ Y.hom) := Over.w f ▸ hX.toUniversallyClosed
  have : UniversallyClosed f.left := .of_comp_of_isSeparated _ Y.hom
  have : Surjective f.left :=
    surjective_of_isDominant_of_isClosed_range _ f.left.isClosedMap.isClosed_range
  have hint : (algebraMap k I.coinvariants).IsIntegral :=
    IsIntegralHom.SpecMap_iff.mp <| hY ▸ IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr
      ⟨UniversallyClosed.of_comp_surjective f.left Y.hom, inferInstance⟩
  have : Algebra.IsIntegral k I.coinvariants := ⟨hint⟩
  -- An integral domain extension of an algebraically closed field is trivial.
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (⟨x, hx⟩ : I.coinvariants)
  exact Algebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

/-- **Functions invariant under a parabolic subgroup are constant.** Let `P` be a parabolic subgroup
of a smooth geometrically connected affine group `G` over a field, cut out by `I`. Then a function
on `G` that is invariant under right translation by `P` is constant. -/
theorem IsParabolic.coinvariants_eq_bot {H : CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
    {I : HopfIdeal k H} (hI : IsParabolic k H I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) : I.coinvariants = ⊥ := by
  let K := AlgebraicClosure k
  let G : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.baseChange (K := K)
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  have : Algebra.Smooth K G := Algebra.Smooth.baseChange k H K
  have : IsReduced G := isReduced_of_smooth K G
  have : ConnectedSpace (PrimeSpectrum G) := hH.connectedSpace_algebraicClosureBaseChange
  obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
  have hbot := hJ.coinvariants_eq_bot_of_le (G := G) hIJ
  -- Both sides are subspaces, so the inclusion may be checked over the algebraic closure.
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hx' : (1 : K) ⊗ₜ[k] x ∈
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).coinvariants :=
    CommHopfAlgCat.tmul_mem_coinvariants_baseChangeHopfIdeal I 1 hx
  rw [hbot] at hx'
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hx'
  rw [← Subalgebra.mem_toSubmodule, ← Submodule.one_tmul_mem_baseChange_iff (A := K), ← hc,
    Algebra.TensorProduct.algebraMap_apply]
  exact Submodule.tmul_mem_baseChange_of_mem _ (one_mem (⊥ : Subalgebra k H))

end TauCeti.HopfIdeal
