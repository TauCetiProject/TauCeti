/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Invariant functions modulo a subgroup containing a Borel subgroup

Let `G` be a reduced affine group of finite type over an algebraically closed field `k` and let
`N` be a closed subgroup, cut out by the Hopf ideal `I`. Write `O(G)^N` for the algebra of
functions on `G` invariant under right translation by `N`.

When `Spec O(G)^N` represents the homogeneous quotient `G/N`, that quotient is affine, and it is
proper exactly when `N` contains a Borel subgroup of `G`. An affine scheme over `k` is proper
exactly when its coordinate algebra is finite-dimensional, so `O(G)^N` is finite-dimensional
exactly when `N` contains a Borel subgroup
(`TauCeti.HopfIdeal.finite_coinvariants_iff_exists_le_isBorelOverAlgClosed`).

If `N` contains a Borel subgroup, then `G/N` is proper whether or not it is affine, so a function on
`G` that is invariant under `N` is integral over `k`, being the pullback of a global function on
`G/N` (`TauCeti.HopfIdeal.IsBorelOverAlgClosed.isIntegral_of_mem_coinvariants`). If moreover `G` is
connected, its coordinate algebra is a domain, so the invariant functions are the constants
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.coinvariants_eq_bot_of_le`). A linearly reductive
subgroup with only constant invariant functions is the whole group. Hence a linearly reductive
closed subgroup of a connected group that contains a Borel subgroup is the whole group
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`). This applies to
a Borel subgroup that is a torus, tori being linearly reductive.

As everywhere for closed subgroups in Hopf coordinates, the order is reversed: `I ≤ B` says that
the subgroup cut out by `I` contains the subgroup cut out by `B`, and `I = ⊥` says that it is the
whole group.

## Main declarations

* `TauCeti.HopfIdeal.finite_coinvariants_iff_exists_le_isBorelOverAlgClosed`: when the spectrum
  of the invariants represents `G/N`, the invariants are finite-dimensional exactly when `N`
  contains a Borel subgroup.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.isIntegral_of_mem_coinvariants`: when `N` contains a Borel
  subgroup, every invariant function is integral over `k`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.coinvariants_eq_bot_of_le`: when moreover `G` is
  connected, the invariants are the constants.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`: a linearly
  reductive closed subgroup of a connected group that contains a Borel subgroup is the whole
  group.
* `TauCeti.HopfIdeal.IsParabolic.eq_bot_of_isLinearlyReductive`: over an arbitrary field, a
  linearly reductive parabolic subgroup of a smooth geometrically connected group is the whole
  group.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* M. Kohls, *A user friendly proof of Nagata's characterization of linearly reductive groups in
  positive characteristics*, Linear Multilinear Algebra 59 (2011), 271--278.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.9 and Chapter 12.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  [IsReduced G] {I : HopfIdeal k G}

/-- **An affine homogeneous quotient has finite-dimensional coordinate algebra exactly when the
subgroup contains a Borel subgroup.** Let `G` be a reduced affine group of finite type over an
algebraically closed field `k` and let `I` cut out a closed subgroup `N` such that the spectrum of
the algebra `O(G)^N` of right `N`-invariant functions represents the homogeneous quotient `G/N`.
Then `O(G)^N` is finite-dimensional over `k` exactly when `N` contains a Borel subgroup of `G`. -/
theorem finite_coinvariants_iff_exists_le_isBorelOverAlgClosed
    [IsIso (I.fppfHomogeneousQuotientToCoinvariantsPoints (H := G.obj))] :
    Module.Finite k I.coinvariants ↔
      ∃ B : HopfIdeal k G, IsBorelOverAlgClosed k G B ∧ I ≤ B := by
  -- As a scheme over `Spec k`, the quotient `Spec O(G)^N` has structure morphism `Spec` of the
  -- algebra map `k → O(G)^N`.
  have hstr : ((Spec (CommRingCat.of I.coinvariants)).asOver (Spec (CommRingCat.of k))).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k I.coinvariants)) :=
    (OverClass.asOver_hom _ _).trans specOverSpec_over
  -- The quotient is proper exactly when `N` contains a Borel subgroup, and a morphism of affine
  -- schemes is proper exactly when the ring map is finite. Rewriting by `hstr` leaves the
  -- underlying scheme of the over-object as the source of the morphism, so the last step is
  -- closed by `exact` rather than by a further rewrite.
  rw [← isProper_overHom_iff_exists_le_isBorelOverAlgClosed I
    I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants, hstr]
  exact ((IsProper.SpecMap_iff _).trans RingHom.finite_algebraMap).symm

omit [IsAlgClosed k] in
/-- **Invariant functions modulo a subgroup containing a Borel subgroup are integral.** Let `N` be a
closed subgroup of a reduced affine group `G` of finite type over an algebraically closed field `k`.
If `N` contains a Borel subgroup of `G`, then every function on `G` invariant under right
translation by `N` is integral over `k`. -/
theorem IsBorelOverAlgClosed.isIntegral_of_mem_coinvariants {B : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) {x : G} (hx : x ∈ I.coinvariants) :
    IsIntegral k x := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k G B).mp hB).1
  obtain ⟨_, _, _, _, _, m, hm, ⟨e⟩⟩ := I.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  have hprop := hB.isProper_projectiveOrbitToSpec_of_le hIB e
  -- The invariant map `G → Spec O(G)^N` factors through the proper scheme `G/N`.
  obtain ⟨p, f, hpf, hp⟩ : ∃ (p : Spec (.of G) ⟶ Comodule.projectiveOrbitScheme (H := G) m hm)
      (f : Comodule.projectiveOrbitScheme (H := G) m hm ⟶ Spec (.of I.coinvariants)),
      p ≫ f = Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom) ∧
        p ≫ Comodule.projectiveOrbitToSpec (H := G) m hm =
          Spec.map (CommRingCat.ofHom (algebraMap k G)) :=
    ⟨(_root_.CommHopfAlgCat.representedQuotientProjection G.obj I e).left,
      (_root_.CommHopfAlgCat.representedQuotientDesc G.obj I e _
        fun _ g n ↦ I.mapMulEquiv_mul_comp_specMap_coinvariants g n).left,
      congrArg CommaMorphism.left <|
        _root_.CommHopfAlgCat.representedQuotientProjection_comp_desc G.obj I e _ _,
      Over.w (_root_.CommHopfAlgCat.representedQuotientProjection G.obj I e)⟩
  set s := Comodule.projectiveOrbitToSpec (H := G) m hm
  -- Global functions on a proper scheme are integral over `k`.
  have hint : ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.IsIntegral :=
    RingHom.IsIntegral.trans _ _
      (RingHom.isIntegral_of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
      (isIntegral_appTop_of_universallyClosed s)
  have hz := (hint (f.appTop ((Scheme.ΓSpecIso (.of I.coinvariants)).inv ⟨x, hx⟩))).map
    (p.appTop ≫ (Scheme.ΓSpecIso (.of G)).hom).hom
  have hzx : (Scheme.ΓSpecIso (.of I.coinvariants)).inv ≫ f.appTop ≫ p.appTop ≫
      (Scheme.ΓSpecIso (.of G)).hom = CommRingCat.ofHom I.coinvariants.val.toRingHom := by
    rw [← Scheme.Hom.comp_appTop_assoc, hpf, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hk : (Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ p.appTop ≫ (Scheme.ΓSpecIso (.of G)).hom =
      CommRingCat.ofHom (algebraMap k G) := by
    rw [← Scheme.Hom.comp_appTop_assoc, hp, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have h₁ := congr($(hzx).hom ⟨x, hx⟩)
  have h₂ := congr($(hk).hom)
  rw [← CommRingCat.hom_comp] at hz
  simp only [Category.assoc] at hz
  rw [h₂] at hz
  exact (congrArg (algebraMap k G).IsIntegralElem h₁).mp hz

omit [IsAlgClosed k] in
/-- **Functions invariant under a subgroup containing a Borel subgroup are constant.** Let `N` be a
closed subgroup of a reduced connected affine group `G` of finite type over an algebraically closed
field. If `N` contains a Borel subgroup of `G`, then every function on `G` that is invariant under
right translation by `N` is constant. The quotient `G/N` need not be affine. -/
theorem IsBorelOverAlgClosed.coinvariants_eq_bot_of_le [ConnectedSpace (PrimeSpectrum G)]
    {B : HopfIdeal k G} (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) : I.coinvariants = ⊥ := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k G B).mp hB).1
  -- The coordinate algebra of a reduced connected affine group of finite type over `k` is a domain.
  have : IsDomain G := _root_.CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k G.obj
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (⟨x, hB.isIntegral_of_mem_coinvariants hIB hx⟩ : integralClosure k G)
  exact Algebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

omit [IsAlgClosed k] in
/-- **A linearly reductive closed subgroup of a connected group that contains a Borel subgroup
is the whole group.** Let `G` be a reduced connected affine group of finite type over an
algebraically closed field, and let `I` cut out a linearly reductive closed subgroup `N` that
contains the Borel subgroup cut out by `B`. Then `I = ⊥`, that is `N = G`.

Taking `I = B`, a Borel subgroup of `G` that is linearly reductive, for instance a torus, is
equal to `G`. Connectedness is needed: the trivial subgroup of a nontrivial finite constant group
is linearly reductive and is a Borel subgroup. -/
theorem IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive
    [ConnectedSpace (PrimeSpectrum G)] {B : HopfIdeal k G} (hB : IsBorelOverAlgClosed k G B)
    (hIB : I ≤ B) (hlr : Coalgebra.IsLinearlyReductive.{u, u, u} k (G ⧸ I.toIdeal)) :
    I = ⊥ := by
  exact eq_bot_of_coinvariants_eq_bot_of_isLinearlyReductive hlr (hB.coinvariants_eq_bot_of_le hIB)

/-- **A linearly reductive parabolic subgroup is the whole group.** Let `G` be a smooth
geometrically connected affine group over a field `k`, not assumed to be algebraically closed, and
let `P` be a parabolic `k`-subgroup, cut out by `I`. If `P` is linearly reductive, then `P = G`. -/
theorem IsParabolic.eq_bot_of_isLinearlyReductive {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.Smooth k H] (hH : geometricallyConnectedCommHopfAlgProperty k H)
    {I : HopfIdeal k H} (hI : IsParabolic k H I)
    (hlr : Coalgebra.IsLinearlyReductive.{u, u, u} k (H ⧸ I.toIdeal)) : I = ⊥ := by
  let K := AlgebraicClosure k
  let G : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.baseChange (K := K)
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  have : Algebra.Smooth K G := Algebra.Smooth.baseChange k H K
  have : IsReduced G := isReduced_of_smooth K G
  have : ConnectedSpace (PrimeSpectrum G) := hH.connectedSpace_algebraicClosureBaseChange
  obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
  refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K) ?_
  rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
  exact hJ.eq_bot_of_le_of_isLinearlyReductive (G := G) hIJ
    (isLinearlyReductive_quotient_baseChangeHopfIdeal I K hlr)

end TauCeti.HopfIdeal
