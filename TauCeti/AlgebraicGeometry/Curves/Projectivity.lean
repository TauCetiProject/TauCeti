/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
import TauCeti.AlgebraicGeometry.CartierDivisor.Picard
import TauCeti.AlgebraicGeometry.Curves.AffineOrProper
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Japanese

/-!
# Proper curves are projective

Let `X` be a curve over a field `k`: an integral scheme, proper over `k`, of dimension one. Then
`X` is projective over `k`: it is a closed subscheme, over `k`, of the projective space
`Proj (Sym_k V)` of a finite-dimensional `k`-vector space `V`
(`AlgebraicGeometry.Scheme.isProjectiveOver_of_isCurveOver`). The curve may be singular, and
`k` is arbitrary.

Every open subset of `X` other than `X` itself is affine
(`AlgebraicGeometry.Scheme.isAffineOpen_of_ne_top_of_topologicalKrullDim_le_one`), so it suffices
to find a line bundle with two global sections that both vanish somewhere and do not vanish
simultaneously (`TauCeti.AlgebraicGeometry.InvertibleSheaf.isProjectiveOver_of_isAffineOpen`).
They are the canonical sections of the divisors of zeros and of poles of a suitable rational
function `f`, which are linearly equivalent:

* the local rings of `X` are integrally closed on a nonempty open subset, since the rings of
  sections of affine opens of `X` are N-1, so some closed point `p` has a discrete valuation ring
  as local ring;
* the complement `U` of `p` is affine, and `f` is a regular function on `U` vanishing somewhere on
  `U`. It is not regular at `p`, since the global functions on `X` form a field, so `f⁻¹` is
  regular and vanishes at `p`;
* gluing the equation `f` on `U` with the trivial equation near `p`, and the trivial equation on
  `U` with the equation `f⁻¹` near `p`, gives effective Cartier divisors `P` and `N` with
  `P = N + div f`, so `𝒪_X(P) ≅ 𝒪_X(N)`. Their canonical sections vanish exactly on the zeros of
  `f` and at `p` respectively.

This is the generality the regular case lacks: a regular proper curve is also the two-chart model
of its function field, embedded by a complete linear system in
`TauCeti.AlgebraicGeometry.twoChartModel.exists_isClosedImmersion_proj`.

## Main results

* `AlgebraicGeometry.Scheme.isProjectiveOver_of_isCurveOver`: **a proper curve over a field is
  projective**.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise III.5.8 (a proper scheme
  of dimension one over an algebraically closed field is projective).
* [Stacks Project, Lemma 33.43.4](https://stacks.math.columbia.edu/tag/0A26), whose consequence
  that the open subsets of a proper curve other than the curve itself are affine is the input
  here.
-/

public section

open CategoryTheory TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme

/-- In an irreducible Jacobson scheme with more than one point, every nonempty open subset contains
a point other than the generic point: otherwise the generic point would be closed, hence the only
point. -/
private lemma exists_mem_ne_genericPoint {X : Scheme.{u}} [IrreducibleSpace X] [JacobsonSpace X]
    [Nontrivial X] {V : X.Opens} (hV : (V : Set X).Nonempty) : ∃ x ∈ V, x ≠ genericPoint X := by
  obtain ⟨x, hxV, hx⟩ := nonempty_inter_closedPoints hV V.isOpen.isLocallyClosed
  refine ⟨x, hxV, fun hxη ↦ not_subsingleton X ⟨fun y z ↦ ?_⟩⟩
  have hy := (genericPoint_spec X).specializes (Set.mem_univ y)
  have hz := (genericPoint_spec X).specializes (Set.mem_univ z)
  rw [← hxη] at hy hz
  exact (hy.mem_closed hx rfl).trans (hz.mem_closed hx rfl).symm

/-- An integral scheme of dimension one, locally of finite type over a field `k`, has a point other
than the generic point whose local ring is a discrete valuation ring: the ring of sections of a
nonempty affine open is N-1, so it becomes integrally closed after inverting a nonzero element. -/
private lemma exists_ne_genericPoint_isDiscreteValuationRing (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X = 1) :
    ∃ p : X, p ≠ genericPoint X ∧ IsDiscreteValuationRing (X.presheaf.stalk p) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have : Nontrivial X := nontrivial_of_topologicalKrullDim_pos (by rw [hX]; decide)
  obtain ⟨A, hA, hηA, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint X))
  have : Nonempty A := ⟨⟨_, hηA⟩⟩
  have := isJapanese_sections_of_locallyOfFiniteType (X ↘ Spec (.of k)) hA
  obtain ⟨s, hs, _⟩ := Ring.IsN1.exists_isIntegrallyClosed_localization_away (R := Γ(X, A))
  have := hA.isLocalization_basicOpen s
  have : IsIntegrallyClosed Γ(X, X.basicOpen s) := .of_equiv
    (IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) _).toRingEquiv
  obtain ⟨p, hp, hpη⟩ := exists_mem_ne_genericPoint
    ((Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff _).not.mpr hs))
  have : Nonempty (X.basicOpen s) := ⟨⟨p, hp⟩⟩
  have := (hA.basicOpen s).isIntegrallyClosed_iff_forall_stalk.mp ‹_› p hp
  refine ⟨p, hpη, IsDiscreteValuationRing.of_ringKrullDim_eq_one ?_⟩
  rw [ringKrullDim_stalk_eq_coheight, (coheight_eq_one_iff_ne_genericPoint hX.le).mpr hpη,
    WithBot.coe_one]

/-- A function `s` on `V` whose rational function is `g` does not vanish at a point `x` of `V`
exactly when `g⁻¹` is regular at `x`. -/
private lemma mem_basicOpen_iff_inv_mem_range {X : Scheme.{u}} [IsIntegral X] {V : X.Opens}
    [Nonempty V] {s : Γ(X, V)} {g : X.functionFieldˣ} (hs : X.germToFunctionField V s = g)
    {x : X} (hx : x ∈ V) :
    x ∈ X.basicOpen s ↔ ((g⁻¹ : X.functionFieldˣ) : X.functionField) ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have hgx : algebraMap _ X.functionField (X.presheaf.germ V x hx s) = g := by
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, hs]
  rw [X.mem_basicOpen s x hx]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u⁻¹ : (X.presheaf.stalk x)ˣ), ?_⟩
    have h : algebraMap _ X.functionField ((u⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x) *
        algebraMap _ X.functionField (u : X.presheaf.stalk x) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hu, hgx, mul_eq_one_iff_eq_inv₀ g.ne_zero] at h
    rw [h, Units.val_inv_eq_inv_val]
  · rintro ⟨c, hc⟩
    refine IsUnit.of_mul_eq_one c (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
    rw [map_mul, hgx, hc, map_one, Units.mul_inv]

/-- A Cartier divisor with a regular equation on `U` and trivial on `W`, where `U ⊔ W = ⊤`, is
effective, and its canonical section vanishes exactly where the equation does. -/
private lemma exists_isEffective_nonvanishingLocus_eq {X : Scheme.{u}} [IsIntegral X]
    {U W : X.Opens} [Nonempty U] [Nonempty W] (hUW : U ⊔ W = ⊤) {D : CartierDivisor X}
    {f : X.functionFieldˣ} {a : Γ(X, U)} (ha : X.germToFunctionField U a = f)
    (hDU : D |_ U = rationalUnitClass X U (Additive.ofMul f)) (hDW : D |_ W = 0) :
    ∃ hD : D.IsEffective, D.sheaf.nonvanishingLocus hD.canonicalSection = X.basicOpen a ⊔ W := by
  have hDW' : rationalUnitClass X W (Additive.ofMul 1) = D |_ W := by
    rw [hDW, ofMul_one, map_zero]
  have hD : D.IsEffective := CartierDivisor.isEffective_iff_exists.mpr fun x ↦ by
    by_cases hx : x ∈ U
    · refine ⟨f, CartierDivisor.isLocalEquationAt_of_rationalUnitClass_eq hDU.symm hx, ?_⟩
      rw [← ha, ← Scheme.algebraMap_germ_eq_germToFunctionField X hx]
      exact RingHom.mem_range_self _ _
    · have hxW : x ∈ W := (Opens.mem_sup.mp (hUW ▸ Opens.mem_top x)).resolve_left hx
      exact ⟨1, CartierDivisor.isLocalEquationAt_of_rationalUnitClass_eq hDW' hxW,
        Subring.one_mem _⟩
  refine ⟨hD, ?_⟩
  have hU := hD.inf_nonvanishingLocus_canonicalSection hDU.symm ha
  have hW := hD.inf_nonvanishingLocus_canonicalSection hDW' (a := 1) (by simp)
  rw [X.basicOpen_one] at hW
  calc D.sheaf.nonvanishingLocus hD.canonicalSection
      = (U ⊔ W) ⊓ D.sheaf.nonvanishingLocus hD.canonicalSection := by rw [hUW, top_inf_eq]
    _ = X.basicOpen a ⊔ W := by rw [inf_sup_right, hU, hW]

/-- **The divisors of zeros and of poles.** Let `U` and `W` be open subsets covering an integral
scheme, and `f` a rational function regular on `U` whose inverse is regular on `W`. Then
`div f = P - N` for effective Cartier divisors `P` and `N`, whose canonical sections vanish exactly
at the zeros of `f` on `U` and at the zeros of `f⁻¹` on `W` respectively. -/
private lemma exists_isEffective_eq_add_principalCartierDivisor {X : Scheme.{u}} [IsIntegral X]
    {U W : X.Opens} [Nonempty U] [Nonempty W] (hUW : U ⊔ W = ⊤) {f : X.functionFieldˣ}
    {a : Γ(X, U)} (ha : X.germToFunctionField U a = f) {b : Γ(X, W)}
    (hb : X.germToFunctionField W b = ((f⁻¹ : X.functionFieldˣ) : X.functionField)) :
    ∃ (P N : CartierDivisor X) (hP : P.IsEffective) (hN : N.IsEffective),
      P = N + principalCartierDivisor X f ∧
      P.sheaf.nonvanishingLocus hP.canonicalSection = X.basicOpen a ⊔ W ∧
      N.sheaf.nonvanishingLocus hN.canonicalSection = X.basicOpen b ⊔ U := by
  have : Nonempty (U ⊓ W : X.Opens) := ⟨⟨_, genericPoint_mem U, genericPoint_mem W⟩⟩
  -- On `U ⊓ W` the function `f` is a unit, with inverse `b`.
  have hfUW : rationalUnitClass X (U ⊓ W) (Additive.ofMul f) = 0 := by
    let iU : U ⊓ W ⟶ U := homOfLE inf_le_left
    let iW : U ⊓ W ⟶ W := homOfLE inf_le_right
    have ha' : X.germToFunctionField (U ⊓ W) (X.presheaf.map iU.op a) = f :=
      (X.presheaf.germ_res_apply _ _ _ a).trans ha
    have hb' : X.germToFunctionField (U ⊓ W) (X.presheaf.map iW.op b) =
        ((f⁻¹ : X.functionFieldˣ) : X.functionField) :=
      (X.presheaf.germ_res_apply _ _ _ b).trans hb
    have hab : X.presheaf.map iU.op a * X.presheaf.map iW.op b = 1 :=
      X.germToFunctionField_injective (U ⊓ W) (by rw [map_mul, ha', hb', map_one, Units.mul_inv])
    convert rationalUnitClass_germToFunctionField_eq_zero X (U ⊓ W)
      ⟨_, _, hab, by rw [mul_comm, hab]⟩ using 2
    exact congrArg Additive.ofMul (Units.ext ha'.symm)
  obtain ⟨P, hPU, hPW⟩ := CartierDivisor.exists_restrict_eq_and_restrict_eq_zero hUW f hfUW
  have hNU : (P - principalCartierDivisor X f) |_ U = 0 := by
    have h := principalCartierDivisor_restrict X f U
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub] at hPU h ⊢
    rw [hPU, h, sub_self]
  have hNW : (P - principalCartierDivisor X f) |_ W =
      rationalUnitClass X W (Additive.ofMul f⁻¹) := by
    have h := principalCartierDivisor_restrict X f W
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub] at hPW h ⊢
    rw [hPW, h, zero_sub, ofMul_inv, map_neg]
  obtain ⟨hP, hXP⟩ := exists_isEffective_nonvanishingLocus_eq hUW ha hPU hPW
  obtain ⟨hN, hXN⟩ := exists_isEffective_nonvanishingLocus_eq ((sup_comm W U).trans hUW) hb hNW hNU
  exact ⟨P, _, hP, hN, (sub_add_cancel _ _).symm, hXP, hXN⟩

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]

/-- On a curve `X` over `k` there are a rational function `f`, a point `p` other than the generic
point and a point `q` such that `f` is regular away from `p`, `f⁻¹` is regular but `f` is not at
`p`, and `f⁻¹` is not regular at `q`. The point `p` is chosen with a discrete valuation ring as
local ring, and `f` is a regular function on the affine complement of `p` vanishing at `q`; it is
not regular at `p`, because the global functions on `X` form a field. -/
private lemma exists_units_functionField :
    ∃ (p q : X) (f : X.functionFieldˣ), p ≠ genericPoint X ∧
      (∀ x ≠ p, (f : X.functionField) ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) ∧
      (f : X.functionField) ∉ (algebraMap (X.presheaf.stalk p) X.functionField).range ∧
      ((f⁻¹ : X.functionFieldˣ) : X.functionField) ∈
        (algebraMap (X.presheaf.stalk p) X.functionField).range ∧
      ((f⁻¹ : X.functionFieldˣ) : X.functionField) ∉
        (algebraMap (X.presheaf.stalk q) X.functionField).range := by
  have hX := IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := X)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have := IsCurveOver.nontrivial k X
  obtain ⟨p, hpη, _⟩ := exists_ne_genericPoint_isDiscreteValuationRing k hX
  let U : X.Opens := ⟨{p}ᶜ, (isClosed_singleton_of_ne_genericPoint hX.le hpη).isOpen_compl⟩
  have hηU : genericPoint X ∈ U := fun h ↦ hpη h.symm
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have hU : IsAffineOpen U := isAffineOpen_of_ne_top_of_topologicalKrullDim_le_one k X hX.le
    fun h ↦ (h ▸ Opens.mem_top p : p ∈ U) rfl
  -- A nonzero regular function `a` on `U` vanishing at a point `q` of `U`.
  obtain ⟨q, hqU, hqη⟩ := exists_mem_ne_genericPoint ⟨_, hηU⟩
  obtain ⟨a, haq, hηa⟩ := hU.exists_basicOpen_le (V := U ⊓
    ⟨{q}ᶜ, (isClosed_singleton_of_ne_genericPoint hX.le hqη).isOpen_compl⟩)
    ⟨_, hηU, fun h ↦ hqη h.symm⟩ hηU
  let f : X.functionFieldˣ := Units.mk0 _ ((X.mem_basicOpen a _ hηU).mp hηa).ne_zero
  have hfU (x : X) (hx : x ≠ p) : (f : X.functionField) ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range :=
    ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField X (U := U) hx a⟩
  -- If `f` were regular at `p`, it would be a global function, hence a unit, and so would `a`.
  have hfp : (f : X.functionField) ∉ (algebraMap (X.presheaf.stalk p) X.functionField).range := by
    intro hfp
    obtain ⟨g, hg⟩ := exists_germToFunctionField_eq_of_forall_mem_range (U := ⊤)
      (f := (f : X.functionField)) fun x _ ↦ by
        by_cases hx : x = p
        · exact hx ▸ hfp
        · exact hfU x hx
    have hg0 : g ≠ 0 := fun h ↦ f.ne_zero (by rw [← hg, h, map_zero])
    obtain ⟨g', hg'⟩ := (isField_of_universallyClosed k (X ↘ Spec (.of k))).mul_inv_cancel hg0
    have hres : X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op g = a :=
      X.germToFunctionField_injective U ((X.presheaf.germ_res_apply _ _ _ g).trans hg)
    have hunit : IsUnit a :=
      hres ▸ (IsUnit.of_mul_eq_one g' hg').map (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
    exact (haq ((X.basicOpen_of_isUnit hunit).symm ▸ hqU)).2 rfl
  refine ⟨p, q, f, hpη, hfU, hfp, ?_, fun h ↦ ?_⟩
  -- As the local ring at `p` is a valuation ring, `f⁻¹` is regular at `p`.
  · rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk p) (f : X.functionField) with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · exact absurd ⟨c, hc⟩ hfp
    · exact ⟨c, by rw [hc, Units.val_inv_eq_inv_val]⟩
  · exact (haq ((mem_basicOpen_iff_inv_mem_range rfl hqU).mpr h)).2 rfl

/-- **Two linearly equivalent effective divisors with disjoint supports.** Let `P` and `N` be
effective Cartier divisors on a curve `X` with `P = N + div f`, whose canonical sections both
vanish somewhere but never simultaneously. Then `X` is projective: transported to
`𝒪_X(N) ≅ 𝒪_X(P)`, the two canonical sections have nonvanishing loci which are not all of `X`,
hence affine, and which cover `X`. -/
private lemma isProjectiveOver_of_isEffective {P N : CartierDivisor X} (hP : P.IsEffective)
    (hN : N.IsEffective) {f : X.functionFieldˣ} (hPN : P = N + principalCartierDivisor X f)
    (hP' : P.sheaf.nonvanishingLocus hP.canonicalSection ≠ ⊤)
    (hN' : N.sheaf.nonvanishingLocus hN.canonicalSection ≠ ⊤)
    (hcover : P.sheaf.nonvanishingLocus hP.canonicalSection ⊔
      N.sheaf.nonvanishingLocus hN.canonicalSection = ⊤) :
    X.IsProjectiveOver k := by
  have hX := IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := X)
  let eN : N.sheaf ≅ N.toInvertibleSheaf.obj :=
    eqToIso (CartierDivisor.toInvertibleSheaf_obj N).symm
  have hcls : P.toLineBundleClass = LineBundleClass.mk N.toInvertibleSheaf := by
    rw [hPN, CartierDivisor.toLineBundleClass_add,
      CartierDivisor.toLineBundleClass_principalCartierDivisor, mul_one]
    exact CartierDivisor.toLineBundleClass_eq_mk_iff.mpr ⟨eN⟩
  obtain ⟨eP⟩ := CartierDivisor.toLineBundleClass_eq_mk_iff.mp hcls
  have hsP := Scheme.Modules.nonvanishingLocus_hom_app eP hP.canonicalSection
  have hsN := Scheme.Modules.nonvanishingLocus_hom_app eN hN.canonicalSection
  refine N.toInvertibleSheaf.isProjectiveOver_of_isAffineOpen (I := ULift.{u} Bool)
    (fun i ↦ bif i.down then Scheme.Modules.Hom.app eN.hom ⊤ hN.canonicalSection
      else Scheme.Modules.Hom.app eP.hom ⊤ hP.canonicalSection) (fun i ↦ ?_) (top_unique ?_)
  · refine isAffineOpen_of_ne_top_of_topologicalKrullDim_le_one k X hX.le ?_
    rcases i with ⟨_ | _⟩
    · exact hsP ▸ hP'
    · exact hsN ▸ hN'
  · exact hcover.ge.trans (sup_le (le_iSup_of_le ⟨false⟩ hsP.ge) (le_iSup_of_le ⟨true⟩ hsN.ge))

/-- **A proper curve is projective.** A curve over a field `k`, that is, an integral scheme proper
over `k` of dimension one, possibly singular, is a closed subscheme, over `k`, of the projective
space `Proj (Sym_k V)` of a finite-dimensional `k`-vector space `V`. Hartshorne, Exercise
III.5.8. -/
instance isProjectiveOver_of_isCurveOver : X.IsProjectiveOver k := by
  have hX := IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := X)
  obtain ⟨p, q, f, hpη, hfU, hfp, ⟨c, hc⟩, hfq⟩ := exists_units_functionField k X
  -- `f` is a function `a` on the complement `U` of `p`, and `f⁻¹` a function `b` near `p`.
  let U : X.Opens := ⟨{p}ᶜ, (isClosed_singleton_of_ne_genericPoint hX.le hpη).isOpen_compl⟩
  have : Nonempty U := ⟨⟨_, fun h ↦ hpη h.symm⟩⟩
  obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_forall_mem_range (U := U) hfU
  obtain ⟨W, hpW, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf c
  have : Nonempty W := ⟨⟨p, hpW⟩⟩
  have hb : X.germToFunctionField W b = ((f⁻¹ : X.functionFieldˣ) : X.functionField) := by
    rw [← hc, Scheme.algebraMap_germ_eq_germToFunctionField]
  have hUW : U ⊔ W = ⊤ := top_unique fun x _ ↦ by
    by_cases hx : x = p
    · exact Or.inr (hx ▸ hpW)
    · exact Or.inl hx
  obtain ⟨P, N, hP, hN, hPN, hXP, hXN⟩ :=
    exists_isEffective_eq_add_principalCartierDivisor hUW ha hb
  -- The canonical section of `𝒪_X(P)` vanishes at `q`, that of `𝒪_X(N)` at `p`.
  have hqP : q ∉ P.sheaf.nonvanishingLocus hP.canonicalSection := by
    rw [hXP]
    rintro (h | h)
    · exact hfq ((mem_basicOpen_iff_inv_mem_range ha (X.basicOpen_le a h)).mp h)
    · exact hfq ⟨_, (Scheme.algebraMap_germ_eq_germToFunctionField X h b).trans hb⟩
  have hpN : p ∉ N.sheaf.nonvanishingLocus hN.canonicalSection := by
    rw [hXN]
    rintro (h | h)
    · exact hfp (by simpa using (mem_basicOpen_iff_inv_mem_range hb hpW).mp h)
    · exact h rfl
  refine isProjectiveOver_of_isEffective k X hP hN hPN (fun h ↦ hqP (h.symm ▸ Opens.mem_top q))
    (fun h ↦ hpN (h.symm ▸ Opens.mem_top p)) (top_unique ?_)
  rw [hXP, hXN, ← hUW]
  exact sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right)

end AlgebraicGeometry.Scheme
