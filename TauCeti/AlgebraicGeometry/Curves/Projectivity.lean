/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
import TauCeti.AlgebraicGeometry.CartierDivisor.Picard
import TauCeti.AlgebraicGeometry.Curves.AffineOrProper
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding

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
* `AlgebraicGeometry.Scheme.isProjectiveOver_of_topologicalKrullDim_le_one`: more generally, a
  proper integral scheme of dimension at most one over a field is projective.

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
    CartierDivisor.exists_isEffective_eq_add_principalCartierDivisor hUW ha hb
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

/-- **Proper integral schemes of dimension at most one are projective.** Such a scheme is either a
curve over `k` or finite over `k`, and a scheme finite over `k` is affine, so that the trivial line
bundle embeds it in a projective space. -/
theorem isProjectiveOver_of_topologicalKrullDim_le_one {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) : X.IsProjectiveOver k := by
  rcases isCurveOver_or_isFinite_of_topologicalKrullDim_le_one k hX with _ | _
  · infer_instance
  · have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of k))
    obtain ⟨s, hs⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).1
      (LineBundleClass.mk_trivial (X := X))
    exact (InvertibleSheaf.trivial X).isProjectiveOver_of_isAffineOpen (I := PUnit) (fun _ ↦ s)
      (fun _ ↦ by rw [hs]; exact isAffineOpen_top X) (by simp [hs])

end AlgebraicGeometry.Scheme
