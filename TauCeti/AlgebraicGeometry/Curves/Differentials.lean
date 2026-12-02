/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.HighDegree
public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.GeometricallyIntegral
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.CanonicalEvaluation
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# The sheaf of differentials of a smooth proper curve

Let `X` be smooth, proper and geometrically connected of relative dimension one over a field `k`,
with genus `g = dim_k H¹(X, 𝒪_X)`. No rational point and no perfectness of `k` is assumed. This
file shows that the invertible sheaf of differentials `Ω_{X/k}` has the numerical invariants of
a canonical bundle:

* `dim_k H⁰(X, Ω_{X/k}) = g` and `dim_k H¹(X, Ω_{X/k}) = 1`;
* its Euler-characteristic degree is `2g - 2`;
* for every line bundle `L`, `dim H¹(X, L) = dim H⁰(X, Ω_{X/k} ⊗ L⁻¹)`, and Riemann–Roch holds
  in the form `dim H⁰(X, L) - dim H⁰(X, Ω_{X/k} ⊗ L⁻¹) = deg L + 1 - g`.

These are the results of `TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical` for integral
curves over an exact constant field, and the point is that the standing hypotheses imply all of
theirs. The curve is geometrically integral
(`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`), hence integral, and `k` is integrally
closed in its function field
(`TauCeti.AlgebraicGeometry.isIntegrallyClosedIn_functionField_of_geometricallyIntegral`). It is a
curve in the sense of `AlgebraicGeometry.Scheme.IsCurveOver`, so it is Noetherian with points of
coheight at most one, its function field is an algebraic function field of one variable, and its
structure morphism satisfies the existence part of the valuative criterion. It is separated, its
codimension-one local rings are discrete valuation rings, and its differentials are invertible.

Geometric connectedness cannot be weakened to connectedness. For a separable quadratic extension
`l/k`, the projective line over `l` regarded over `k` is smooth, proper and connected of genus
zero, but `H⁰(𝒪) = l`, `dim_k H¹(Ω) = 2` and its differentials have degree `-4`, not `2g - 2`.

## Main results

* `finrank_cohomology_zero_relativeDifferentials_of_smooth`: `dim_k H⁰(X, Ω_{X/k}) = g`;
* `finrank_cohomology_one_relativeDifferentials_of_smooth`: `dim_k H¹(X, Ω_{X/k}) = 1`;
* `eulerDegree_relativeDifferentials_of_smooth`: `deg Ω_{X/k} = 2g - 2`;
* `finrank_cohomology_one_eq_finrank_cohomology_zero_differentials_tensor_dual_of_smooth`:
  `dim H¹(X, L) = dim H⁰(X, Ω_{X/k} ⊗ L⁻¹)`;
* `finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual_of_smooth`:
  Riemann–Roch with the sheaf of differentials;
* in positive genus, global differentials surject onto the cotangent fibre at each rational
  point, and the canonical line bundle is globally generated over an algebraically closed field.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Section 1.
* The Stacks Project, Tag 0BUG and Tag 0C1A.
* J. S. Milne, *Jacobian Varieties*, Proposition 2.3.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- A statement which holds on every integral Noetherian separated curve over an exact constant
field, with invertible differentials, discrete valuation rings at its codimension-one points and
the existence part of the valuative criterion, holds on a smooth proper geometrically connected
curve. -/
private lemma of_canonicalCurve {P : Prop}
    (h : ∀ [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
      [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
      [SheafOfModules.isInvertible X (X.relativeDifferentials k)],
      IsFunctionField k X.functionField → IsIntegrallyClosedIn k X.functionField →
        (∀ y : X, coheight y ≤ 1) → ValuativeCriterion.Existence (X ↘ Spec (.of k)) → P) :
    P := by
  obtain ⟨hI, hDVR, hcoheight, hF, hk⟩ :=
    InvertibleSheaf.high_degree_hypotheses_of_smooth (k := k) (X := X)
  have := hI
  have := hDVR
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k X
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have := isInvertible_relativeDifferentials k (X := X)
  exact h hF hk hcoheight (Scheme.IsCurveOver.valuativeCriterion_existence k X)

/-- **The global differentials have dimension the genus.** On a smooth proper geometrically
connected curve over `k`, `dim_k H⁰(X, Ω_{X/k}) = g`. -/
theorem finrank_cohomology_zero_relativeDifferentials_of_smooth :
    finrank k (Scheme.Modules.Cohomology (X.relativeDifferentials k) 0) = X.genus k :=
  of_canonicalCurve fun hF hk hdim hex ↦
    finrank_cohomology_zero_relativeDifferentials hF hk hdim hex

/-- On a smooth proper geometrically connected curve over `k`, `H¹(X, Ω_{X/k})` is
one-dimensional over `k`, the same dimension as the constants `H⁰(X, 𝒪_X) = k`. -/
@[simp]
theorem finrank_cohomology_one_relativeDifferentials_of_smooth :
    finrank k (Scheme.Modules.Cohomology (X.relativeDifferentials k) 1) = 1 :=
  of_canonicalCurve fun hF hk hdim hex ↦
    finrank_cohomology_one_relativeDifferentials hF hk hdim hex

/-- **The differentials have degree `2g - 2`.** On a smooth proper geometrically connected curve
over `k`, the Euler-characteristic degree of `Ω_{X/k}` is `2g - 2`. -/
@[simp]
theorem eulerDegree_relativeDifferentials_of_smooth :
    (InvertibleSheaf.relativeDifferentials k X).eulerDegree k = 2 * X.genus k - 2 :=
  of_canonicalCurve fun hF hk hdim hex ↦
    (InvertibleSheaf.eulerDegree_congr k (M := ⟨X.relativeDifferentials k, inferInstance⟩)
      (eqToIso (InvertibleSheaf.relativeDifferentials_obj k X))).trans
      (eulerDegree_relativeDifferentials hF hk hdim hex)

/-- **The dimensions in Serre duality agree.** On a smooth proper geometrically connected curve
over `k`, every line bundle `L` satisfies `dim H¹(X, L) = dim H⁰(X, Ω_{X/k} ⊗ L⁻¹)`. -/
theorem finrank_cohomology_one_eq_finrank_cohomology_zero_differentials_tensor_dual_of_smooth
    (L : InvertibleSheaf X) :
    finrank k (Scheme.Modules.Cohomology L.obj 1) =
      finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.tensorProduct
        (InvertibleSheaf.relativeDifferentials k X) (InvertibleSheaf.dual L)).obj 0) :=
  of_canonicalCurve fun hF hk hdim hex ↦ by
    obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle (k := k) (X := X)
      hF hk hdim hex
    exact InvertibleSheaf.finrank_cohomology_one_eq_finrank_cohomology_zero_tensor_dual
      hex hdim hF hk L _
      (LineBundleClass.mk_eq_mk_iff.mpr
        ⟨eqToIso (InvertibleSheaf.relativeDifferentials_obj k X) ≪≫ e⟩)

/-- **The Riemann–Roch theorem with the sheaf of differentials.** On a smooth proper
geometrically connected curve over `k`, every line bundle `L` satisfies
`dim H⁰(X, L) - dim H⁰(X, Ω_{X/k} ⊗ L⁻¹) = deg L + 1 - g`. -/
theorem finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual_of_smooth
    (L : InvertibleSheaf X) :
    (finrank k (Scheme.Modules.Cohomology L.obj 0) : ℤ) -
        finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.tensorProduct
          (InvertibleSheaf.relativeDifferentials k X) (InvertibleSheaf.dual L)).obj 0) =
      L.eulerDegree k + 1 - X.genus k := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  rw [← finrank_cohomology_one_eq_finrank_cohomology_zero_differentials_tensor_dual_of_smooth
    (k := k) L, ← Scheme.Modules.eulerCharBelow_two]
  exact InvertibleSheaf.eulerCharBelow_eq_eulerDegree_add_one_sub_genus_of_geometricallyIntegral
    k L

open Limits TopologicalSpace

local instance : SheafOfModules.isInvertible X (X.relativeDifferentials k) :=
  isInvertible_relativeDifferentials k

/-- A rational point on a smooth proper geometrically connected curve of positive genus has a
global relative differential that generates the canonical line bundle at that point. -/
theorem exists_section_mem_nonvanishingLocus_relativeDifferentials_of_genus_pos
    {p : CodimensionOnePoint X} (hp : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hgenus : 0 < X.genus k) :
    ∃ s : Γ(X.relativeDifferentials k, ⊤),
      (p : X) ∈ (X.relativeDifferentials k).nonvanishingLocus s := by
  obtain ⟨hI, hDVR, hdim, hF, hk⟩ :=
    InvertibleSheaf.high_degree_hypotheses_of_smooth (k := k) (X := X)
  have := hI
  have := hDVR
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : CompactSpace X := compactSpace_of_universallyClosed (X ↘ Spec (.of k))
  have : IsNoetherian X := {}
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  have hex := (UniversallyClosed.eq_valuativeCriterion.le _ _
    (X ↘ Spec (.of k)) inferInstance).1
  let eD := SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective (canonicalClass hF hk)
  let K := eD.symm D
  have hK : (Place.orderSystem hF).divisorClass (eD K) = canonicalClass hF hk :=
    (congrArg (Place.orderSystem hF).divisorClass (eD.apply_symm_apply D)).trans hD
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle hF hk hdim hex
  obtain ⟨eK⟩ := InvertibleSheaf.nonempty_iso_canonicalBundle_sheaf hex hdim hF hk hK
  let E := K - WeilDivisor.ofPoint p
  obtain ⟨g, hg⟩ := SchemeWeilDivisor.exists_orderAt_eq p (WeilDivisor.coeff E p + 1)
  rw [SchemeWeilDivisor.orderAt_apply] at hg
  let eEval : X.relativeDifferentials k ≅ SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint p) :=
    e ≪≫ eK ≪≫ eqToIso (congrArg SchemeWeilDivisor.sheaf (sub_add_cancel K _).symm)
  let φ := eEval.hom ≫ SchemeWeilDivisor.toSkyscraperResidueField (Additive.toMul g) hg
  let a := (Scheme.skyscraperResidueFieldEquiv (p : X) (Opens.mem_top (p : X))).symm 1
  obtain ⟨s, hs⟩ := SchemeWeilDivisor.surjective_toSkyscraperResidueField_app_top_of_canonical
    hdim hF hk hex hK hp hgenus hg a
  have he : eEval.hom.app ⊤ (eEval.inv.app ⊤ s) = s := by
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤) eEval.inv_hom_id) s
  refine ⟨eEval.inv.app ⊤ s, mem_nonvanishingLocus_of_app_ne_zero (Opens.mem_top _) φ _ ?_⟩
  dsimp only [φ]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, he, hs]
  intro hz
  apply (one_ne_zero : (1 : X.residueField (p : X)) ≠ 0)
  let e := Scheme.skyscraperResidueFieldEquiv (p : X) (Opens.mem_top _)
  simpa only [a, e, AddEquiv.apply_symm_apply, map_zero] using congrArg e hz

/-- The sheaf of relative differentials on a smooth proper geometrically connected curve over an
algebraically closed field is globally generated in positive genus. -/
theorem InvertibleSheaf.isGloballyGenerated_relativeDifferentials_of_genus_pos [IsAlgClosed k]
    (hgenus : 0 < X.genus k) :
    (relativeDifferentials k X).IsGloballyGenerated := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  obtain ⟨hI, _⟩ := high_degree_hypotheses_of_smooth (k := k) (X := X)
  have := hI
  have : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  apply isGloballyGenerated_iff_forall_isClosed.mpr
  intro x hx
  have hs := pointOfClosedPoint_comp (X ↘ Spec (.of k)) x hx
  have happ := pointOfClosedPoint_apply (X ↘ Spec (.of k)) x hx (IsLocalRing.closedPoint k)
  have hcodim := Scheme.IsCurveOver.coheight_section_eq_one k hs
  rw [happ] at hcodim
  have hres := residueDegree_eq_one_of_section hs (IsLocalRing.closedPoint k)
  rw [happ] at hres
  obtain ⟨s, hs⟩ := exists_section_mem_nonvanishingLocus_relativeDifferentials_of_genus_pos
    (p := ⟨x, hcodim⟩) hres hgenus
  let e := eqToIso (relativeDifferentials_obj k X).symm
  exact ⟨e.hom.app ⊤ s, by rwa [Scheme.Modules.nonvanishingLocus_hom_app]⟩


end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Limits TopologicalSpace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local instance : SheafOfModules.isInvertible X (X.relativeDifferentials k) :=
  isInvertible_relativeDifferentials k

/-- Evaluation of global relative differentials onto the cotangent fibre of a rational point
is surjective on a smooth proper geometrically connected curve of positive genus. -/
theorem surjective_pullbackSectionsLE_relativeDifferentials_of_genus_pos
    (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hgenus : 0 < X.genus k) :
    Function.Surjective
      (s.pullbackSectionsLE (X.relativeDifferentials k) ⊤ ⊤ s.preimage_top.ge) := by
  let x := IsLocalRing.closedPoint k
  obtain ⟨hI, _⟩ := InvertibleSheaf.high_degree_hypotheses_of_smooth (k := k) (X := X)
  have := hI
  have : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  obtain ⟨ω, hω⟩ := exists_section_mem_nonvanishingLocus_relativeDifferentials_of_genus_pos
    (p := ⟨s x, Scheme.IsCurveOver.coheight_section_eq_one k hs⟩)
    (residueDegree_eq_one_of_section hs x) hgenus
  let M := X.relativeDifferentials k
  let ev := s.pullbackSectionsLE M ⊤ ⊤ s.preimage_top.ge
  have htop : (⊤ : (Spec (.of k)).Opens) ≤ ((Scheme.Modules.pullback s).obj M).nonvanishingLocus
      (ev ω) := by
    dsimp only [ev]
    rw [s.nonvanishingLocus_pullbackSectionsLE s.preimage_top.ge ω, top_inf_eq]
    have hx : IsLocalRing.closedPoint k ∈ s ⁻¹ᵁ M.nonvanishingLocus ω :=
      s.mem_preimage.mpr hω
    exact (Scheme.preimage_eq_top_of_closedPoint_mem s hx).ge
  intro b
  obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus htop b
  refine ⟨(X ↘ Spec (.of k)).appTop a • ω, ?_⟩
  have he : s.appLE ⊤ ⊤ s.preimage_top.ge = s.appTop := s.appLE_eq_app
  have hscalar : (X ↘ Spec (.of k)).appTop ≫ s.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hs, Scheme.Hom.id_appTop]
  rw [ev.map_smulₛₗ]
  simpa only [he, ← CommRingCat.comp_apply, hscalar, CommRingCat.id_apply] using ha

end AlgebraicGeometry.Scheme.Hom
