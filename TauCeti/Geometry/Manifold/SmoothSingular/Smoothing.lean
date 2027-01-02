/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.MayerVietoris

import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.Contraction
import TauCeti.Geometry.Manifold.SmoothSingular.ChainMap
import TauCeti.Geometry.Manifold.SmoothSingular.Homotopy

/-!
# The smoothing theorem for smooth singular chains

Let `M` be a Hausdorff `σ`-compact smooth manifold modelled on a real model with corners
`I : ModelWithCorners ℝ E H` over a finite-dimensional normed vector space `E`. This file proves
Lee's smoothing theorem (Theorem 18.7): the inclusion of smooth singular chains into ordinary
singular chains is a quasi-isomorphism for arbitrary coefficients in an abelian category in which
countable coproducts are exact (`TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι`),
and a chain homotopy equivalence when the coefficient object `R` is projective
(`TauCeti.smoothSingularChainHomotopyEquiv`), covering in particular coefficients in `ℝ`, in `ℤ`,
or in any projective module over a ring.

Because `M` may have boundary or corners, relative Whitney approximation simplex-by-simplex over
the skeleta is unavailable: a continuous simplex into `[0, ∞)` whose coordinate faces are smooth
need not be homotopic relative to its boundary to a smooth simplex. Instead, the proof proceeds by
Mayer–Vietoris induction over convex chart domains:

1. **Smoothly contractible spaces.** Whenever `M` admits a smooth contraction `F : ℝ × M → M` from
   the identity to a constant map, `TauCeti.Geometry.Manifold.SmoothSingular.Homotopy` gives an
   explicit chain homotopy equivalence `TauCeti.smoothSingularChainHomotopyEquivOfContMDiff`
   between smooth and continuous singular chains in all degrees simultaneously.
2. **Convex chart domains.** A nonempty open subset of `(extChartAt I x).source` whose image under
   `extChartAt I x` is convex in `E` is smoothly contractible via straight-line interpolation in
   chart coordinates reparametrized by `Real.smoothTransition`
   (`TauCeti.exists_contMDiff_contraction_of_starConvex_image_extChartAt`).
3. **Global manifold.** The smooth singular simplices are an affinely stable subcomplex of the
   singular simplices, so the comparison on convex chart domains implies it on every open subset of
   `M` (`TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_of_extChartAt`), hence on `M`.

When `R` is projective in `C`, every term of both chain complexes is projective
(`SSet.projective_chainComplex_X_of_projective`), so the quasi-isomorphism upgrades to a chosen
chain homotopy equivalence `TauCeti.smoothSingularChainHomotopyEquiv` whose inverse is natural up
to a chosen chain homotopy (`TauCeti.smoothSingularChainHomotopyEquivInvNaturality`). Applying
`Hom(-, Y)` yields the dual cochain homotopy equivalence
`TauCeti.smoothSingularCochainHomotopyEquiv` and the cohomology isomorphism
`TauCeti.smoothSingularCohomologyIso`.

## Main definitions and results

* `TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_opens` and
  `TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι`: the smoothing quasi-isomorphism on
  open subsets of `M` and on `M`.
* `TauCeti.smoothSingularHomologyIso`: the induced natural isomorphism between smooth singular
  homology and singular homology. It sends the class of the smooth `0`-simplex at a point to the
  class of that point (`TauCeti.ιHomology₀_smoothSingularHomologyIso_hom`).
* `TauCeti.smoothSingularChainHomotopyEquiv`,
  `TauCeti.homologyMap_smoothSingularChainHomotopyEquiv_inv`, and
  `TauCeti.smoothSingularChainHomotopyEquivInvNaturality`: the smoothing chain homotopy equivalence
  for projective coefficients, compatibility of its inverse with `smoothSingularHomologyIso`, and
  the chain homotopy witnessing naturality of its inverse.
* `TauCeti.smoothSingularCochainHomotopyEquiv`,
  `TauCeti.quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι`,
  `TauCeti.quasiIso_cochainComplexMap_smallSmoothSingularSubcomplex_ι`,
  `TauCeti.smoothSingularCohomologyIso`, and
  `TauCeti.homologyMap_smoothSingularCochainHomotopyEquiv_inv`: the induced cochain homotopy
  equivalence, cochain quasi-isomorphisms (also onto the smooth singular simplices subordinate to
  an open cover), cohomology isomorphism, and compatibility of the cochain inverse with
  `smoothSingularCohomologyIso`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, Theorem 18.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

/-! ### The smoothing quasi-isomorphism -/

section QuasiIso

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
  [HasExactColimitsOfShape (Discrete ℕ) C]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [HasExactColimitsOfShape (Discrete ℕ) C] in
/-- The comparison holds on a nonempty open set in the domain of an extended chart with convex
image, because such a set is smoothly contractible. -/
private lemma quasiIso_of_convex_image_extChartAt (R : C) (x : M) {V : Opens M}
    (hV : (V : Set M) ⊆ (extChartAt I x).source) (hc : Convex ℝ (extChartAt I x '' V))
    (hne : (V : Set M).Nonempty) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I V).ι R) := by
  obtain ⟨c, hcV⟩ := hne
  obtain ⟨F, hF, h₀, h₁⟩ := exists_contMDiff_contraction_of_starConvex_image_extChartAt
    (n := ⊤) hV ⟨c, hcV⟩ (hc.starConvex (Set.mem_image_of_mem _ hcV))
  exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_contMDiff R hF ⟨c, hcV⟩ h₀ h₁

/-- **The smoothing theorem on open subsets.** For any open subset `U` of a Hausdorff `σ`-compact
smooth manifold `M` modelled on a finite-dimensional real model with corners `I`, the inclusion of
smooth singular chains into singular chains with coefficients in `R` is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_opens (R : C) (U : Opens M) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I U).ι R) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  rw [← smoothSingularSubcomplex_preimage_subtypeVal]
  refine quasiIso_chainComplexMap_preimage_subtypeVal_ι_of_extChartAt I R _
    (fun x V hV hc hne ↦ ?_) U
  rw [smoothSingularSubcomplex_preimage_subtypeVal]
  exact quasiIso_of_convex_image_extChartAt R x hV hc hne

/-- **The smoothing theorem (quasi-isomorphism form, Lee Theorem 18.7).** On a Hausdorff
`σ`-compact smooth manifold `M` modelled on a finite-dimensional real model with corners `I`, the
inclusion of smooth singular chains into singular chains with coefficients in `R` is a
quasi-isomorphism whenever countable coproducts are exact in `C`. -/
instance quasiIso_chainComplexMap_smoothSingularSubcomplex_ι (R : C) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  let f : M → ↥(⊤ : Opens M) := fun x ↦ ⟨x, trivial⟩
  have hf : ContMDiff I I ∞ f := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact contMDiff_id (I := I)
  exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_homotopy R
    hf (contMDiff_subtypeVal (I := I) (U := ⊤)) contMDiff_snd
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_opens R ⊤)

end QuasiIso

/-! ### Smooth singular homology isomorphism, chain homotopy equivalence, and cohomology -/

section HomotopyEquiv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  (N : Type u) [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]
  {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
  [HasExactColimitsOfShape (Discrete ℕ) C] (R : C)

/-- **The smoothing isomorphism on homology.** The inclusion of smooth singular chains into singular
chains induces an isomorphism `Hₙ^∞(M; R) ≅ Hₙ(M; R)` in every degree `n`. -/
def smoothSingularHomologyIso (n : ℕ) :
    (smoothSingularSubcomplex I M : SSet).homology R n ≅
      (TopCat.toSSet.obj (TopCat.of M)).homology R n :=
  asIso (SSet.homologyMap (smoothSingularSubcomplex I M).ι R n)

/-- The forward map of `smoothSingularHomologyIso` is the map on homology induced by the inclusion
of smooth singular simplices. -/
@[simp]
theorem smoothSingularHomologyIso_hom (n : ℕ) :
    (smoothSingularHomologyIso I M R n).hom =
      SSet.homologyMap (smoothSingularSubcomplex I M).ι R n := by
  rw [smoothSingularHomologyIso, asIso_hom]

variable {I M J N} in
/-- `smoothSingularHomologyIso` is natural with respect to smooth maps. -/
@[reassoc]
theorem smoothSingularHomologyIso_hom_naturality {f : M → N}
    (hf : ContMDiff I J ∞ f) (n : ℕ) :
    (smoothSingularHomologyIso I M R n).hom ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) R n =
      SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n ≫
        (smoothSingularHomologyIso J N R n).hom := by
  rw [smoothSingularHomologyIso_hom, smoothSingularHomologyIso_hom,
    ← SSet.homologyMap_comp, ← SSet.homologyMap_comp, smoothSingularSubcomplexMap_ι]

variable {I M J N} in
/-- The inverse of `smoothSingularHomologyIso` is natural with respect to smooth maps. -/
@[reassoc]
theorem smoothSingularHomologyIso_inv_naturality {f : M → N}
    (hf : ContMDiff I J ∞ f) (n : ℕ) :
    (smoothSingularHomologyIso I M R n).inv ≫
        SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) R n ≫
        (smoothSingularHomologyIso J N R n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    smoothSingularHomologyIso_hom_naturality R hf]

/-- The smoothing isomorphism sends the class in `H₀^∞(M; R)` of the smooth `0`-simplex at `x` to
the class in `H₀(M; R)` of the point `x`. -/
@[reassoc]
theorem ιHomology₀_smoothSingularHomologyIso_hom (x : M) :
    SSet.ιHomology₀ R ((SmoothSimplex.equiv₀ I M).symm x) ≫
        (smoothSingularHomologyIso I M R 0).hom =
      singularHomology₀Section R (X := TopCat.of M) x := by
  rw [smoothSingularHomologyIso_hom, SSet.ιHomology₀_homologyMap, singularHomology₀Section_def]
  exact congrArg (SSet.ιHomology₀ R) (SmoothSimplex.coe_equiv₀_symm x)

section Projective

variable [Projective R]

/-- **The smoothing theorem (chain homotopy equivalence form, Lee Theorem 18.7).** When `R` is a
projective object of `C` (for instance `R = ModuleCat.of ℝ ℝ` or `R = ModuleCat.of ℤ ℤ`), every
degree of both the smooth and ordinary singular chain complexes is projective, so the inclusion of
smooth singular chains into singular chains is a chain homotopy equivalence. -/
def smoothSingularChainHomotopyEquiv :
    HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) :=
  .ofQuasiIsoOfProjective (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)

/-- The forward map of `smoothSingularChainHomotopyEquiv` is the chain map induced by the inclusion
of smooth singular simplices. -/
@[simp]
theorem smoothSingularChainHomotopyEquiv_hom :
    (smoothSingularChainHomotopyEquiv I M R).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R := by
  rw [smoothSingularChainHomotopyEquiv, HomotopyEquiv.ofQuasiIsoOfProjective_hom]

/-- The map induced on homology by the inverse of `smoothSingularChainHomotopyEquiv` is the inverse
of `smoothSingularHomologyIso`. -/
@[simp]
theorem homologyMap_smoothSingularChainHomotopyEquiv_inv (n : ℕ) :
    HomologicalComplex.homologyMap (smoothSingularChainHomotopyEquiv I M R).inv n =
      (smoothSingularHomologyIso I M R n).inv := by
  rw [smoothSingularChainHomotopyEquiv, HomotopyEquiv.homologyMap_ofQuasiIsoOfProjective_inv,
    smoothSingularHomologyIso]

variable {I M J N} in
/-- The forward map of `smoothSingularChainHomotopyEquiv` commutes strictly with the chain maps
induced by a smooth map `f : M → N`. -/
@[reassoc]
theorem smoothSingularChainHomotopyEquiv_hom_naturality {f : M → N}
    (hf : ContMDiff I J ∞ f) :
    (smoothSingularChainHomotopyEquiv I M R).hom ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) R =
      SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) R ≫
        (smoothSingularChainHomotopyEquiv J N R).hom := by
  simpa only [smoothSingularChainHomotopyEquiv_hom] using
    (chainComplexMap_smoothSingularSubcomplexMap_ι hf R).symm

variable {I M J N} in
/-- **Naturality up to chain homotopy of the smoothing inverse.** For any smooth map `f : M → N`,
composing the smoothing homotopy inverse on `M` with the smooth pushforward along `f` is chain
homotopic to pushing forward singular chains along `f` and then applying the smoothing homotopy
inverse on `N`. -/
def smoothSingularChainHomotopyEquivInvNaturality {f : M → N}
    (hf : ContMDiff I J ∞ f) :
    Homotopy
      ((smoothSingularChainHomotopyEquiv I M R).inv ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) R)
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) R ≫
        (smoothSingularChainHomotopyEquiv J N R).inv) :=
  (smoothSingularChainHomotopyEquiv I M R).invNaturality (smoothSingularChainHomotopyEquiv J N R)
    (.ofEq (smoothSingularChainHomotopyEquiv_hom_naturality R hf))

/-! ### Cochain homotopy equivalence and singular cohomology comparison -/

variable (k : Type*) [Ring k] [Linear k C] (Y : C)

/-- **The dual smoothing cochain homotopy equivalence.** Applying `Hom(-, Y)` to
`smoothSingularChainHomotopyEquiv` yields a cochain homotopy equivalence from the singular cochain
complex of `M` to the smooth singular cochain complex `Hom(C_*^∞(M; R), Y)`. -/
def smoothSingularCochainHomotopyEquiv :
    HomotopyEquiv ((TopCat.of M).singularCochainComplex R k Y)
      (((smoothSingularSubcomplex I M : SSet).chainComplex R).linearYonedaObj k Y) :=
  (smoothSingularChainHomotopyEquiv I M R).linearYonedaFunctorMap k Y

/-- The forward map of `smoothSingularCochainHomotopyEquiv` is restriction of singular cochains to
smooth singular chains. -/
@[simp]
theorem smoothSingularCochainHomotopyEquiv_hom :
    (smoothSingularCochainHomotopyEquiv I M R k Y).hom =
      SSet.cochainComplexMap (smoothSingularSubcomplex I M).ι := by
  rw [smoothSingularCochainHomotopyEquiv, HomotopyEquiv.linearYonedaFunctorMap_hom,
    smoothSingularChainHomotopyEquiv_hom]

/-- The inverse map of `smoothSingularCochainHomotopyEquiv` is precomposition with the inverse of
`smoothSingularChainHomotopyEquiv`. -/
theorem smoothSingularCochainHomotopyEquiv_inv :
    (smoothSingularCochainHomotopyEquiv I M R k Y).inv =
      (ChainComplex.linearYonedaFunctor k Y).map
        (smoothSingularChainHomotopyEquiv I M R).inv.op := by
  rw [smoothSingularCochainHomotopyEquiv, HomotopyEquiv.linearYonedaFunctorMap_inv]

/-- Restriction from singular cochains to smooth singular cochains is a quasi-isomorphism when the
chain coefficient object `R` is projective. -/
instance quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := Y)
      (smoothSingularSubcomplex I M).ι) := by
  rw [← smoothSingularCochainHomotopyEquiv_hom I M R k Y]
  exact (smoothSingularCochainHomotopyEquiv I M R k Y).quasiIso_hom

/-- Restriction from singular cochains to the cochains of the smooth singular simplices
subordinate to an open cover `U` of `M` is a quasi-isomorphism when the chain coefficient object
`R` is projective. It is restriction to smooth singular chains, a quasi-isomorphism by the smoothing
theorem, followed by restriction from smooth to small smooth singular chains, a cochain homotopy
equivalence by the small-chain theorem (`TauCeti.subcomplexSmallChainHomotopyEquiv`). -/
theorem quasiIso_cochainComplexMap_smallSmoothSingularSubcomplex_ι {ι : Type*} (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := Y)
      (smallSmoothSingularSubcomplex I U).ι) := by
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := Y)
      (SSet.Subcomplex.homOfLE (inf_le_left :
        smoothSingularSubcomplex I M ⊓ (TopCat.of M).smallSingularSubcomplex U ≤ _))) := by
    have := ((subcomplexSmallChainHomotopyEquiv R (smoothSingularSubcomplex I M) U hU
      hcov).linearYonedaFunctorMap k Y).quasiIso_hom
    rwa [HomotopyEquiv.linearYonedaFunctorMap_hom, subcomplexSmallChainHomotopyEquiv_hom] at this
  rw [smallSmoothSingularSubcomplex_eq, ← SSet.Subcomplex.homOfLE_ι (inf_le_left :
    smoothSingularSubcomplex I M ⊓ (TopCat.of M).smallSingularSubcomplex U ≤ _),
    SSet.cochainComplexMap_comp]
  exact quasiIso_comp _ _

variable {I M J N} in
/-- **Naturality up to cochain homotopy of the dual smoothing inverse.** For any smooth map
`f : M → N`, pulling back smooth cochains along `f` and extending to singular cochains on `M` is
cochain homotopic to extending on `N` first and then pulling back singular cochains along `f`. -/
def smoothSingularCochainHomotopyEquivInvNaturality {f : M → N}
    (hf : ContMDiff I J ∞ f) :
    Homotopy
      (SSet.cochainComplexMap (smoothSingularSubcomplexMap f hf) ≫
        (smoothSingularCochainHomotopyEquiv I M R k Y).inv)
      ((smoothSingularCochainHomotopyEquiv J N R k Y).inv ≫
        TopCat.singularCochainComplexMap (TopCat.ofHom ⟨f, hf.continuous⟩)) :=
  (Homotopy.ofEq (by
    rw [smoothSingularCochainHomotopyEquiv_inv, op_comp, Functor.map_comp,
      SSet.cochainComplexMap]
    -- The sides differ only in how the implicit cochain complexes are written: as objects of
    -- `ChainComplex.linearYonedaFunctor k Y`, or as `linearYonedaObj` (for instance
    -- `(TopCat.of M).singularCochainComplex R k Y`); these agree by definition.
    rfl)).trans <|
    ((smoothSingularChainHomotopyEquivInvNaturality R hf).linearYonedaFunctorMap k Y).trans <|
      Homotopy.ofEq (by
        rw [smoothSingularCochainHomotopyEquiv_inv, op_comp, Functor.map_comp,
          TopCat.singularCochainComplexMap, SSet.cochainComplexMap]
        -- As above, the sides differ only in how the implicit cochain complexes are written.
        rfl)

/-- **The smoothing isomorphism on cohomology.** Restriction to smooth singular chains induces an
isomorphism in every degree `n` between the singular cohomology of `M` and the cohomology of the
smooth singular cochain complex `Hom(C_*^∞(M; R), Y)`. -/
def smoothSingularCohomologyIso (n : ℕ) :
    (TopCat.of M).singularCohomology R k Y n ≅
      (((smoothSingularSubcomplex I M : SSet).chainComplex R).linearYonedaObj k Y).homology n :=
  asIso (HomologicalComplex.homologyMap
    (SSet.cochainComplexMap (R := R) (k := k) (M := Y) (smoothSingularSubcomplex I M).ι) n)

/-- The forward map of `smoothSingularCohomologyIso` is the map on cohomology induced by restriction
to smooth singular chains. -/
@[simp]
theorem smoothSingularCohomologyIso_hom (n : ℕ) :
    (smoothSingularCohomologyIso I M R k Y n).hom =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (smoothSingularSubcomplex I M).ι) n := by
  rw [smoothSingularCohomologyIso, asIso_hom]

/-- Restricting the image of a smooth singular cohomology class under the inverse of
`smoothSingularCohomologyIso` back to smooth singular chains recovers the class. -/
@[simp]
theorem homologyMap_cochainComplexMap_smoothSingularCohomologyIso_inv_apply (n : ℕ)
    (x : (((smoothSingularSubcomplex I M : SSet).chainComplex R).linearYonedaObj k Y).homology n) :
    HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := Y) (smoothSingularSubcomplex I M).ι) n
        ((smoothSingularCohomologyIso I M R k Y n).inv x) = x := by
  rw [← smoothSingularCohomologyIso_hom, Iso.inv_hom_id_apply]

/-- The map induced on cohomology by the inverse of `smoothSingularCochainHomotopyEquiv` is the
inverse of `smoothSingularCohomologyIso`. -/
@[simp]
theorem homologyMap_smoothSingularCochainHomotopyEquiv_inv (n : ℕ) :
    HomologicalComplex.homologyMap (smoothSingularCochainHomotopyEquiv I M R k Y).inv n =
      (smoothSingularCohomologyIso I M R k Y n).inv := by
  simp only [HomotopyEquiv.homologyMap_inv, smoothSingularCochainHomotopyEquiv_hom,
    smoothSingularCohomologyIso, asIso_inv]

variable {I M J N} in
/-- `smoothSingularCohomologyIso` is contravariantly natural with respect to smooth maps. -/
@[reassoc]
theorem smoothSingularCohomologyIso_hom_naturality {f : M → N}
    (hf : ContMDiff I J ∞ f) (n : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) n ≫
        (smoothSingularCohomologyIso I M R k Y n).hom =
      (smoothSingularCohomologyIso J N R k Y n).hom ≫
        HomologicalComplex.homologyMap (SSet.cochainComplexMap (smoothSingularSubcomplexMap f hf))
          n := by
  rw [smoothSingularCohomologyIso_hom, smoothSingularCohomologyIso_hom,
    TopCat.singularCohomologyMap, TopCat.singularCochainComplexMap,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, smoothSingularSubcomplexMap_ι]

variable {I M J N} in
/-- The inverse of `smoothSingularCohomologyIso` (from smooth singular cohomology to singular
cohomology) is contravariantly natural with respect to smooth maps. -/
@[reassoc]
theorem smoothSingularCohomologyIso_inv_naturality {f : M → N}
    (hf : ContMDiff I J ∞ f) (n : ℕ) :
    HomologicalComplex.homologyMap (SSet.cochainComplexMap (smoothSingularSubcomplexMap f hf)) n ≫
        (smoothSingularCohomologyIso I M R k Y n).inv =
      (smoothSingularCohomologyIso J N R k Y n).inv ≫
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) n := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    smoothSingularCohomologyIso_hom_naturality R k Y hf]

end Projective

end HomotopyEquiv

end TauCeti
