/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Demazure.Scheme
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.DeterminantLine
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.AlgebraicGeometry.LineBundle.Ample.Product
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# The determinant lines on the Demazure resolution

Let `R` be a commutative ring and `μ : Fin n → ℕ`, with largest part `N`. The Demazure resolution
`D_μ` of the bounded piece `Gr_{≤μ}` of the loop Grassmannian of `GL_n` is a projective scheme over
`Spec R` (`TauCeti.AffineGrassmannian.demazureScheme`), whose points over an `R`-algebra `A` are
chains of lattices `A⟦X⟧ⁿ = L 0 ⊇ L 1 ⊇ ⋯ ⊇ L N` with `X L i ⊆ L (i + 1)` whose quotients
`L i ⧸ L (i + 1)` are finite projective of rank `#{j | i < μ j}` over `A`. These quotients glue to a
vector bundle `gr i` on `D_μ`, the `i`-th *graded bundle*
(`TauCeti.AffineGrassmannian.demazureGraded`). This file computes the pullback to `D_μ` of the
determinant line of the charts in terms of the determinants of these bundles, and proves that the
products of these determinants with strictly decreasing positive weights are ample.

For the `i`-th member `p i : D_μ ⟶ latticeChart R n N` of the chain and the universal quotient `Q`
of the chart, the sequence `0 ⟶ gr i ⟶ (p (i + 1))^* Q ⟶ (p i)^* Q ⟶ 0` is exact
(`TauCeti.AffineGrassmannian.shortExact_demazureGraded`). The lattice `L 0` is standard, and
the determinant line is trivial at the standard lattice, so the pullback of `det Q` along `p i` is
the tensor product of the `det (gr k)` for `k < i`. In particular the pullback of `det Q` along the
map to the last member is the tensor product of all `det (gr k)`.

The members `L 1, …, L N` embed `D_μ` as a closed subscheme into a product of `N` copies of the
chart, and `det Q` is ample on the chart. So `⨂ᵢ (p i)^* (det Q) ^ c i` is ample if all `c i` are
positive. Summation by parts turns this into the statement that `⨂ᵢ det (gr i) ^ a i` is ample for
weights `a 0 > a 1 > ⋯ > a (N - 1) > 0`. For weakly decreasing nonnegative integer weights the same
argument shows that it is semiample. The base ring is arbitrary, in particular possibly nonreduced.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureGraded R n μ i`: the vector bundle `L i ⧸ L (i + 1)` on `D_μ`,
  a subquotient of classified kernels (`TauCeti.AffineGrassmannian.demazureGraded_def`);
  `TauCeti.AffineGrassmannian.sectionsDemazureGradedEquiv`: its sections over affine opens, which
  restrict coefficientwise (`TauCeti.AffineGrassmannian.map_sectionsDemazureGradedEquiv_symm_mk`).

## Main results

* `TauCeti.AffineGrassmannian.rank_demazureGraded`: the rank of `L i ⧸ L (i + 1)` is
  `#{j | i < μ j}`.
* `TauCeti.AffineGrassmannian.shortExact_demazureGraded`: the exact sequence of the graded
  bundle and the universal quotients of consecutive members of the chain. Its maps are those of the
  classified quotients (`TauCeti.AffineGrassmannian.demazureGradedι_eq`,
  `TauCeti.AffineGrassmannian.demazureQuotientMap_eq`).
* `TauCeti.AffineGrassmannian.pullback_demazureSchemeToLatticeChart_mk_latticeChartDeterminant`: the
  pullback of the determinant line to `D_μ` is the product of the determinants of the graded
  bundles.
* `TauCeti.AffineGrassmannian.isAmple_prod_mk_det_demazureGraded_pow`: the product of the
  determinants of the graded bundles with strictly decreasing positive weights is ample;
  `TauCeti.AffineGrassmannian.isSemiample_prod_mk_det_demazureGraded_pow`: with weakly decreasing
  nonnegative integer weights it is semiample.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, for the determinants of the graded pieces and their positivity in mixed
  characteristic.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §§1–2.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Finset Module.Grassmannian
open TauCeti.AlgebraicGeometry TauCeti.HahnModule
open TauCeti.LaurentSeries (piLattice)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {R : Type u} [CommRing R] {n : ℕ} {μ : Fin n → ℕ}

section Graded

/-- The classified kernels of consecutive members of the chain are nested. -/
theorem demazureSchemeStep_submodule_le (i : ℕ)
    (U : (demazureScheme R n μ).left.affineOpens) :
    (stableClassifiedKernelData _ _ (demazureSchemeStep R n μ (i + 1))
        (demazureSchemeStepToLatticeChart_left_toSpec _)).submodule U ≤
      (stableClassifiedKernelData _ _ (demazureSchemeStep R n μ i)
        (demazureSchemeStepToLatticeChart_left_toSpec _)).submodule U := by
  let := (demazureScheme R n μ).sectionsAlgebra U
  rw [stableClassifiedKernelData_submodule_le_iff]
  simp only [demazureSchemeStep, ← latticeChartEquiv_stepLattice_demazureSchemeChain U.property,
    stableCoproductKernel_latticeChartEquiv, Subtype.coe_le_coe,
    boundedTensorEquiv_le_boundedTensorEquiv_iff]
  exact (demazureSchemeChain U.property).stepLattice_antitone _ i.le_succ

variable (R n μ) in
/-- The **`i`-th graded bundle** of the Demazure resolution: the finite locally free sheaf on `D_μ`
whose sections over an affine open `U` are the quotient `L i ⧸ L (i + 1)` of consecutive members of
the universal chain over `U` (`sectionsDemazureGradedEquiv`). -/
def demazureGraded (i : ℕ) : FiniteLocallyFreeSheaf (demazureScheme R n μ).left :=
  stableClassifiedSubquotient _ _
    (demazureSchemeStep R n μ i) (demazureSchemeStepToLatticeChart_left_toSpec _)
    (demazureSchemeStep R n μ (i + 1)) (demazureSchemeStepToLatticeChart_left_toSpec _)
    (demazureSchemeStep_submodule_le i)

/-- The graded bundle is the subquotient of the classified kernels of consecutive members of the
chain. -/
theorem demazureGraded_def (i : ℕ) :
    demazureGraded R n μ i =
      stableClassifiedSubquotient _ _
        (demazureSchemeStep R n μ i) (demazureSchemeStepToLatticeChart_left_toSpec _)
        (demazureSchemeStep R n μ (i + 1)) (demazureSchemeStepToLatticeChart_left_toSpec _)
        (demazureSchemeStep_submodule_le i) :=
  (rfl)

-- By definition `demazureGraded` is the classified subquotient in `demazureGraded_def`, and
-- `sectionsDemazureGradedEquiv` is `sectionsLatticeChartSubquotientEquiv` for the members of the
-- universal chain. The declarations below which quote a result on classified subquotients unfold
-- these definitions.

/-- **The graded bundle in terms of lattices.** Over an affine open `U` of the Demazure resolution,
the sections of the `i`-th graded bundle are the quotient `L i ⧸ L (i + 1)` of consecutive members
of the universal chain over `U`. -/
def sectionsDemazureGradedEquiv (i : ℕ) {U : (demazureScheme R n μ).left.Opens}
    (hU : IsAffineOpen U) :
    letI hX := PowerSeries.X_mem_nonZeroDivisors Γ((demazureScheme R n μ).left, U)
    Γ((demazureGraded R n μ i).obj, U) ≃ₗ[Γ((demazureScheme R n μ).left, U)]
      RelQuotient ((demazureSchemeChain hU).stepLattice hX i)
        ((demazureSchemeChain hU).stepLattice hX (i + 1)) :=
  have hμ (i : ℕ) (j : Fin n) : min i (μ j) ≤ univ.sup μ :=
    (min_le_right _ _).trans (le_sup (mem_univ j))
  sectionsLatticeChartSubquotientEquiv
    (demazureSchemeStep R n μ i) (demazureSchemeStepToLatticeChart_left_toSpec _)
    (demazureSchemeStep R n μ (i + 1)) (demazureSchemeStepToLatticeChart_left_toSpec _)
    (demazureSchemeStep_submodule_le i) hU
    ⟨_, (demazureSchemeChain hU).isBounded_stepLattice i (hμ i)⟩
    ⟨_, (demazureSchemeChain hU).isBounded_stepLattice (i + 1) (hμ (i + 1))⟩
    (latticeChartEquiv_stepLattice_demazureSchemeChain hU (hμ i))
    (latticeChartEquiv_stepLattice_demazureSchemeChain hU (hμ (i + 1)))

/-- **Restriction of sections of the graded bundle.** For affine opens `V ≤ U` of the Demazure
resolution, the restriction to `V` of the class of a vector in the `i`-th member of the universal
chain over `U` is the class of its coefficientwise restriction. -/
@[simp]
theorem map_sectionsDemazureGradedEquiv_symm_mk (i : ℕ) {U V : (demazureScheme R n μ).left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)
    (v : ((demazureSchemeChain hU).stepLattice
      (PowerSeries.X_mem_nonZeroDivisors Γ((demazureScheme R n μ).left, U)) i).toSubmodule) :
    (demazureGraded R n μ i).obj.presheaf.map (homOfLE hVU).op
        ((sectionsDemazureGradedEquiv i hU).symm (Submodule.Quotient.mk v)) =
      (sectionsDemazureGradedEquiv i hV).symm (Submodule.Quotient.mk
        ⟨_, mapRingHom_mem_stepLattice_demazureSchemeChain hU hV hVU v.property⟩) :=
  map_sectionsLatticeChartSubquotientEquiv_symm_mk ..

/-- The identification of the pullback of the universal quotient along the morphism of the `i`-th
member with the classified quotient, on underlying modules. By definition its components are the
underlying morphisms of those of `pullbackLatticeChartQuotientIso`. -/
private abbrev demazureSchemeStepIso (i : ℕ) :
    ((FiniteLocallyFreeSheaf.pullback (demazureSchemeStep R n μ i)).obj
        (latticeChartQuotient R n (univ.sup μ))).obj ≅
      (stableClassifiedQuotient _ _ (demazureSchemeStep R n μ i)
        (demazureSchemeStepToLatticeChart_left_toSpec _)).obj :=
  (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
    (pullbackLatticeChartQuotientIso (demazureSchemeStep R n μ i)
      (demazureSchemeStepToLatticeChart_left_toSpec _))

variable (R n μ) in
/-- The **inclusion of the graded bundle** `gr i ⟶ (p (i + 1))^* Q`, where `p i` is the morphism
from `D_μ` to the chart that gives the `i`-th member of the chain and `Q` is the universal quotient
on the chart. On sections it is the map `L i ⧸ L (i + 1) ⟶ X ^ (-N) A⟦X⟧ⁿ ⧸ L (i + 1)`. -/
def demazureGradedι (i : ℕ) :
    (demazureGraded R n μ i).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback (demazureSchemeStep R n μ (i + 1))).obj
        (latticeChartQuotient R n (univ.sup μ))).obj :=
  stableClassifiedSubquotientι _ _
      (demazureSchemeStep R n μ i) (demazureSchemeStepToLatticeChart_left_toSpec _)
      (demazureSchemeStep R n μ (i + 1)) (demazureSchemeStepToLatticeChart_left_toSpec _)
      (demazureSchemeStep_submodule_le i) ≫
    (demazureSchemeStepIso (i + 1)).inv

variable (R n μ) in
/-- The **projection between the universal quotients** `(p (i + 1))^* Q ⟶ (p i)^* Q` at consecutive
members of the chain. On sections it is the map
`X ^ (-N) A⟦X⟧ⁿ ⧸ L (i + 1) ⟶ X ^ (-N) A⟦X⟧ⁿ ⧸ L i`. -/
def demazureQuotientMap (i : ℕ) :
    ((FiniteLocallyFreeSheaf.pullback (demazureSchemeStep R n μ (i + 1))).obj
        (latticeChartQuotient R n (univ.sup μ))).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback (demazureSchemeStep R n μ i)).obj
        (latticeChartQuotient R n (univ.sup μ))).obj :=
  (demazureSchemeStepIso (i + 1)).hom ≫
    stableClassifiedQuotientMap _ _
      (demazureSchemeStep R n μ i) (demazureSchemeStepToLatticeChart_left_toSpec _)
      (demazureSchemeStep R n μ (i + 1)) (demazureSchemeStepToLatticeChart_left_toSpec _)
      (demazureSchemeStep_submodule_le i) ≫
    (demazureSchemeStepIso i).inv

/-- **The inclusion of the graded bundle is that of the classified subquotient**, under the equality
`demazureGraded_def` and the identification `pullbackLatticeChartQuotientIso` of the pullback of the
universal quotient with the classified quotient. -/
theorem demazureGradedι_eq (i : ℕ) :
    demazureGradedι R n μ i =
      eqToHom (congrArg (·.obj) (demazureGraded_def i)) ≫
        stableClassifiedSubquotientι _ _
          (demazureSchemeStep R n μ i) (demazureSchemeStepToLatticeChart_left_toSpec _)
          (demazureSchemeStep R n μ (i + 1)) (demazureSchemeStepToLatticeChart_left_toSpec _)
          (demazureSchemeStep_submodule_le i) ≫
        (pullbackLatticeChartQuotientIso (demazureSchemeStep R n μ (i + 1))
          (demazureSchemeStepToLatticeChart_left_toSpec _)).inv.hom :=
  -- `demazureGradedι` is defined as the composite of the last two morphisms, and the equality
  -- `demazureGraded_def` holds by definition, so the `eqToHom` is an identity.
  (Category.id_comp _).symm

/-- **The projection between the universal quotients is that between the classified quotients**,
under the identifications `pullbackLatticeChartQuotientIso` of the pullbacks of the universal
quotient with the classified quotients. -/
theorem demazureQuotientMap_eq (i : ℕ) :
    demazureQuotientMap R n μ i =
      (pullbackLatticeChartQuotientIso (demazureSchemeStep R n μ (i + 1))
          (demazureSchemeStepToLatticeChart_left_toSpec _)).hom.hom ≫
        stableClassifiedQuotientMap _ _
          (demazureSchemeStep R n μ i) (demazureSchemeStepToLatticeChart_left_toSpec _)
          (demazureSchemeStep R n μ (i + 1)) (demazureSchemeStepToLatticeChart_left_toSpec _)
          (demazureSchemeStep_submodule_le i) ≫
        (pullbackLatticeChartQuotientIso (demazureSchemeStep R n μ i)
          (demazureSchemeStepToLatticeChart_left_toSpec _)).inv.hom :=
  (rfl)

/-- The graded bundle is killed by the projection between the universal quotients. -/
@[reassoc (attr := simp)]
theorem demazureGradedι_demazureQuotientMap (i : ℕ) :
    demazureGradedι R n μ i ≫ demazureQuotientMap R n μ i = 0 := by
  have hz := stableClassifiedSubquotientι_stableClassifiedQuotientMap _ _ _ _ _ _
    (demazureSchemeStep_submodule_le (R := R) (μ := μ) i)
  -- The two maps are composites with `demazureSchemeStepIso`, and `demazureGraded` is the
  -- subquotient, by definition.
  exact (Category.assoc _ _ _).trans <| (congrArg _ (Iso.inv_hom_id_assoc _ _)).trans <|
    (reassoc_of% hz) _ |>.trans zero_comp

/-- **The sequence of the graded bundle.** The sequence
`0 ⟶ gr i ⟶ (p (i + 1))^* Q ⟶ (p i)^* Q ⟶ 0` is exact. Over an affine open with coordinate ring
`A` and universal chain `L` it is the sequence
`0 ⟶ L i ⧸ L (i + 1) ⟶ X ^ (-N) A⟦X⟧ⁿ ⧸ L (i + 1) ⟶ X ^ (-N) A⟦X⟧ⁿ ⧸ L i ⟶ 0`. -/
theorem shortExact_demazureGraded (i : ℕ) :
    (ShortComplex.mk _ _ (demazureGradedι_demazureQuotientMap (R := R) (μ := μ) i)).ShortExact := by
  have hS := shortExact_stableClassifiedSubquotient _ _ _ _ _ _
    (demazureSchemeStep_submodule_le (R := R) (μ := μ) i)
  -- The sequence is isomorphic to the one of the classified subquotient. The squares commute since
  -- the maps are composites with `demazureSchemeStepIso` by definition.
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := .mk _ _ (stableClassifiedSubquotientι_stableClassifiedQuotientMap _ _ _ _ _ _ _))
    (S₂ := .mk _ _ (demazureGradedι_demazureQuotientMap i))
    (Iso.refl _) (demazureSchemeStepIso (i + 1)).symm (demazureSchemeStepIso i).symm
    (Category.id_comp _) ((demazureSchemeStepIso (i + 1)).inv_hom_id_assoc _)) hS

/-- **The inclusion of the graded bundle on sections** sends the class of a vector of `L i` to its
class modulo `L (i + 1)`. -/
@[simp]
theorem demazureGradedι_app_sectionsDemazureGradedEquiv_symm_mk (i : ℕ)
    {U : (demazureScheme R n μ).left.Opens} (hU : IsAffineOpen U)
    (v : ((demazureSchemeChain hU).stepLattice
      (PowerSeries.X_mem_nonZeroDivisors Γ((demazureScheme R n μ).left, U)) i).toSubmodule) :
    (demazureGradedι R n μ i).app U
        ((sectionsDemazureGradedEquiv i hU).symm (Submodule.Quotient.mk v)) =
      (sectionsPullbackLatticeChartQuotientEquiv (demazureSchemeStep R n μ (i + 1))
        (Over.w _) hU).symm (Submodule.Quotient.mk ⟨v, (isBounded_iff.mp
          ((demazureSchemeChain hU).isBounded_stepLattice i
            fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j)))).2 v.property⟩) := by
  rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk]
  -- `demazureGradedι` is a composite, and `sectionsDemazureGradedEquiv` is the description of the
  -- sections of the subquotient, by definition.
  exact (Scheme.Modules.Hom.comp_app_apply ..).trans <|
    congrArg ((demazureSchemeStepIso (i + 1)).inv.app U) <|
      stableClassifiedSubquotientι_app_sectionsLatticeChartSubquotientEquiv_symm_mk ..

/-- **The projection between the universal quotients on sections** sends the class of a vector
modulo `L (i + 1)` to its class modulo `L i`. -/
@[simp]
theorem demazureQuotientMap_app_sectionsPullbackLatticeChartQuotientEquiv_symm_mk (i : ℕ)
    {U : (demazureScheme R n μ).left.Opens} (hU : IsAffineOpen U)
    (v : piLattice Γ((demazureScheme R n μ).left, U) (Fin n) (-((univ.sup μ : ℕ) : ℤ))) :
    (demazureQuotientMap R n μ i).app U
        ((sectionsPullbackLatticeChartQuotientEquiv (demazureSchemeStep R n μ (i + 1))
          (Over.w _) hU).symm (Submodule.Quotient.mk v)) =
      (sectionsPullbackLatticeChartQuotientEquiv (demazureSchemeStep R n μ i)
        (Over.w _) hU).symm (Submodule.Quotient.mk v) := by
  let := (demazureScheme R n μ).sectionsAlgebra U
  rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk (demazureSchemeStep R n μ i)]
  -- `demazureQuotientMap` is a composite that starts with `demazureSchemeStepIso`, by definition.
  refine (comp_app_sectionsPullbackLatticeChartQuotientEquiv_symm_mk _ _
    (stableClassifiedQuotientπ_stableClassifiedQuotientMap_assoc ..) hU v).trans ?_
  exact Scheme.Modules.Hom.comp_app_apply ..

/-- **The rank of the graded bundles.** The `i`-th graded bundle has constant rank
`#{j | i < μ j}`. -/
@[simp]
theorem rank_demazureGraded (i : ℕ) (y : (demazureScheme R n μ).left) :
    (demazureGraded R n μ i).rank y = #{j | i < μ j} := by
  refine (FiniteLocallyFreeSheaf.forall_rankAtStalk_sections_iff _ (P := (· = #{j | i < μ j}))).1
    (fun V p ↦ ?_) y
  rw [Module.rankAtStalk_eq_of_equiv (sectionsDemazureGradedEquiv i V.property)]
  exact (demazureSchemeChain V.property).rankAtStalk_relQuotient_stepLattice_stepLattice_succ i p

private theorem mk_det_demazureGraded_mul (i : ℕ) :
    LineBundleClass.mk (demazureGraded R n μ i).det *
        LineBundleClass.pullback (demazureSchemeStep R n μ i)
          (.mk (latticeChartDeterminant R n _)) =
      LineBundleClass.pullback (demazureSchemeStep R n μ (i + 1))
        (.mk (latticeChartDeterminant R n _)) := by
  rw [LineBundleClass.pullback_mk_det _
      (pullbackLatticeChartQuotientIso (demazureSchemeStep R n μ i)
        (demazureSchemeStepToLatticeChart_left_toSpec _)),
    LineBundleClass.pullback_mk_det _
      (pullbackLatticeChartQuotientIso (demazureSchemeStep R n μ (i + 1))
        (demazureSchemeStepToLatticeChart_left_toSpec _)),
    demazureGraded_def]
  exact mk_det_stableClassifiedSubquotient_mul ..

/-- The determinant line of a member of the chain does not depend on the bound of the pole order. -/
private theorem pullback_demazureSchemeStepToLatticeChart_eq {i N M : ℕ}
    (hN : ∀ j, min i (μ j) ≤ N) (hM : ∀ j, min i (μ j) ≤ M) :
    LineBundleClass.pullback (demazureSchemeStepToLatticeChart R n μ hN).left
        (.mk (latticeChartDeterminant R n N)) =
      LineBundleClass.pullback (demazureSchemeStepToLatticeChart R n μ hM).left
        (.mk (latticeChartDeterminant R n M)) := by
  wlog h : N ≤ M generalizing N M
  · exact (this hM hN (le_of_not_ge h)).symm
  rw [← pullback_latticeChartDiagram_map_mk_latticeChartDeterminant R n h,
    LineBundleClass.pullback_comp, ← Over.comp_left,
    demazureSchemeStepToLatticeChart_comp_latticeChartDiagram_map]

/-- **The determinant line at the members of the chain.** The pullback of the determinant line along
the morphism of the `i`-th member of the chain is the product of the determinants of the graded
bundles `L k ⧸ L (k + 1)` for `k < i`, for every admissible bound `N` of the pole order. -/
-- high priority, so that `simp` applies it before `LineBundleClass.pullback_mk`
@[simp high]
theorem pullback_demazureSchemeStepToLatticeChart_mk_latticeChartDeterminant {i N : ℕ}
    (hN : ∀ j, min i (μ j) ≤ N) :
    LineBundleClass.pullback (demazureSchemeStepToLatticeChart R n μ hN).left
        (.mk (latticeChartDeterminant R n N)) =
      ∏ k ∈ range i, .mk (demazureGraded R n μ k).det := by
  rw [pullback_demazureSchemeStepToLatticeChart_eq hN
    fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j))]
  clear hN
  induction i with
  | zero =>
    rw [pullback_demazureSchemeStepToLatticeChart_eq _ (M := 0) (by simp),
      mk_latticeChartDeterminant_zero, LineBundleClass.pullback_one, range_zero, prod_empty]
  | succ i ih => rw [← mk_det_demazureGraded_mul, ih, prod_range_succ, mul_comm]

/-- **The determinant line on the Demazure resolution.** The pullback of the determinant line along
the map to the lattices is the product of the determinants of the graded bundles. -/
-- high priority, so that `simp` applies it before `LineBundleClass.pullback_mk`
@[simp high]
theorem pullback_demazureSchemeToLatticeChart_mk_latticeChartDeterminant :
    LineBundleClass.pullback (demazureSchemeToLatticeChart R n μ).left
        (.mk (latticeChartDeterminant R n (univ.sup μ))) =
      ∏ k ∈ range (univ.sup μ), .mk (demazureGraded R n μ k).det := by
  rw [← demazureSchemeStepToLatticeChart_eq_demazureSchemeToLatticeChart
      fun j ↦ le_sup (mem_univ j),
    pullback_demazureSchemeStepToLatticeChart_mk_latticeChartDeterminant]

end Graded

section Positivity

variable {a : ℕ → ℕ}

/-- The determinants of the graded bundles, multiplied up to an index, form a semiample class: it is
the pullback of an ample one. -/
private theorem isSemiample_prod_mk_det_demazureGraded (i : ℕ) :
    (∏ k ∈ range i, LineBundleClass.mk (demazureGraded R n μ k).det).IsSemiample := by
  rw [← pullback_demazureSchemeStepToLatticeChart_mk_latticeChartDeterminant
    fun j ↦ min_le_left i (μ j)]
  exact (isAmple_latticeChartDeterminant R n i).isSemiample.pullback _

/-- **Semiampleness of the weighted determinants.** The product of the determinants of the graded
bundles with weakly decreasing nonnegative integer weights `a 0 ≥ ⋯ ≥ a (N - 1) ≥ 0` is
semiample. -/
theorem isSemiample_prod_mk_det_demazureGraded_pow {N : ℕ}
    (ha : ∀ i, i + 1 < N → a (i + 1) ≤ a i) :
    (∏ i ∈ range N, LineBundleClass.mk (demazureGraded R n μ i).det ^ a i).IsSemiample := by
  -- extend the weights by zero
  let b (i : ℕ) := if i < N then a i else 0
  rw [prod_congr rfl fun i hi ↦ by rw [show a i = b i from (ite_eq_left (mem_range.1 hi)).symm],
    prod_range_pow_by_parts (f := b) (by grind)]
  exact (prod_induction _ _ (fun _ _ ↦ .mul) LineBundleClass.isSemiample_one fun i _ ↦
    (isSemiample_prod_mk_det_demazureGraded (i + 1)).pow _).mul
      ((isSemiample_prod_mk_det_demazureGraded N).pow _)

/-- **Ampleness of the weighted determinants.** Let `N` be the largest part of `μ`. The product of
the determinants of the graded bundles `L i ⧸ L (i + 1)` for `i < N` with strictly decreasing
positive weights `a 0 > ⋯ > a (N - 1) > 0` is ample on the Demazure resolution. -/
theorem isAmple_prod_mk_det_demazureGraded_pow (ha : ∀ i, i + 1 < univ.sup μ → a (i + 1) < a i)
    (ha₀ : ∀ i < univ.sup μ, 0 < a i) :
    (∏ i ∈ range (univ.sup μ), LineBundleClass.mk (demazureGraded R n μ i).det ^ a i).IsAmple := by
  -- extend the weights by zero
  let b (i : ℕ) := if i < univ.sup μ then a i else 0
  have hb : ∀ i < univ.sup μ, b (i + 1) < b i := by grind
  rw [prod_congr rfl fun i hi ↦ by rw [show a i = b i from (ite_eq_left (mem_range.1 hi)).symm],
    prod_range_pow_by_parts fun i hi ↦ (hb i hi).le]
  refine LineBundleClass.IsAmple.mul_of_isSemiample ?_
    ((isSemiample_prod_mk_det_demazureGraded _).pow _)
  have := isClosedImmersion_lift_demazureSchemeStepToLatticeChart R (μ := μ)
    fun j ↦ le_sup (mem_univ j)
  have key := LineBundleClass.isAmple_prod_pullback (fun i : Fin (univ.sup μ) ↦
    demazureSchemeStepToLatticeChart R n μ (i := i + 1) (N := univ.sup μ)
      fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j)))
    fun i ↦ (isAmple_latticeChartDeterminant R n _).pow (Nat.sub_pos_of_lt (hb i i.isLt))
  simpa only [LineBundleClass.pullback_pow,
    pullback_demazureSchemeStepToLatticeChart_mk_latticeChartDeterminant,
    Fin.prod_univ_eq_prod_range (fun i ↦ (∏ k ∈ range (i + 1),
      LineBundleClass.mk (demazureGraded R n μ k).det) ^ (b i - b (i + 1)))] using key

end Positivity

end TauCeti.AffineGrassmannian
