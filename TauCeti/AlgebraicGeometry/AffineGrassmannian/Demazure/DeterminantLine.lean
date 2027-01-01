/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Demazure.Scheme
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.DeterminantLine
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.Algebra.BigOperators.Module
import TauCeti.AlgebraicGeometry.LineBundle.Ample.Product
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# The determinant lines on the Demazure resolution

Let `R` be a commutative ring and `μ : Fin n → ℕ`, with largest part `N`. The Demazure resolution
`D_μ` of the bounded piece `Gr_{≤μ}` of the loop Grassmannian of `GL_n` is a projective scheme over
`Spec R` (`TauCeti.AffineGrassmannian.demazureScheme`), whose points over an `R`-algebra `A` are
chains of lattices `A⟦X⟧ⁿ = L 0 ⊇ L 1 ⊇ ⋯ ⊇ L N`. The quotients `L i ⧸ L (i + 1)` are finite
projective of rank `#{j | i < μ j}` over `A`, and glue to a vector bundle `gr i` on `D_μ`, the
`i`-th *graded bundle* (`TauCeti.AffineGrassmannian.demazureGraded`). This file computes the
pullback to `D_μ` of the determinant line of the charts in terms of the determinants of these
bundles, and proves that the products of these determinants with strictly decreasing positive
weights are ample.

For the `i`-th member `p i : D_μ ⟶ latticeChart R n N` of the chain and the universal quotient `Q`
of the chart, the sequence `0 ⟶ gr i ⟶ (p (i + 1))^* Q ⟶ (p i)^* Q ⟶ 0` is exact
(`TauCeti.AffineGrassmannian.exists_shortExact_demazureGraded`). The lattice `L 0` is standard, and
the determinant line is trivial at the standard lattice, so the pullback of `det Q` along `p i` is
the tensor product of the `det (gr k)` for `k < i`. In particular the pullback of `det Q` along the
map to the last member is the tensor product of all `det (gr k)`.

The members `L 1, …, L N` embed `D_μ` as a closed subscheme into a product of `N` copies of the
chart, and `det Q` is ample on the chart. So `⨂ᵢ (p i)^* (det Q) ^ c i` is ample if all `c i` are
positive. Summation by parts turns this into the statement that `⨂ᵢ det (gr i) ^ a i` is ample for
weights `a 0 > a 1 > ⋯ > a (N - 1) > 0`. For weakly decreasing weights the same argument shows that
it is semiample. The base ring is arbitrary, in particular possibly nonreduced.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureSchemeChain`: the chain of lattices over an affine open of
  `D_μ`.
* `TauCeti.AffineGrassmannian.demazureGraded R n μ i`: the vector bundle `L i ⧸ L (i + 1)` on `D_μ`;
  `TauCeti.AffineGrassmannian.sectionsDemazureGradedEquiv`: its sections over affine opens.

## Main results

* `TauCeti.AffineGrassmannian.rank_demazureGraded`: the rank of `L i ⧸ L (i + 1)` is
  `#{j | i < μ j}`.
* `TauCeti.AffineGrassmannian.exists_shortExact_demazureGraded`: the exact sequence of the graded
  bundle and the universal quotients of consecutive members of the chain.
* `TauCeti.AffineGrassmannian.pullback_demazureSchemeToLatticeChart_mk_latticeChartDeterminant`: the
  pullback of the determinant line to `D_μ` is the product of the determinants of the graded
  bundles.
* `TauCeti.AffineGrassmannian.isAmple_prod_mk_det_demazureGraded_pow`: the product of the
  determinants of the graded bundles with strictly decreasing positive weights is ample;
  `TauCeti.AffineGrassmannian.isSemiample_prod_mk_det_demazureGraded_pow`: with weakly decreasing
  weights it is semiample.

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

section Chain

variable {U : (demazureScheme R n μ).left.Opens} (hU : IsAffineOpen U)

/-- **The universal chain** over an affine open `U` of the Demazure resolution, with coordinate ring
`A`: the chain of lattices in `A⸨X⸩ⁿ` of the point `Spec A ≅ U ⟶ D_μ`. -/
def demazureSchemeChain :
    DemazureSublattice (Ideal.span {(PowerSeries.X : Γ((demazureScheme R n μ).left, U)⟦X⟧)}) μ
      (standard Γ((demazureScheme R n μ).left, U)⟦X⟧ Γ((demazureScheme R n μ).left, U)⸨X⸩
        (Fin n)) :=
  letI := (demazureScheme R n μ).sectionsAlgebra U
  (demazureSchemeEquiv R Γ((demazureScheme R n μ).left, U)).symm
    ⟨hU.fromSpec, (demazureScheme R n μ).hom.fromSpec_toSpec hU⟩

/-- The point of the universal chain over `U` is the inclusion of `U`. -/
@[simp]
theorem demazureSchemeEquiv_demazureSchemeChain :
    letI := (demazureScheme R n μ).sectionsAlgebra U
    (demazureSchemeEquiv R Γ((demazureScheme R n μ).left, U) (demazureSchemeChain hU)).val =
      hU.fromSpec := by
  let := (demazureScheme R n μ).sectionsAlgebra U
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- **The members of the universal chain.** The `i`-th lattice of the universal chain over an affine
open `U` is the lattice of the restriction to `U` of the morphism of the `i`-th member. -/
theorem latticeChartEquiv_stepLattice_demazureSchemeChain {i N : ℕ} (hN : ∀ j, min i (μ j) ≤ N) :
    letI := (demazureScheme R n μ).sectionsAlgebra U
    (latticeChartEquiv R n N Γ((demazureScheme R n μ).left, U)
        ⟨(demazureSchemeChain hU).stepLattice (PowerSeries.X_mem_nonZeroDivisors
            Γ((demazureScheme R n μ).left, U)) i,
          (demazureSchemeChain hU).isBounded_stepLattice i hN⟩).val =
      hU.fromSpec ≫ (demazureSchemeStepToLatticeChart R n μ hN).left := by
  let := (demazureScheme R n μ).sectionsAlgebra U
  rw [← demazureSchemeEquiv_comp_demazureSchemeStepToLatticeChart,
    demazureSchemeEquiv_demazureSchemeChain]

end Chain

section Graded

variable (R n μ) in
/-- The morphism of the `i`-th member of the chain to the chart of pole order the largest part of
`μ`, as a morphism of schemes. -/
private abbrev stepHom (i : ℕ) : (demazureScheme R n μ).left ⟶ latticeChart R n (univ.sup μ) :=
  (demazureSchemeStepToLatticeChart R n μ (i := i)
    fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j))).left

private theorem stepHom_toSpec (i : ℕ) :
    stepHom R n μ i ≫ latticeChartToSpec R n (univ.sup μ) = (demazureScheme R n μ).hom :=
  Over.w (demazureSchemeStepToLatticeChart R n μ (i := i)
    fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j)))

private theorem stepHom_submodule_le (i : ℕ) (U : (demazureScheme R n μ).left.affineOpens) :
    (stableClassifiedKernelData _ _ (stepHom R n μ (i + 1)) (stepHom_toSpec _)).submodule U ≤
      (stableClassifiedKernelData _ _ (stepHom R n μ i) (stepHom_toSpec _)).submodule U := by
  refine stableClassifiedKernelData_submodule_le _ _ _ _ _ _ (fun U ↦ ?_) U
  let := (demazureScheme R n μ).sectionsAlgebra U
  simp only [stepHom, ← latticeChartEquiv_stepLattice_demazureSchemeChain U.property,
    stableCoproductKernel_latticeChartEquiv, Subtype.coe_le_coe,
    boundedTensorEquiv_le_boundedTensorEquiv_iff]
  exact (demazureSchemeChain U.property).stepLattice_antitone _ i.le_succ

variable (R n μ) in
/-- The **`i`-th graded bundle** of the Demazure resolution: the finite locally free sheaf on `D_μ`
whose sections over an affine open `U` are the quotient `L i ⧸ L (i + 1)` of consecutive members of
the universal chain over `U` (`sectionsDemazureGradedEquiv`). -/
def demazureGraded (i : ℕ) : FiniteLocallyFreeSheaf (demazureScheme R n μ).left :=
  stableClassifiedSubquotient _ _ (stepHom R n μ i) (stepHom_toSpec i) (stepHom R n μ (i + 1))
    (stepHom_toSpec (i + 1)) (stepHom_submodule_le i)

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
  sectionsLatticeChartSubquotientEquiv _ (stepHom_toSpec i) _ (stepHom_toSpec (i + 1))
    (stepHom_submodule_le i) hU
    ⟨_, (demazureSchemeChain hU).isBounded_stepLattice i (hμ i)⟩
    ⟨_, (demazureSchemeChain hU).isBounded_stepLattice (i + 1) (hμ (i + 1))⟩
    (latticeChartEquiv_stepLattice_demazureSchemeChain hU (hμ i))
    (latticeChartEquiv_stepLattice_demazureSchemeChain hU (hμ (i + 1)))

/-- **The sequence of the graded bundle.** Let `p i` be the morphism from `D_μ` to the chart of pole
order the largest part `N` of `μ` that gives the `i`-th member of the chain, and let `Q` be the
universal quotient on the chart. There is a short exact sequence
`0 ⟶ gr i ⟶ (p (i + 1))^* Q ⟶ (p i)^* Q ⟶ 0`. Over an affine open with coordinate ring `A` and
universal chain `L` it is the sequence
`0 ⟶ L i ⧸ L (i + 1) ⟶ X ^ (-N) A⟦X⟧ⁿ ⧸ L (i + 1) ⟶ X ^ (-N) A⟦X⟧ⁿ ⧸ L i ⟶ 0`: both maps send the
class of a vector to its class. -/
theorem exists_shortExact_demazureGraded (i : ℕ) :
    have hμ (i : ℕ) (j : Fin n) : min i (μ j) ≤ univ.sup μ :=
      (min_le_right _ _).trans (le_sup (mem_univ j))
    let p (i : ℕ) := demazureSchemeStepToLatticeChart R n μ (hμ i)
    ∃ (a : (demazureGraded R n μ i).obj ⟶ ((FiniteLocallyFreeSheaf.pullback (p (i + 1)).left).obj
          (latticeChartQuotient R n (univ.sup μ))).obj)
      (b : ((FiniteLocallyFreeSheaf.pullback (p (i + 1)).left).obj
          (latticeChartQuotient R n (univ.sup μ))).obj ⟶
        ((FiniteLocallyFreeSheaf.pullback (p i).left).obj
          (latticeChartQuotient R n (univ.sup μ))).obj)
      (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact ∧
        ∀ (U : (demazureScheme R n μ).left.Opens) (hU : IsAffineOpen U),
          letI hX := PowerSeries.X_mem_nonZeroDivisors Γ((demazureScheme R n μ).left, U)
          (∀ v : ((demazureSchemeChain hU).stepLattice hX i).toSubmodule,
            a.app U ((sectionsDemazureGradedEquiv i hU).symm (Submodule.Quotient.mk v)) =
              (sectionsPullbackLatticeChartQuotientEquiv (p (i + 1)).left (Over.w _) hU).symm
                (Submodule.Quotient.mk ⟨v, (isBounded_iff.mp
                  ((demazureSchemeChain hU).isBounded_stepLattice i (hμ i))).2 v.property⟩)) ∧
          ∀ v : piLattice Γ((demazureScheme R n μ).left, U) (Fin n) (-((univ.sup μ : ℕ) : ℤ)),
            b.app U ((sectionsPullbackLatticeChartQuotientEquiv (p (i + 1)).left (Over.w _) hU).symm
                (Submodule.Quotient.mk v)) =
              (sectionsPullbackLatticeChartQuotientEquiv (p i).left (Over.w _) hU).symm
                (Submodule.Quotient.mk v) := by
  intro hμ p
  -- the isomorphisms of underlying modules; by definition their components are the underlying
  -- morphisms of those of `pullbackLatticeChartQuotientIso`
  let e (i : ℕ) := (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
    (pullbackLatticeChartQuotientIso (stepHom R n μ i) (stepHom_toSpec i))
  let ι := stableClassifiedSubquotientι _ _ (stepHom R n μ i) (stepHom_toSpec i)
    (stepHom R n μ (i + 1)) (stepHom_toSpec (i + 1)) (stepHom_submodule_le i)
  let q := stableClassifiedQuotientMap _ _ (stepHom R n μ i) (stepHom_toSpec i)
    (stepHom R n μ (i + 1)) (stepHom_toSpec (i + 1)) (stepHom_submodule_le i)
  have hz : ι ≫ q = 0 := stableClassifiedSubquotientι_stableClassifiedQuotientMap ..
  have hz' : (ι ≫ (e (i + 1)).inv) ≫ (e (i + 1)).hom ≫ q ≫ (e i).inv = 0 := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hz, zero_comp]
  refine ⟨ι ≫ (e (i + 1)).inv, (e (i + 1)).hom ≫ q ≫ (e i).inv, hz',
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := .mk ι q hz)
      (S₂ := .mk (ι ≫ (e (i + 1)).inv) ((e (i + 1)).hom ≫ q ≫ (e i).inv) hz')
      (Iso.refl _) (e (i + 1)).symm (e i).symm (Category.id_comp _)
      ((e (i + 1)).inv_hom_id_assoc _)) (shortExact_stableClassifiedSubquotient ..),
    fun U hU ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk]
    exact (Scheme.Modules.Hom.comp_app_apply ..).trans <| congrArg ((e (i + 1)).inv.app U) <|
      stableClassifiedSubquotientι_app_sectionsLatticeChartSubquotientEquiv_symm_mk ..
  · let := (demazureScheme R n μ).sectionsAlgebra U
    rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk (p i).left]
    refine (comp_app_sectionsPullbackLatticeChartQuotientEquiv_symm_mk _ _
      ((Category.assoc _ _ _).symm.trans (stableClassifiedQuotientπ_stableClassifiedQuotientMap ..
        =≫ (e i).inv)) hU v).trans ?_
    exact Scheme.Modules.Hom.comp_app_apply ..

/-- **The rank of the graded bundles.** The `i`-th graded bundle has constant rank
`#{j | i < μ j}`. -/
@[simp]
theorem rank_demazureGraded (i : ℕ) (y : (demazureScheme R n μ).left) :
    (demazureGraded R n μ i).rank y = #{j | i < μ j} := by
  refine (FiniteLocallyFreeSheaf.forall_rankAtStalk_sections_iff _ (P := (· = #{j | i < μ j}))).1
    (fun V p ↦ ?_) y
  rw [Module.rankAtStalk_eq_of_equiv (sectionsDemazureGradedEquiv i V.property)]
  exact (demazureSchemeChain V.property).rankAtStalk_relQuotient_stepLattice_succ i p

private theorem mk_det_demazureGraded_mul (i : ℕ) :
    LineBundleClass.mk (demazureGraded R n μ i).det *
        LineBundleClass.pullback (stepHom R n μ i) (.mk (latticeChartDeterminant R n _)) =
      LineBundleClass.pullback (stepHom R n μ (i + 1)) (.mk (latticeChartDeterminant R n _)) := by
  rw [LineBundleClass.pullback_mk_det _ (pullbackLatticeChartQuotientIso _ (stepHom_toSpec i)),
    LineBundleClass.pullback_mk_det _ (pullbackLatticeChartQuotientIso _ (stepHom_toSpec (i + 1)))]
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
bundles with weakly decreasing weights `a 0 ≥ ⋯ ≥ a (N - 1)` is semiample. The value `a N`, which
does not occur in the product, can be taken to be `0`. -/
theorem isSemiample_prod_mk_det_demazureGraded_pow {N : ℕ} (ha : ∀ i < N, a (i + 1) ≤ a i) :
    (∏ i ∈ range N, LineBundleClass.mk (demazureGraded R n μ i).det ^ a i).IsSemiample := by
  rw [prod_range_pow_by_parts ha]
  exact (prod_induction _ _ (fun _ _ ↦ .mul) LineBundleClass.isSemiample_one fun i _ ↦
    (isSemiample_prod_mk_det_demazureGraded (i + 1)).pow _).mul
      ((isSemiample_prod_mk_det_demazureGraded N).pow _)

/-- **Ampleness of the weighted determinants.** Let `N` be the largest part of `μ`. The product of
the determinants of the graded bundles `L i ⧸ L (i + 1)` for `i < N` with strictly decreasing
positive weights `a 0 > ⋯ > a (N - 1) > 0` is ample on the Demazure resolution. The value `a N`,
which does not occur in the product, can be taken to be `0`. -/
theorem isAmple_prod_mk_det_demazureGraded_pow (ha : ∀ i < univ.sup μ, a (i + 1) < a i) :
    (∏ i ∈ range (univ.sup μ), LineBundleClass.mk (demazureGraded R n μ i).det ^ a i).IsAmple := by
  rw [prod_range_pow_by_parts fun i hi ↦ (ha i hi).le]
  refine LineBundleClass.IsAmple.mul_of_isSemiample ?_
    ((isSemiample_prod_mk_det_demazureGraded _).pow _)
  have := isClosedImmersion_lift_demazureSchemeStepToLatticeChart R (μ := μ)
    fun j ↦ le_sup (mem_univ j)
  have key := LineBundleClass.isAmple_prod_pullback (fun i : Fin (univ.sup μ) ↦
    demazureSchemeStepToLatticeChart R n μ (i := i + 1) (N := univ.sup μ)
      fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j)))
    fun i ↦ (isAmple_latticeChartDeterminant R n _).pow (Nat.sub_pos_of_lt (ha i i.isLt))
  simpa only [LineBundleClass.pullback_pow,
    pullback_demazureSchemeStepToLatticeChart_mk_latticeChartDeterminant,
    Fin.prod_univ_eq_prod_range (fun i ↦ (∏ k ∈ range (i + 1),
      LineBundleClass.mk (demazureGraded R n μ k).det) ^ (a i - a (i + 1)))] using key

end Positivity

end TauCeti.AffineGrassmannian
