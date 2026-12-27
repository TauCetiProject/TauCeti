/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.GrassmannianOrbit
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Polynomial.LatticeChart
public import TauCeti.RingTheory.AffineGrassmannian.Polynomial.DiagonalLattice
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.UnitGroup
import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.WeilRestriction
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.RingTheory.WeilRestriction.Smooth

/-!
# Schematic closures of split Schubert bounds in the polynomial Grassmannian

Let `R` be a commutative ring and let `a i ∈ R` be a finite family of points of the affine line
`𝔸¹ = Spec R[X]`. Attach to each `a i` a coweight `ν i ∈ ℤⁿ` of the diagonal torus of `GLₙ`, and
choose a bound `N` for the absolute values of its entries. These data define the diagonal lattice
`Λ_ν = ⨁ j, (∏ i, (X - a i) ^ ν i j) R[X]`, an `R`-point of the Grassmannian of `GLₙ` over `𝔸¹` with
poles along the divisor `∑ i, a i`.

Let `S = ∏ i, (X - a i) ^ N`. Multiplication by `S` identifies the lattices between `S R[X]ⁿ` and
`S⁻¹ R[X]ⁿ` with submodules of the window `(R[X] ⧸ S²)ⁿ`. The lattice `Λ_ν` becomes the submodule
`⨁ j, (∏ i, (X - a i) ^ (N + ν i j))`, whose quotient is free of rank `∑ i j, (N + ν i j)`. The
positive loop group of `GLₙ` along the divisor acts on the window through its group of jets
`Res_{(R[X] ⧸ S²)/R} GLₙ`. The submodule given by `Λ_ν` is
`TauCeti.AffineGrassmannian.splitWindowPoint`.

The *polynomial Schubert closure* `TauCeti.AffineGrassmannian.polynomialSchubertClosure a hν` is the
scheme-theoretic closure of the orbit of `Λ_ν` under this group in the Grassmannian of quotients of
the window. This file proves the following.

* It is projective over `R`. It is integral when `R` is a domain, and flat over `R` when moreover
  the local rings of `R` are valuation rings.
* Its formation commutes with flat base change. When `R` is a domain with fraction field `K`, its
  generic fibre is the polynomial Schubert closure over `K` of the image of the same data.
* For `R → R'` injective, the polynomial Schubert closure over `R'` is schematically dense in it. So
  over a domain it is the schematic closure of its generic fibre.
* When all the `ν i` are central, it is `Spec R`.

## Relation to local models

When `R` is a field and the points `a i` are distinct, the orbit is expected to be the product of
the Schubert cells of the coweights `ν i`, and its closure to be the bound given by the family `ν`.
When `R` is the ring of integers of a splitting field of a Weil-restricted general linear group,
where the points `a i` can collide modulo a prime of `R`, the polynomial Schubert closure is
accordingly expected to be the local model in the references below, after extension of scalars to
`R`. None of these identifications is proved here, and neither is the independence of the closure
from `N`.

## Main declarations

* `TauCeti.AffineGrassmannian.polynomialSchubertClosure`: the closure, with
  `isProjectiveOver_overMk_polynomialSchubertClosure`, `isIntegral_polynomialSchubertClosure` and
  `flat_polynomialSchubertClosureToSpec`.
* `TauCeti.AffineGrassmannian.polynomialSchubertClosureToStableLocus`: the closed immersion into the
  scheme of submodules of the window that are stable under `X`.
* `TauCeti.AffineGrassmannian.polynomialSchubertClosureToChart`: the closed immersion into the
  chart of lattices with poles bounded by `S`, which is the previous one followed by the inclusion
  of a component (`polynomialSchubertClosureToChart_def`).
* `TauCeti.AffineGrassmannian.isPullback_polynomialSchubertClosureBaseChange`: compatibility with
  flat base change, in particular the description of the generic fibre.
* `TauCeti.AffineGrassmannian.isSchemeTheoreticallyDominant_polynomialSchubertClosureBaseChange` and
  `TauCeti.AffineGrassmannian.ker_polynomialSchubertClosureBaseChange_comp_ι`: density of the
  generic fibre.
* `TauCeti.AffineGrassmannian.isIso_polynomialSchubertClosureToSpec`: for central coweights, in
  particular for `ν = 0`, the closure is `Spec R`.

## References

* B. Levin, *Local models for Weil-restricted groups*, Compositio Math. 152 (2016),
  Definition 4.2.1 and Proposition 4.2.6.
* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Definition 3.2.6.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module.Grassmannian
open Polynomial

namespace TauCeti.AffineGrassmannian

section Closure

variable {R : Type u} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N)

attribute [local instance] Algebra.WeilRestriction.generalLinearStandardComodule

variable (N n) in
/-- The coordinate ring of the group of jets `Res_{(R[X] ⧸ S²)/R} GLₙ`, which acts on the window. -/
noncomputable abbrev SplitJetAlgebra : Type u :=
  Algebra.WeilRestriction R (SplitWindowRing a N)
    (GeneralLinear.coordinateHopfAlgebra (SplitWindowRing a N) n)

/-- The **polynomial Schubert closure** of the coweights `ν` at the points `a`: the scheme-theoretic
closure, in the Grassmannian of quotients of the window `(R[X] ⧸ S²)ⁿ`, of the orbit of the diagonal
lattice of `ν` under the group of jets of `GLₙ`. -/
noncomputable abbrev polynomialSchubertClosure : Scheme.{u} :=
  Comodule.grassmannianOrbitClosure (SplitJetAlgebra n a N) (splitWindowPoint a hν)

/-- The closed immersion of the polynomial Schubert closure into the Grassmannian of the window. -/
noncomputable abbrev polynomialSchubertClosureι :
    polynomialSchubertClosure a hν ⟶ scheme R (Fin n → SplitWindowRing a N) (splitRank N ν) :=
  Comodule.grassmannianOrbitClosureι (SplitJetAlgebra n a N) (splitWindowPoint a hν)

/-- The structure morphism of the polynomial Schubert closure. -/
noncomputable abbrev polynomialSchubertClosureToSpec :
    polynomialSchubertClosure a hν ⟶ Spec (.of R) :=
  Comodule.grassmannianOrbitClosureToSpec (SplitJetAlgebra n a N) (splitWindowPoint a hν)

/-- The polynomial Schubert closure is projective over `R`. -/
theorem isProjectiveOver_overMk_polynomialSchubertClosure :
    (Over.mk (polynomialSchubertClosureToSpec a hν)).left.IsProjectiveOver R :=
  Comodule.isProjectiveOver_overMk_grassmannianOrbitClosure _

/-- Over a domain, the polynomial Schubert closure is integral. -/
instance isIntegral_polynomialSchubertClosure [IsDomain R] :
    IsIntegral (polynomialSchubertClosure a hν) :=
  -- the coordinate ring of the group of jets is a domain (`isDomain_generalLinear`)
  inferInstance

/-- The polynomial Schubert closure is flat over a domain whose local rings are valuation rings, for
instance a discrete valuation ring. -/
theorem flat_polynomialSchubertClosureToSpec [IsDomain R]
    (hR : ∀ s : Spec (.of R), ValuationRing ((Spec (.of R)).presheaf.stalk s)) :
    Flat (polynomialSchubertClosureToSpec a hν) :=
  Comodule.flat_grassmannianOrbitClosureToSpec hR _

/-- If the coweights `ν i` are central, that is, if `ν i j = c i` does not depend on `j`, then the
polynomial Schubert closure is the base `Spec R`. This includes the case `ν = 0`. -/
theorem isIso_polynomialSchubertClosureToSpec {c : ι → ℤ} (hc : ∀ i j, ν i j = c i) :
    IsIso (polynomialSchubertClosureToSpec a hν) := by
  let D : R[X] := ∏ i, (X - C (a i)) ^ (N + c i).toNat
  have hD (j) : splitDivisor a N ν j = D := by simp only [splitDivisor_def, hc, D]
  let := GeneralLinear.standardComodule (SplitWindowRing a N) n
  refine Algebra.WeilRestriction.isIso_grassmannianOrbitClosureToSpec_of_eq_range_lsmul _ _
    (AdjoinRoot.mk _ D) (Submodule.ext fun m ↦ ?_)
  -- both sides say that every coordinate of `m` is a multiple of the class of `D`
  simp only [mem_splitWindowPoint_iff, hD, LinearMap.mem_range, Algebra.lsmul_coe, funext_iff,
    Pi.smul_apply, smul_eq_mul, dvd_def, eq_comm, Classical.skolem]

/-- The polynomial Schubert closure is contained in the closed subscheme of submodules of the window
that are stable under `X`. -/
theorem schemeStableLocus_le_ker_polynomialSchubertClosureι :
    schemeStableLocus (splitRank N ν) (windowShift (splitPole a N * splitPole a N) (Fin n)) ≤
      (polynomialSchubertClosureι a hν).ker := by
  have h : windowShift (splitPole a N * splitPole a N) (Fin n) =
      Algebra.lsmul R R (Fin n → SplitWindowRing a N) (AdjoinRoot.root _) :=
    LinearMap.ext fun m ↦ windowShift_apply _ _ m
  let := GeneralLinear.standardComodule (SplitWindowRing a N) n
  rw [h]
  exact Algebra.WeilRestriction.schemeStableLocus_lsmul_le_ker_grassmannianOrbitClosureι _ _ _
    fun _ ↦ smul_mem_splitWindowPoint a hν _

/-- The morphism from the polynomial Schubert closure to the closed subscheme of the Grassmannian of
the window whose points are the submodules stable under `X`. -/
noncomputable def polynomialSchubertClosureToStableLocus :
    polynomialSchubertClosure a hν ⟶ (schemeStableLocus (splitRank N ν)
      (windowShift (splitPole a N * splitPole a N) (Fin n))).subscheme :=
  IsClosedImmersion.lift (schemeStableLocus (splitRank N ν)
      (windowShift (splitPole a N * splitPole a N) (Fin n))).subschemeι
    (polynomialSchubertClosureι a hν)
    ((Scheme.IdealSheafData.ker_subschemeι _).trans_le
      (schemeStableLocus_le_ker_polynomialSchubertClosureι a hν))

/-- The morphism to the subscheme of `X`-stable submodules is the restriction of the closed
immersion into the Grassmannian of the window. -/
@[reassoc (attr := simp)]
theorem polynomialSchubertClosureToStableLocus_comp_subschemeι :
    polynomialSchubertClosureToStableLocus a hν ≫ (schemeStableLocus (splitRank N ν)
      (windowShift (splitPole a N * splitPole a N) (Fin n))).subschemeι =
        polynomialSchubertClosureι a hν :=
  IsClosedImmersion.lift_fac _ _ _

/-- The polynomial Schubert closure is a closed subscheme of the scheme of `X`-stable submodules of
the window. -/
instance isClosedImmersion_polynomialSchubertClosureToStableLocus :
    IsClosedImmersion (polynomialSchubertClosureToStableLocus a hν) := by
  rw [polynomialSchubertClosureToStableLocus]
  infer_instance

/-- The morphism from the polynomial Schubert closure to the chart of lattices with poles bounded by
`S = splitPole a N`, whose points are the `R[X]`-lattices between `S R[X]ⁿ` and `S⁻¹ R[X]ⁿ`. -/
noncomputable def polynomialSchubertClosureToChart [Nontrivial R] :
    polynomialSchubertClosure a hν ⟶ polynomialLatticeChart (splitPole a N) n :=
  polynomialSchubertClosureToStableLocus a hν ≫
  Sigma.ι (fun r : Fin ((splitPole a N * splitPole a N).natDegree * n + 1) ↦
    (schemeStableLocus (r : ℕ) (windowShift (splitPole a N * splitPole a N) (Fin n))).subscheme)
    ⟨splitRank N ν, Nat.lt_succ_of_le (splitRank_le a fun i j ↦ (le_abs_self _).trans (hν i j))⟩

/-- The morphism to the chart is `polynomialSchubertClosureToStableLocus`, followed by the inclusion
of the component of submodules with quotient of rank `splitRank N ν`. -/
theorem polynomialSchubertClosureToChart_def [Nontrivial R] :
    polynomialSchubertClosureToChart a hν = polynomialSchubertClosureToStableLocus a hν ≫
      Sigma.ι (fun r : Fin ((splitPole a N * splitPole a N).natDegree * n + 1) ↦
        (schemeStableLocus (r : ℕ)
          (windowShift (splitPole a N * splitPole a N) (Fin n))).subscheme)
        ⟨splitRank N ν,
          Nat.lt_succ_of_le (splitRank_le a fun i j ↦ (le_abs_self _).trans (hν i j))⟩ :=
  (rfl)

/-- The morphism to the chart is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem polynomialSchubertClosureToChart_toSpec [Nontrivial R] :
    polynomialSchubertClosureToChart a hν ≫ polynomialLatticeChartToSpec (splitPole a N) n =
      polynomialSchubertClosureToSpec a hν := by
  rw [polynomialSchubertClosureToChart, Category.assoc, ι_schemeStableLocusCoproductToSpec,
    polynomialSchubertClosureToStableLocus_comp_subschemeι_assoc]

/-- The polynomial Schubert closure is a closed subscheme of the chart of lattices with poles
bounded by `S = splitPole a N`. -/
instance isClosedImmersion_polynomialSchubertClosureToChart [Nontrivial R] :
    IsClosedImmersion (polynomialSchubertClosureToChart a hν) := by
  rw [polynomialSchubertClosureToChart]
  infer_instance

end Closure

section BaseChange

variable {R : Type u} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N) (R' : Type u) [CommRing R'] [Algebra R R']

attribute [local instance] splitWindowAlgebra isScalarTower_splitWindowRing
  isPushout_splitWindowRing Algebra.WeilRestriction.generalLinearStandardComodule

/-- For an `R`-algebra `R'`, the morphism from the polynomial Schubert closure of `ν` at the images
of the points `a` in `R'` to the polynomial Schubert closure of `ν` at the points `a`. -/
noncomputable def polynomialSchubertClosureBaseChange :
    polynomialSchubertClosure (algebraMap R R' ∘ a) hν ⟶ polynomialSchubertClosure a hν :=
  Comodule.grassmannianOrbitClosureMap _
    (Algebra.WeilRestriction.grassmannianOrbitMap_generalLinear_comp_grassmannianSchemeHom
      (algebraMap_comp_mem_splitWindowPoint a hν R'))

/-- The morphism between polynomial Schubert closures is compatible with the morphism between the
Grassmannians of the windows. -/
@[reassoc (attr := simp)]
theorem polynomialSchubertClosureBaseChange_comp_ι :
    polynomialSchubertClosureBaseChange a hν R' ≫ polynomialSchubertClosureι a hν =
      polynomialSchubertClosureι (algebraMap R R' ∘ a) hν ≫
        (Algebra.IsPushout.isBaseChange_compLeft R (SplitWindowRing a N) R'
          (SplitWindowRing (algebraMap R R' ∘ a) N) (Fin n)).grassmannianSchemeHom
            (splitRank N ν) :=
  Comodule.grassmannianOrbitClosureMap_comp_ι _ _

/-- The morphism between polynomial Schubert closures is compatible with the projection between the
groups of jets, through the morphisms from the groups to the orbit closures. -/
@[reassoc (attr := simp)]
theorem toImage_comp_polynomialSchubertClosureBaseChange :
    (Comodule.grassmannianOrbitMap (SplitJetAlgebra n (algebraMap R R' ∘ a) N)
        (splitWindowPoint (algebraMap R R' ∘ a) hν)).toImage ≫
          polynomialSchubertClosureBaseChange a hν R' =
      Algebra.WeilRestriction.generalLinearBaseChange R (SplitWindowRing a N) R'
          (SplitWindowRing (algebraMap R R' ∘ a) N) n ≫
        (Comodule.grassmannianOrbitMap (SplitJetAlgebra n a N) (splitWindowPoint a hν)).toImage :=
  Comodule.toImage_comp_grassmannianOrbitClosureMap _ _

/-- **The generic fibre of the polynomial Schubert closure.** The formation of the polynomial
Schubert closure commutes with flat base change. For the fraction field `R'` of a domain `R`, this
identifies its generic fibre with the polynomial Schubert closure over `R'`. -/
theorem isPullback_polynomialSchubertClosureBaseChange [Module.Flat R R'] :
    IsPullback (polynomialSchubertClosureBaseChange a hν R')
      (polynomialSchubertClosureToSpec (algebraMap R R' ∘ a) hν)
      (polynomialSchubertClosureToSpec a hν) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
  (Comodule.isPullback_grassmannianOrbitClosureMap _ _
    (Algebra.WeilRestriction.isPullback_generalLinearBaseChange _ _ _ _ _)).paste_vert
      (IsBaseChange.isPullback_grassmannianSchemeHom _ _)

/-- **Density of the generic fibre.** If `R → R'` is injective, then the polynomial Schubert closure
over `R'` maps to that over `R` by a schematically dominant morphism. -/
instance isSchemeTheoreticallyDominant_polynomialSchubertClosureBaseChange [FaithfulSMul R R'] :
    IsSchemeTheoreticallyDominant (polynomialSchubertClosureBaseChange a hν R') :=
  Comodule.isSchemeTheoreticallyDominant_grassmannianOrbitClosureMap _ _
    (Algebra.WeilRestriction.isPullback_generalLinearBaseChange _ _ _ _ _)

/-- **The polynomial Schubert closure is a schematic closure.** If `R → R'` is injective, for
instance the inclusion of a domain in its fraction field, then the ideal sheaf of the polynomial
Schubert closure over `R` is the kernel of the morphism from the polynomial Schubert closure over
`R'` to the Grassmannian of the window over `R`. -/
theorem ker_polynomialSchubertClosureBaseChange_comp_ι [FaithfulSMul R R'] :
    (polynomialSchubertClosureBaseChange a hν R' ≫ polynomialSchubertClosureι a hν).ker =
      (polynomialSchubertClosureι a hν).ker :=
  Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant _ _

end BaseChange

end TauCeti.AffineGrassmannian
