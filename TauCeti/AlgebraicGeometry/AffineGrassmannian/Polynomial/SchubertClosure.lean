/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.GrassmannianOrbit
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Polynomial.LatticeChart
import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.WeilRestriction
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.RingTheory.AdjoinRoot.BaseChange
import TauCeti.RingTheory.Grassmannian.Pi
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
`Res_{(R[X] ⧸ S²)/R} GLₙ`.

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

* `TauCeti.AffineGrassmannian.splitPole`, `TauCeti.AffineGrassmannian.splitDivisor`: the monic
  polynomials `∏ i, (X - a i) ^ N` and `∏ i, (X - a i) ^ (N + ν i j)`.
* `TauCeti.AffineGrassmannian.splitWindowPoint`: the submodule of the window given by `Λ_ν`, with
  its membership criterion `mk_mem_splitWindowPoint_iff`.
* `TauCeti.AffineGrassmannian.polynomialSchubertClosure`: the closure, with
  `isProjectiveOver_polynomialSchubertClosure`, `isIntegral_polynomialSchubertClosure` and
  `flat_polynomialSchubertClosureToSpec`.
* `TauCeti.AffineGrassmannian.polynomialSchubertClosureToStableLocus`: the closed immersion into the
  scheme of submodules of the window that are stable under `X`.
* `TauCeti.AffineGrassmannian.polynomialSchubertClosureToChart`: the closed immersion into the
  chart of lattices with poles bounded by `S`, which is the previous one followed by the inclusion
  of a component (`polynomialSchubertClosureToChart_eq`).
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

section Data

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) (N : ℕ)
  (ν : ι → Fin n → ℤ)

/-- The polynomial `∏ i, (X - a i) ^ N` bounding the poles at the points `a i`. -/
noncomputable def splitPole : R[X] := ∏ i, (X - C (a i)) ^ N

/-- The polynomial `∏ i, (X - a i) ^ (N + ν i j)`, whose multiples form the `j`-th summand of the
lattice of the coweights `ν` after multiplication by `splitPole a N`. The exponents are truncated at
zero; no truncation occurs when `|ν i j| ≤ N`. -/
noncomputable def splitDivisor (j : Fin n) : R[X] := ∏ i, (X - C (a i)) ^ (N + ν i j).toNat

/-- The sum `∑ i j, (N + ν i j)`, with summands truncated at zero. When `|ν i j| ≤ N`, no truncation
occurs, and this is the rank of the quotient of the window by the lattice of the coweights `ν`. -/
def splitRank : ℕ := ∑ j, ∑ i, (N + ν i j).toNat

/-- `splitPole a N` is the product `∏ i, (X - a i) ^ N`. -/
theorem splitPole_def : splitPole a N = ∏ i, (X - C (a i)) ^ N :=
  (rfl)

/-- `splitDivisor a N ν j` is the product `∏ i, (X - a i) ^ (N + ν i j)`, with exponents truncated
at zero. -/
theorem splitDivisor_def (j : Fin n) :
    splitDivisor a N ν j = ∏ i, (X - C (a i)) ^ (N + ν i j).toNat :=
  (rfl)

/-- `splitRank N ν` is the sum `∑ i j, (N + ν i j)`, with summands truncated at zero. -/
theorem splitRank_def : splitRank N ν = ∑ j, ∑ i, (N + ν i j).toNat :=
  (rfl)

/-- The polynomial `splitPole a N` is monic. -/
theorem monic_splitPole : (splitPole a N).Monic :=
  monic_prod_X_sub_C_pow Finset.univ a fun _ ↦ N

/-- The polynomial `splitDivisor a N ν j` is monic. -/
theorem monic_splitDivisor (j : Fin n) : (splitDivisor a N ν j).Monic :=
  monic_prod_X_sub_C_pow Finset.univ a fun i ↦ (N + ν i j).toNat

/-- The degree of `splitDivisor a N ν j` is `∑ i, (N + ν i j)`, with summands truncated at zero. No
truncation occurs when `|ν i j| ≤ N`. -/
theorem natDegree_splitDivisor [Nontrivial R] (j : Fin n) :
    (splitDivisor a N ν j).natDegree = ∑ i, (N + ν i j).toNat :=
  natDegree_prod_X_sub_C_pow Finset.univ a fun i ↦ (N + ν i j).toNat

/-- The degree of `splitPole a N` is `N` times the number of points. -/
theorem natDegree_splitPole [Nontrivial R] :
    (splitPole a N).natDegree = Fintype.card ι * N := by
  rw [splitPole, natDegree_prod_X_sub_C_pow Finset.univ a fun _ ↦ N]
  simp

variable {N ν} in
/-- If the entries of the coweights are at most `N`, then `splitDivisor a N ν j` divides the square
of `splitPole a N`, so that it defines a submodule of the window. -/
theorem splitDivisor_dvd {j : Fin n} (hν : ∀ i, ν i j ≤ N) :
    splitDivisor a N ν j ∣ splitPole a N * splitPole a N := by
  rw [splitDivisor, splitPole, ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  rw [← pow_add]
  exact pow_dvd_pow _ (by have := hν i; omega)

variable {N ν} in
/-- If the entries of the coweights are at most `N`, then `splitRank N ν` is at most the rank of the
window. -/
theorem splitRank_le [Nontrivial R] (hν : ∀ i j, ν i j ≤ N) :
    splitRank N ν ≤ (splitPole a N * splitPole a N).natDegree * n := by
  refine (Finset.sum_le_card_nsmul _ _ (splitPole a N * splitPole a N).natDegree
    fun j _ ↦ ?_).trans_eq (by simp [mul_comm])
  rw [← natDegree_splitDivisor a]
  exact (monic_splitDivisor a N ν j).natDegree_le_of_dvd
    ((monic_splitPole a N).mul (monic_splitPole a N)).ne_zero (splitDivisor_dvd a fun i ↦ hν i j)

variable {R' : Type*} [CommRing R'] (f : R →+* R')

/-- The formation of `splitPole` commutes with ring homomorphisms. -/
@[simp]
theorem map_splitPole : (splitPole a N).map f = splitPole (f ∘ a) N := by
  simp [splitPole, Polynomial.map_prod]

/-- The formation of `splitDivisor` commutes with ring homomorphisms. -/
@[simp]
theorem map_splitDivisor (j : Fin n) :
    (splitDivisor a N ν j).map f = splitDivisor (f ∘ a) N ν j := by
  simp [splitDivisor, Polynomial.map_prod]

/-- The ring `R[X] ⧸ S²` with `S = splitPole a N`. The window of lattices with poles bounded by `S`
is its `n`-th power. -/
noncomputable abbrev SplitWindowRing : Type _ := AdjoinRoot (splitPole a N * splitPole a N)

instance : Module.Free R (SplitWindowRing a N) :=
  ((monic_splitPole a N).mul (monic_splitPole a N)).free_adjoinRoot

instance : Module.Finite R (SplitWindowRing a N) :=
  ((monic_splitPole a N).mul (monic_splitPole a N)).finite_adjoinRoot

instance (j : Fin n) : Module.Free R (AdjoinRoot (splitDivisor a N ν j)) :=
  (monic_splitDivisor a N ν j).free_adjoinRoot

instance (j : Fin n) : Module.Finite R (AdjoinRoot (splitDivisor a N ν j)) :=
  (monic_splitDivisor a N ν j).finite_adjoinRoot

end Data

section Point

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N)

include hν in
private theorem splitDivisor_dvd_of_abs_le (j : Fin n) :
    splitDivisor a N ν j ∣ splitPole a N * splitPole a N :=
  splitDivisor_dvd a fun i ↦ (le_abs_self _).trans (hν i j)

private theorem rankAtStalk_adjoinRoot_splitDivisor (j : Fin n) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (AdjoinRoot (splitDivisor a N ν j)) p = ∑ i, (N + ν i j).toNat := by
  have : Nontrivial R := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    (AdjoinRoot.powerBasis' (monic_splitDivisor a N ν j)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_splitDivisor]

/-- The ideal of `R[X] ⧸ S²` generated by `∏ i, (X - a i) ^ (N + ν i j)`, as a point of the
Grassmannian: the `j`-th summand of `splitWindowPoint`. -/
private noncomputable def splitWindowSummand (j : Fin n) :
    G(∑ i, (N + ν i j).toNat, SplitWindowRing a N; R) :=
  ofSurjective (AdjoinRoot.algHomOfDvd R _ _ (splitDivisor_dvd_of_abs_le a hν j)).toLinearMap
    (by rw [AlgHom.coe_toLinearMap]; exact AdjoinRoot.algHomOfDvd_surjective R _)
    (rankAtStalk_adjoinRoot_splitDivisor a j)

private theorem mk_mem_splitWindowSummand_iff (j : Fin n) (p : R[X]) :
    AdjoinRoot.mk _ p ∈ (splitWindowSummand a hν j).toSubmodule ↔ splitDivisor a N ν j ∣ p := by
  rw [splitWindowSummand, toSubmodule_ofSurjective, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
    AdjoinRoot.algHomOfDvd_mk, AdjoinRoot.mk_eq_zero]

/-- The point of the Grassmannian of the window `(R[X] ⧸ S²)ⁿ` given by the diagonal lattice of the
coweights `ν`: the submodule `⨁ j, (∏ i, (X - a i) ^ (N + ν i j))`. -/
noncomputable def splitWindowPoint :
    G(splitRank N ν, Fin n → SplitWindowRing a N; R) :=
  -- `splitRank N ν` is by definition the sum of the ranks of the summands
  Module.Grassmannian.pi (splitWindowSummand a hν)

/-- The classes of polynomials `x j` form a vector of `splitWindowPoint a hν` exactly when each
`x j` is a multiple of `∏ i, (X - a i) ^ (N + ν i j)`. -/
@[simp]
theorem mk_mem_splitWindowPoint_iff (x : Fin n → R[X]) :
    (fun j ↦ AdjoinRoot.mk _ (x j)) ∈ (splitWindowPoint a hν).toSubmodule ↔
      ∀ j, splitDivisor a N ν j ∣ x j := by
  have h : (splitWindowPoint a hν).toSubmodule =
      Submodule.pi Set.univ fun j ↦ (splitWindowSummand a hν j).toSubmodule := toSubmodule_pi _
  simp only [h, Submodule.mem_pi, Set.mem_univ, true_imp_iff, mk_mem_splitWindowSummand_iff]

/-- Every vector of the window lifts to a vector of polynomials. -/
private theorem exists_mk_eq (m : Fin n → SplitWindowRing a N) :
    ∃ x : Fin n → R[X], (fun j ↦ AdjoinRoot.mk _ (x j)) = m :=
  AdjoinRoot.mk_surjective.comp_left m

variable (N) in
/-- Multiplication by the class of a polynomial on the window. -/
private theorem mk_smul_mk (b : R[X]) (x : Fin n → R[X]) :
    (AdjoinRoot.mk (splitPole a N * splitPole a N) b • fun j ↦ AdjoinRoot.mk _ (x j)) =
      fun j ↦ AdjoinRoot.mk (splitPole a N * splitPole a N) (b * x j) :=
  funext fun _ ↦ (map_mul _ _ _).symm

/-- The submodule `splitWindowPoint a hν` is stable under `R[X]`. -/
theorem smul_mem_splitWindowPoint (b : SplitWindowRing a N) {m : Fin n → SplitWindowRing a N}
    (hm : m ∈ (splitWindowPoint a hν).toSubmodule) :
    b • m ∈ (splitWindowPoint a hν).toSubmodule := by
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective b
  obtain ⟨x, rfl⟩ := exists_mk_eq a m
  rw [mk_smul_mk, mk_mem_splitWindowPoint_iff]
  exact fun j ↦ ((mk_mem_splitWindowPoint_iff a hν x).1 hm j).mul_left b

end Point

section Closure

variable {R : Type u} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N)

attribute [local instance] Algebra.WeilRestriction.standardComodule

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
theorem isProjectiveOver_polynomialSchubertClosure :
    (Over.mk (polynomialSchubertClosureToSpec a hν)).left.IsProjectiveOver R :=
  Comodule.isProjectiveOver_grassmannianOrbitClosure _

/-- Over a domain, the polynomial Schubert closure is integral. -/
instance isIntegral_polynomialSchubertClosure [IsDomain R] :
    IsIntegral (polynomialSchubertClosure a hν) :=
  Algebra.WeilRestriction.isIntegral_grassmannianOrbitClosure _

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
  have hD (j) : splitDivisor a N ν j = D := Finset.prod_congr rfl fun i _ ↦ by rw [hc]
  let := GeneralLinear.standardComodule (SplitWindowRing a N) n
  refine Algebra.WeilRestriction.isIso_grassmannianOrbitClosureToSpec_of_mem_iff _ _
    (AdjoinRoot.mk _ D) fun m ↦ ⟨fun hm ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := exists_mk_eq a m
    choose y hy using fun j ↦ hD j ▸ (mk_mem_splitWindowPoint_iff a hν x).1 hm j
    exact ⟨fun j ↦ AdjoinRoot.mk _ (y j), (mk_smul_mk a N D y).trans (by simp only [← hy])⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨y, rfl⟩ := exists_mk_eq a m
    rw [mk_smul_mk, mk_mem_splitWindowPoint_iff]
    exact fun j ↦ hD j ▸ dvd_mul_right D (y j)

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
theorem polynomialSchubertClosureToChart_eq [Nontrivial R] :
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

section WindowBaseChange

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N) (R' : Type*) [CommRing R'] [Algebra R R']

private theorem map_splitPole_mul :
    (splitPole a N * splitPole a N).map (algebraMap R R') =
      splitPole (algebraMap R R' ∘ a) N * splitPole (algebraMap R R' ∘ a) N := by
  simp

variable (N) in
/-- The map `R[X] ⧸ S² → R'[X] ⧸ S²` induced by `R → R'`. -/
@[instance_reducible]
noncomputable def splitWindowAlgebra :
    Algebra (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N) :=
  AdjoinRoot.algebraOfMapEq (map_splitPole_mul a R')

attribute [local instance] splitWindowAlgebra

/-- The map `R[X] ⧸ S² → R'[X] ⧸ S²` sends the class of a polynomial to the class of its image. -/
@[simp]
theorem algebraMap_splitWindowRing_mk (x : R[X]) :
    algebraMap (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N)
      (AdjoinRoot.mk _ x) = AdjoinRoot.mk _ (x.map (algebraMap R R')) :=
  AdjoinRoot.algebraMap_mk_of_map_eq (map_splitPole_mul a R') x

/-- The map `R[X] ⧸ S² → R'[X] ⧸ S²` is `R`-linear. -/
theorem isScalarTower_splitWindowRing : IsScalarTower R (SplitWindowRing a N)
    (SplitWindowRing (algebraMap R R' ∘ a) N) :=
  AdjoinRoot.isScalarTower_of_map_eq (map_splitPole_mul a R')

attribute [local instance] isScalarTower_splitWindowRing

/-- The ring `R'[X] ⧸ S²` is the base change of `R[X] ⧸ S²` to `R'`. -/
theorem isPushout_splitWindowRing : Algebra.IsPushout R (SplitWindowRing a N) R'
    (SplitWindowRing (algebraMap R R' ∘ a) N) :=
  AdjoinRoot.isPushout_of_map_eq (map_splitPole_mul a R')

attribute [local instance] isPushout_splitWindowRing

/-- The image in the window over `R'` of the diagonal lattice of `ν` over `R` is contained in the
diagonal lattice of `ν` over `R'`. -/
theorem algebraMap_comp_mem_splitWindowPoint (m : Fin n → SplitWindowRing a N)
    (hm : m ∈ (splitWindowPoint a hν).toSubmodule) :
    algebraMap (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N) ∘ m ∈
      (splitWindowPoint (algebraMap R R' ∘ a) hν).toSubmodule := by
  obtain ⟨x, rfl⟩ := exists_mk_eq a m
  have h : algebraMap (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N) ∘
      (fun j ↦ AdjoinRoot.mk _ (x j)) =
        fun j ↦ AdjoinRoot.mk _ ((x j).map (algebraMap R R')) :=
    funext fun j ↦ algebraMap_splitWindowRing_mk a R' (x j)
  rw [h, mk_mem_splitWindowPoint_iff]
  rw [mk_mem_splitWindowPoint_iff] at hm
  exact fun j ↦ map_splitDivisor a N ν (algebraMap R R') j ▸ Polynomial.map_dvd _ (hm j)

end WindowBaseChange

section BaseChange

variable {R : Type u} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N) (R' : Type u) [CommRing R'] [Algebra R R']

attribute [local instance] splitWindowAlgebra isScalarTower_splitWindowRing
  isPushout_splitWindowRing Algebra.WeilRestriction.standardComodule

/-- For an `R`-algebra `R'`, the morphism from the polynomial Schubert closure of `ν` at the images
of the points `a` in `R'` to the polynomial Schubert closure of `ν` at the points `a`. -/
noncomputable def polynomialSchubertClosureBaseChange :
    polynomialSchubertClosure (algebraMap R R' ∘ a) hν ⟶ polynomialSchubertClosure a hν :=
  Comodule.grassmannianOrbitClosureMap _
    (Algebra.WeilRestriction.grassmannianOrbitMap_comp_grassmannianSchemeHom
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
