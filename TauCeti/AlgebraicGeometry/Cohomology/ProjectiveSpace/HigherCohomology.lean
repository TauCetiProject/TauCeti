/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.LaurentCech
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange.Coordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor.Composition
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Higher cohomology of the twisting sheaves on projective space

Let `M` be a free `R`-module with a basis `x₀, …, xₙ` indexed by a finite type `κ`, so that
`Proj (Sym M) = ℙⁿ_R` is projective space over an arbitrary commutative ring `R`. This file proves
that the twisting sheaves `𝒪(m)` have no cohomology in the intermediate degrees `0 < q < n`, for
every `m : ℤ`, and none at all in positive degrees when `m > -n - 1`. For `n ≥ 1` it shows that the
top cohomology `Hⁿ(ℙⁿ_R, 𝒪(m))` is isomorphic to the free `R`-module on the Laurent monomials `xᵉ`
of degree `m` all of whose exponents are negative. Together with the computation of `H⁰`
(`TauCeti.SymmetricAlgebra.free_cohomology_zero_twistingSheaf`) and the vanishing above degree `n`
(`Module.Basis.subsingleton_cohomology_proj_of_card_le`), this computes the groups
`Hᵠ(ℙⁿ_R, 𝒪(m))` in every degree, and shows that for `n ≥ 1` they are finitely generated
`R`-modules. The duality pairing of Hartshorne, Theorem III.5.1(d), is not treated here.

The proof computes Čech cohomology for the standard affine cover by the charts `D₊(xᵢ)`, following
the Stacks Project. On the chart `D₊(x_S)` of a nonempty set `S` of coordinates, with
`x_S = ∏_{i ∈ S} xᵢ`, the sections of `𝒪(m)` are the Laurent polynomials of degree `m` whose
monomials `xᵉ` have negative exponents `eᵢ < 0` only for `i ∈ S`: every section is a fraction
`r / x_Sᵏ`, and since the coordinates are nonzerodivisors two fractions agree exactly when they do
after cross-multiplication. These identifications are compatible with restriction, so the Čech
complex of `𝒪(m)` is the Čech complex of the presheaf `S ↦ {Laurent polynomials of degree m with
negative exponents only in S}` on the finite sets of coordinates.

The vanishing and top-degree calculation for this Laurent complex are proved in
`TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.LaurentCech`. Here Leray's theorem
identifies its cohomology with that of `𝒪(m)`, since every nonempty intersection of standard
charts is affine. The comparison respects scalar multiplication on chart sections.

## Main results

* `Module.Basis.subsingleton_cohomology_twistingSheaf_of_lt_card`:
  `Hᵠ(ℙⁿ_R, 𝒪(m)) = 0` for `0 < q < n` and every `m : ℤ`.
* `Module.Basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt`:
  `Hᵠ(ℙⁿ_R, 𝒪(m)) = 0` for every `q > 0` when `m > -n - 1`.
* `Module.Basis.cohomologyTopBasis`: for `n ≥ 1` and an ordering of the coordinates, the basis
  of `Hⁿ(ℙⁿ_R, 𝒪(m))` given by the Laurent monomials with all exponents negative.
* `Module.Basis.nonempty_linearEquiv_cohomology_top_twistingSheaf`: for `n ≥ 1`,
  `Hⁿ(ℙⁿ_R, 𝒪(m))` is isomorphic to the free `R`-module on `negativeExponents κ m`.
* `Module.Basis.free_cohomology_top_twistingSheaf`,
  `Module.Basis.finite_cohomology_top_twistingSheaf`: for `n ≥ 1`, `Hⁿ(ℙⁿ_R, 𝒪(m))` is a free
  finitely generated `R`-module.
* `Module.Basis.finrank_cohomology_top_twistingSheaf`: for `n ≥ 1` and `[Nontrivial R]`,
  `Hⁿ(ℙⁿ_R, 𝒪(m))` has rank `Nat.card (negativeExponents κ m)`.
* `Module.Basis.finite_cohomology_twistingSheaf`: for `n ≥ 1`, `Hᵠ(ℙⁿ_R, 𝒪(m))` is a finitely
  generated `R`-module for every `q` and `m`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.1(b) and (c).
* [Stacks, Lemma 30.8.1 (01XS)](https://stacks.math.columbia.edu/tag/01XS), whose proof
  decomposes the Čech complex of the standard cover by the multidegree of Laurent monomials.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open _root_.SymmetricAlgebra (ι equivMvPolynomial)

namespace TauCeti.SymmetricAlgebra

open LaurentCech

universe u

/-! ### Laurent exponents -/

section Exponents

variable {κ : Type*}

/-- The indicator exponent of `S`. -/
private def indicatorExponent (S : Finset κ) : κ →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

section Decidable

variable [DecidableEq κ]

private lemma indicatorExponent_apply (S : Finset κ) (i : κ) :
    indicatorExponent S i = if i ∈ S then 1 else 0 := by
  simp [indicatorExponent, Finsupp.single_apply]

/-- The Laurent exponent `d - k 1_S` of the monomial `xᵈ / (∏_{i ∈ S} xᵢ)ᵏ`. -/
private def shiftExponent (S : Finset κ) (k : ℕ) (d : κ →₀ ℕ) : κ → ℤ :=
  fun i ↦ d i - if i ∈ S then (k : ℤ) else 0

private lemma add_shiftExponent_nonneg (S : Finset κ) (k : ℕ) (d : κ →₀ ℕ) :
    ∀ i ∈ S, 0 ≤ shiftExponent S k d i + k := fun i hi ↦ by
  simp [shiftExponent, hi]

end Decidable

variable [Fintype κ]

private lemma nonneg_of_negSupport_subset {S : Finset κ} {e : κ → ℤ}
    (he : negSupport e ⊆ S) {i : κ} (hi : i ∉ S) : 0 ≤ e i :=
  not_lt.1 fun h ↦ hi (he (mem_negSupport.2 h))

/-- A nonnegative bound `j` satisfying `0 ≤ e i + j` for every coordinate `i`. -/
private def exponentBound (e : κ → ℤ) : ℕ := ∑ i, (-e i).toNat

private lemma le_exponentBound (e : κ → ℤ) (i : κ) : 0 ≤ e i + exponentBound e := by
  have : (-e i).toNat ≤ exponentBound e :=
    Finset.single_le_sum (f := fun i ↦ (-e i).toNat) (by simp) (Finset.mem_univ i)
  omega

variable [DecidableEq κ]

/-- The exponent of the numerator of the Laurent monomial `xᵉ` written over the denominator
`(∏_{i ∈ S} xᵢ)ʲ`. -/
private def numeratorExponent (e : κ → ℤ) (S : Finset κ) (j : ℕ) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (e i + if i ∈ S then (j : ℤ) else 0).toNat

private lemma coe_numeratorExponent {S : Finset κ} {e : κ → ℤ} (he : negSupport e ⊆ S)
    {j : ℕ} (hj : ∀ i ∈ S, 0 ≤ e i + j) (i : κ) :
    (numeratorExponent e S j i : ℤ) = e i + if i ∈ S then (j : ℤ) else 0 := by
  simp only [numeratorExponent, Finsupp.equivFunOnFinite_symm_apply_apply]
  refine Int.toNat_of_nonneg ?_
  split_ifs with hi
  · exact hj i hi
  · simpa using nonneg_of_negSupport_subset he hi

private lemma degree_numeratorExponent {m : ℤ} {S : Finset κ} {e : κ → ℤ}
    (he : e ∈ chartExponents m S) {j : ℕ} (hj : ∀ i ∈ S, 0 ≤ e i + j) :
    ((numeratorExponent e S j).degree : ℤ) = j * S.card + m := by
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  obtain ⟨hdegree, hsupp⟩ := mem_chartExponents.mp he
  simp_rw [coe_numeratorExponent hsupp hj, Finset.sum_add_distrib, hdegree, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma degree_numeratorExponent_eq_toNat {m : ℤ} {S : Finset κ} {e : κ → ℤ}
    (he : e ∈ chartExponents m S) {j : ℕ} (hj : ∀ i ∈ S, 0 ≤ e i + j) :
    (numeratorExponent e S j).degree = ((j : ℤ) * S.card + m).toNat := by
  have := degree_numeratorExponent he hj
  omega

private lemma shiftExponent_mem_chartExponents {m : ℤ} {S : Finset κ} {k : ℕ} {d : κ →₀ ℕ}
    (hd : (d.degree : ℤ) = (k * S.card : ℕ) + m) : shiftExponent S k d ∈ chartExponents m S := by
  refine mem_chartExponents.mpr ⟨?_, fun i hi ↦ ?_⟩
  · rw [Finsupp.degree_eq_sum, Nat.cast_sum] at hd
    simp only [shiftExponent, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hd]
    push_cast
    ring
  · by_contra hiS
    have := mem_negSupport.1 hi
    simp only [shiftExponent, hiS, ite_false, sub_zero] at this
    omega

private lemma numeratorExponent_shiftExponent (S : Finset κ) (k : ℕ) (d : κ →₀ ℕ) :
    numeratorExponent (shiftExponent S k d) S k = d := by
  ext i
  simp only [numeratorExponent, shiftExponent, Finsupp.equivFunOnFinite_symm_apply_apply]
  split_ifs <;> omega

end Exponents

/-! ### Monomials in the coordinates -/

section Monomials

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type u}
  (b : Module.Basis κ R M)

local notation "𝒜" => homogeneousSubmodule R M

/-- The product of the coordinates indexed by `S`. -/
private def coordProd (S : Finset κ) : _root_.SymmetricAlgebra R M := ∏ i ∈ S, ι R M (b i)

private lemma coordProd_mem (S : Finset κ) : coordProd b S ∈ 𝒜 S.card := by
  simpa [coordProd] using SetLike.prod_mem_graded 𝒜 (fun _ ↦ 1) (fun i ↦ ι R M (b i)) (F := S)
    fun i _ ↦ ι_mem_homogeneousSubmodule R M (b i)

private lemma coordProd_eq_symmetricAlgebra (S : Finset κ) :
    coordProd b S = b.symmetricAlgebra (indicatorExponent S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact (equivMvPolynomial b).injective (by simp [coordProd, indicatorExponent,
      b.equivMvPolynomial_symmetricAlgebra_apply])
  | insert a S ha ih =>
    rw [coordProd, Finset.prod_insert ha, ← coordProd, ih]
    simp only [indicatorExponent, Finset.sum_insert ha, b.symmetricAlgebra_add]
    congr 1
    rw [Module.Basis.symmetricAlgebra, Module.Basis.map_apply, MvPolynomial.coe_basisMonomials]
    exact (_root_.SymmetricAlgebra.equivMvPolynomial_symm_X b a).symm

private lemma basicOpen_coordProd (S : Finset κ) :
    Proj.basicOpen 𝒜 (coordProd b S) = S.inf fun i ↦ Proj.basicOpen 𝒜 (ι R M (b i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, coordProd, Finset.prod_empty]
    ext x
    simp only [Proj.basicOpen, ProjectiveSpectrum.basicOpen_one]
    trivial
  | insert a S ha ih =>
    rw [coordProd, Finset.prod_insert ha, ← coordProd, Proj.basicOpen_mul, ih, Finset.inf_insert]

end Monomials

/-! ### Laurent monomials as sections over the standard charts -/

section Chart

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
  {κ : Type u} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ R M) {m : ℤ}

local notation "𝒜" => homogeneousSubmodule R M

variable (m) in
/-- The section `c xᵉ` of `𝒪(m)` over the standard open `D₊(∏_{i ∈ S} xᵢ)`, for a Laurent
exponent `e` of degree `m` that is negative only in coordinates of `S`, written as the fraction
`c x^{e + j 1_S} / (∏_{i ∈ S} xᵢ)ʲ`. -/
private def chartSection (S : Finset κ) {e : κ → ℤ} (he : e ∈ chartExponents m S) (j : ℕ)
    (hj : ∀ i ∈ S, 0 ≤ e i + j) (c : R) :
    Γ(Proj.twistingSheaf 𝒜 m, Proj.basicOpen 𝒜 (coordProd b S)) :=
  Proj.twistingSheaf.const (i := j * S.card) (j := ((j : ℤ) * S.card + m).toNat)
    (by have := degree_numeratorExponent he hj; push_cast; omega)
    (c • b.symmetricAlgebra (numeratorExponent e S j)) (coordProd b S ^ j)
    (Submodule.smul_mem _ c
      (degree_numeratorExponent_eq_toNat he hj ▸ b.symmetricAlgebra_mem_homogeneousSubmodule _))
    (by simpa [mul_comm] using SetLike.pow_mem_graded j (coordProd_mem b S))
    _ (Proj.le_basicOpen_pow 𝒜 (coordProd b S) j)

/-- The two ways of writing the Laurent monomial `xᵉ` as a fraction with denominators the powers of
coordinate products agree after cross-multiplication. -/
private lemma coordProd_pow_mul_symmetricAlgebra {S S' : Finset κ} {e : κ → ℤ}
    (he : e ∈ chartExponents m S) (he' : e ∈ chartExponents m S') {j j' : ℕ}
    (hj : ∀ i ∈ S, 0 ≤ e i + j) (hj' : ∀ i ∈ S', 0 ≤ e i + j') (c : R) :
    coordProd b S' ^ j' * (c • b.symmetricAlgebra (numeratorExponent e S j)) =
      coordProd b S ^ j * (c • b.symmetricAlgebra (numeratorExponent e S' j')) := by
  rw [coordProd_eq_symmetricAlgebra, coordProd_eq_symmetricAlgebra, b.symmetricAlgebra_pow,
    b.symmetricAlgebra_pow, mul_smul_comm, mul_smul_comm, ← b.symmetricAlgebra_add,
    ← b.symmetricAlgebra_add]
  congr 2
  ext i
  refine Nat.cast_injective (R := ℤ) ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul, indicatorExponent_apply,
    coe_numeratorExponent (mem_chartExponents.mp he).2 hj,
    coe_numeratorExponent (mem_chartExponents.mp he').2 hj']
  split_ifs <;> push_cast <;> ring

/-- The restriction of the Laurent monomial `c xᵉ` from one standard open to a smaller one is
the same Laurent monomial, whatever denominators are used to write it. -/
private lemma res_chartSection {S S' : Finset κ}
    (h : Proj.basicOpen 𝒜 (coordProd b S') ≤ Proj.basicOpen 𝒜 (coordProd b S)) {e : κ → ℤ}
    (he : e ∈ chartExponents m S) (he' : e ∈ chartExponents m S') {j j' : ℕ}
    (hj : ∀ i ∈ S, 0 ≤ e i + j) (hj' : ∀ i ∈ S', 0 ≤ e i + j') (c : R) :
    (Proj.twistingSheaf 𝒜 m).presheaf.map (homOfLE h).op (chartSection b m S he j hj c) =
      chartSection b m S' he' j' hj' c := by
  rw [chartSection, Proj.twistingSheaf.res_const]
  exact Proj.twistingSheaf.const_ext (coordProd_pow_mul_symmetricAlgebra b he he' hj hj' c)

/-- The Laurent monomial `c xᵉ` does not depend on the power of the coordinate product used as
its denominator. -/
private lemma chartSection_congr {S : Finset κ} {e : κ → ℤ} (he : e ∈ chartExponents m S) {j j' : ℕ}
    (hj : ∀ i ∈ S, 0 ≤ e i + j) (hj' : ∀ i ∈ S, 0 ≤ e i + j') (c : R) :
    chartSection b m S he j hj c = chartSection b m S he j' hj' c :=
  Proj.twistingSheaf.const_ext (coordProd_pow_mul_symmetricAlgebra b he he hj hj' c)

variable (m) in
/-- The additive map `c ↦ c xᵉ` into the sections of `𝒪(m)` over `D₊(∏_{i ∈ S} xᵢ)`, which
vanishes unless `e` is a Laurent exponent of degree `m` negative only in coordinates of `S`. -/
private def chartSectionHom (S : Finset κ) (e : κ → ℤ) :
    R →+ Γ(Proj.twistingSheaf 𝒜 m, Proj.basicOpen 𝒜 (coordProd b S)) :=
  if he : e ∈ chartExponents m S then
    { toFun := chartSection b m S he (exponentBound e) fun i _ ↦ le_exponentBound e i
      map_zero' := Proj.twistingSheaf.ext fun x ↦ by simp [chartSection]
      map_add' c c' := by
        rw [chartSection, chartSection, chartSection, Proj.twistingSheaf.const_add]
        exact Proj.twistingSheaf.const_ext (by rw [add_smul]) }
  else 0

private lemma chartSectionHom_apply {S : Finset κ} {e : κ → ℤ} (he : e ∈ chartExponents m S) {j : ℕ}
    (hj : ∀ i ∈ S, 0 ≤ e i + j) (c : R) :
    chartSectionHom b m S e c = chartSection b m S he j hj c := by
  simp only [chartSectionHom, he, ↓reduceDIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact chartSection_congr b he _ hj c

variable (m) in
/-- The additive map from the Laurent polynomials of degree `m` whose monomials are negative only
in coordinates of `S` to the sections of `𝒪(m)` over `D₊(∏_{i ∈ S} xᵢ)`. -/
private def chartSectionsHom (S : Finset κ) :
    Finsupp.supported R R (chartExponents m S) →+
      Γ(Proj.twistingSheaf 𝒜 m, Proj.basicOpen 𝒜 (coordProd b S)) :=
  (Finsupp.liftAddHom (chartSectionHom b m S)).comp
    (Finsupp.supported R R (chartExponents m S)).subtype.toAddMonoidHom

private lemma chartSectionsHom_eq_sum {S : Finset κ}
    (f : Finsupp.supported R R (chartExponents m S)) :
    chartSectionsHom b m S f = ∑ e ∈ f.val.support, chartSectionHom b m S e (f.val e) :=
  Finsupp.liftAddHom_apply _ _

private lemma chartSectionsHom_eq_const {S : Finset κ}
    (f : Finsupp.supported R R (chartExponents m S))
    {j : ℕ} (hj : ∀ e ∈ f.val.support, ∀ i ∈ S, 0 ≤ e i + j) (hjm : 0 ≤ (j : ℤ) * S.card + m) :
    chartSectionsHom b m S f =
      Proj.twistingSheaf.const (i := j * S.card) (j := ((j : ℤ) * S.card + m).toNat)
        (by push_cast; omega)
        (∑ e ∈ f.val.support, f.val e • b.symmetricAlgebra (numeratorExponent e S j))
        (coordProd b S ^ j)
        (Submodule.sum_mem _ fun e he ↦ Submodule.smul_mem _ _
          (degree_numeratorExponent_eq_toNat ((Finsupp.mem_supported R f.val).1 f.property he)
            (hj e he) ▸ b.symmetricAlgebra_mem_homogeneousSubmodule _))
        (by simpa [mul_comm] using SetLike.pow_mem_graded j (coordProd_mem b S)) _
        (Proj.le_basicOpen_pow 𝒜 (coordProd b S) j) := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  rw [chartSectionsHom_eq_sum]
  refine (Proj.twistingSheaf.sum_apply _ _ x).trans <| (Finset.sum_congr rfl fun e he ↦ ?_).trans <|
    (Localization.mk_sum _ _ _).symm.trans (Proj.twistingSheaf.const_apply _ _ _ _ _ _ x).symm
  rw [chartSectionHom_apply b ((Finsupp.mem_supported R f.val).1 f.property he) (hj e he),
      chartSection]
  exact Proj.twistingSheaf.const_apply _ _ _ _ _ _ x

/-- On a nonempty chart, distinct Laurent monomials give linearly independent sections: the
coordinates are nonzerodivisors, so clearing denominators loses nothing. -/
private lemma chartSectionsHom_injective {S : Finset κ} (hS : S.Nonempty) :
    Function.Injective (chartSectionsHom b m S) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  have hcard : 0 < S.card := Finset.card_pos.2 hS
  set j := (∑ e ∈ f.val.support, exponentBound e) + m.natAbs
  have hj : ∀ e ∈ f.val.support, ∀ i ∈ S, 0 ≤ e i + j := fun e he i _ ↦ by
    have h1 := le_exponentBound e i
    have h2 : exponentBound e ≤ ∑ e ∈ f.val.support, exponentBound e :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he
    omega
  have hjm : 0 ≤ (j : ℤ) * S.card + m := by
    have h1 : (j : ℤ) ≤ j * S.card := by exact_mod_cast Nat.le_mul_of_pos_right j hcard
    omega
  rw [chartSectionsHom_eq_const b f hj hjm, Proj.twistingSheaf.const_eq_zero_iff
    (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hcard (coordProd_mem b S))] at hf
  obtain ⟨N, hN⟩ := hf
  -- clear the denominators: the numerators form a polynomial killed by a power of `∏_{i ∈ S} xᵢ`
  have hP := congrArg (equivMvPolynomial b) hN
  simp only [map_mul, map_pow, map_sum, map_smul, map_zero, coordProd_eq_symmetricAlgebra,
    b.equivMvPolynomial_symmetricAlgebra_apply, MvPolynomial.monomial_pow, one_pow, Finset.mul_sum,
    mul_smul_comm, MvPolynomial.monomial_mul_monomial, mul_one] at hP
  have hmem : ∀ e ∈ f.val.support, e ∈ chartExponents m S :=
    fun e he ↦ (Finsupp.mem_supported R f.val).1 f.property he
  refine Subtype.ext (Finsupp.ext fun e₀ ↦ ?_)
  by_cases he₀ : e₀ ∈ f.val.support
  · have hc := congrArg (fun q : MvPolynomial κ R ↦
      q.coeff (N • indicatorExponent S + numeratorExponent e₀ S j)) hP
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finset.sum_eq_single e₀] at hc
    · simpa [AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial] using hc
    · intro e he hne
      have hD : N • indicatorExponent S + numeratorExponent e S j ≠
          N • indicatorExponent S + numeratorExponent e₀ S j := fun h ↦ hne <| funext fun i ↦ by
        have := congrArg (fun d : κ →₀ ℕ ↦ (d i : ℤ)) (add_left_cancel h)
        rw [coe_numeratorExponent (mem_chartExponents.mp (hmem e he)).2 (hj e he),
          coe_numeratorExponent (mem_chartExponents.mp (hmem e₀ he₀)).2 (hj e₀ he₀)] at this
        omega
      simp [MvPolynomial.coeff_monomial, hD.symm]
    · exact fun h ↦ (h he₀).elim
  · simpa using he₀

/-- On a nonempty chart, every section of `𝒪(m)` is a Laurent polynomial. -/
private lemma chartSectionsHom_surjective {S : Finset κ} (hS : S.Nonempty) :
    Function.Surjective (chartSectionsHom b m S) := by
  intro s
  obtain ⟨k, J, hJ, r, hr, rfl⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen
    (coordProd_mem b S) (Finset.card_pos.2 hS) s
  set p := equivMvPolynomial b r with hpdef
  have hp : p.IsHomogeneous J :=
    (_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b J r).2 hr
  have hdeg (d : κ →₀ ℕ) (hd : d ∈ p.support) : (d.degree : ℤ) = (k * S.card : ℕ) + m := by
    rw [← hJ, Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (MvPolynomial.mem_support_iff.1 hd)
  -- the section `r / (∏_{i ∈ S} xᵢ)ᵏ` is the sum of the Laurent monomials `xᵈ / (∏_{i ∈ S} xᵢ)ᵏ`
  let f : (κ → ℤ) →₀ R := ∑ d ∈ p.support, Finsupp.single (shiftExponent S k d) (p.coeff d)
  have hf : f ∈ Finsupp.supported R R (chartExponents m S) :=
    Submodule.sum_mem _ fun d hd ↦
      Finsupp.single_mem_supported R _ (shiftExponent_mem_chartExponents (hdeg d hd))
  refine ⟨⟨f, hf⟩, ?_⟩
  have h : chartSectionsHom b m S ⟨f, hf⟩ =
      ∑ d ∈ p.support, chartSectionHom b m S (shiftExponent S k d) (p.coeff d) := by
    simp [chartSectionsHom, f, map_sum]
  have hr' : r = ∑ d ∈ p.support, p.coeff d • b.symmetricAlgebra d := by
    refine (equivMvPolynomial b).injective ?_
    rw [← hpdef]
    simp only [map_sum, map_smul, b.equivMvPolynomial_symmetricAlgebra_apply,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    exact MvPolynomial.as_sum p
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  rw [h]
  refine (Proj.twistingSheaf.sum_apply _ _ x).trans <| (Finset.sum_congr rfl fun d hd ↦ ?_).trans <|
    (Localization.mk_sum _ _ _).symm.trans <| (congrArg (Localization.mk · _) hr'.symm).trans
      (Proj.twistingSheaf.const_apply _ _ _ _ _ _ x).symm
  rw [chartSectionHom_apply b (shiftExponent_mem_chartExponents (hdeg d hd))
    (add_shiftExponent_nonneg S k d), chartSection]
  refine (Proj.twistingSheaf.const_apply _ _ _ _ _ _ x).trans ?_
  rw [numeratorExponent_shiftExponent]

variable (m) in
/-- The Laurent monomial `(r c) xᵉ` is the multiple of `c xᵉ` by the constant function `r`. -/
private lemma chartSectionHom_mul (S : Finset κ) (e : κ → ℤ) (r c : R) :
    chartSectionHom b m S e (r * c) =
      (Proj 𝒜).presheaf.map (Proj.basicOpen 𝒜 (coordProd b S)).leTop.op
        (Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) r) • chartSectionHom b m S e c := by
  by_cases he : e ∈ chartExponents m S
  · rw [chartSectionHom_apply b he (fun i _ ↦ le_exponentBound e i),
      chartSectionHom_apply b he (fun i _ ↦ le_exponentBound e i)]
    refine Proj.twistingSheaf.ext fun x ↦ Eq.trans ?_ (Proj.twistingSheaf.smul_apply _ _ x).symm
    -- restricting a global function keeps its values, and the constant `r` is the fraction `r / 1`
    change Localization.mk _ _ =
      ((Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) r).val ⟨x.val, trivial⟩).val *
        Localization.mk _ _
    refine Eq.trans ?_ (congrArg (· * _)
      (val_baseRingToGlobalSections_apply (M := M) r ⟨x.val, trivial⟩)).symm
    rw [Localization.mk_mul, one_mul, mul_smul, Algebra.smul_def]
  · simp [chartSectionHom, he]

variable (m) in
/-- Writing sections over a chart as Laurent polynomials is linear over the base ring. -/
private lemma chartSectionsHom_smul (S : Finset κ) (r : R)
    (f : Finsupp.supported R R (chartExponents m S)) :
    chartSectionsHom b m S (r • f) =
      (Proj 𝒜).presheaf.map (Proj.basicOpen 𝒜 (coordProd b S)).leTop.op
        (Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) r) • chartSectionsHom b m S f := by
  simp only [chartSectionsHom, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, Submodule.coe_smul,
    Finsupp.liftAddHom_apply]
  rw [Finsupp.sum_smul_index' fun e ↦ map_zero _, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun e _ ↦ chartSectionHom_mul b m S e r _

end Chart

/-! ### The standard affine cover -/

section ChartCover

open Limits OrderDual

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type u}
  (b : Module.Basis κ R M)

local notation "𝒜" => homogeneousSubmodule R M

/-- The standard opens `D₊(∏_{i ∈ S} xᵢ)`, as a functor on the finite sets of coordinates ordered
by reverse inclusion; the empty set goes to the whole space. -/
private def chartFunctor : (Finset κ)ᵒᵈ ⥤ (Proj 𝒜).Opens :=
  Monotone.functor (f := fun S ↦ Proj.basicOpen 𝒜 (coordProd b (ofDual S))) fun S S' h ↦ by
    simp only [basicOpen_coordProd]
    exact Finset.inf_mono h

/-- The standard affine open cover `{D₊(xᵢ)}_{i ∈ κ}` of `Proj (Sym M)`. -/
private abbrev chartCover (i : κ) : (Proj 𝒜).Opens := (chartFunctor b).obj (coordCover κ i)

private lemma chartFunctor_obj (S : (Finset κ)ᵒᵈ) :
    (chartFunctor b).obj S = Proj.basicOpen 𝒜 (coordProd b (ofDual S)) :=
  rfl

private lemma chartCover_apply (i : κ) : chartCover b i = Proj.basicOpen 𝒜 (ι R M (b i)) := by
  simp [chartCover, chartFunctor_obj, coordProd]

private lemma isAffineOpen_inf_chartCover (s : Finset κ) (hs : s.Nonempty) :
    IsAffineOpen (s.inf (chartCover b)) := by
  have : s.inf (chartCover b) = Proj.basicOpen 𝒜 (coordProd b s) := by
    rw [basicOpen_coordProd]
    exact Finset.inf_congr rfl fun i _ ↦ chartCover_apply b i
  rw [this]
  exact Proj.isAffineOpen_basicOpen 𝒜 _ (coordProd_mem b s) (Finset.card_pos.2 hs)

private lemma iSup_chartCover : ⨆ i, chartCover b i = ⊤ := by
  simp_rw [chartCover_apply]
  exact iSup_basicOpen_ι_eq_top R M b b.span_eq

open scoped Classical in
/-- The chart functor preserves products of the singleton coordinate sets. -/
private lemma isIso_piComparison_chartFunctor {n : ℕ} (a : Fin (n + 1) → κ) :
    IsIso (piComparison (chartFunctor b) fun j ↦ coordCover κ (a j)) := by
  apply (iso_of_both_ways _ (homOfLE ?_)).isIso_hom
  rw [chartFunctor_obj, basicOpen_coordProd, CompleteLattice.ofDual_finite_product_toDual_singleton]
  refine Finset.le_inf fun i hi ↦ ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
  exact (leOfHom (Pi.π _ j)).trans (chartCover_apply b (a j)).le

end ChartCover

/-! ### Comparison with the cohomology of the twisting sheaves -/

section Comparison

open Limits Opposite OrderDual TauCeti.CategoryTheory _root_.AlgebraicGeometry.Scheme.Modules

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type u}
  (b : Module.Basis κ R M) (m : ℤ)

local notation "𝒜" => homogeneousSubmodule R M

/-- The sections of `𝒪(m)` as a presheaf of abelian groups. -/
private abbrev sectionsPresheaf : (Proj 𝒜).Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj (Proj.twistingSheaf 𝒜 m)).obj

/-- Multiplication by the constant function `r` on `𝒪(m)`. -/
private abbrev twistingSheafSmul (r : R) : Proj.twistingSheaf 𝒜 m ⟶ Proj.twistingSheaf 𝒜 m :=
  (Proj.twistingSheaf 𝒜 m).globalSectionsSmul (baseRingToGlobalSections R (Proj 𝒜) r)

/-- Leray's isomorphism between Čech cohomology for the standard cover and cohomology of `𝒪(m)`. -/
private abbrev lerayIso (q : ℕ) :
    ((cechComplexFunctor (chartCover b)).obj (sectionsPresheaf (R := R) (M := M) m)).homology q ≅
      AddCommGrpCat.of (Cohomology (Proj.twistingSheaf 𝒜 m) q) :=
  homologyCechComplexIsoCohomology (chartCover b) (isAffineOpen_inf_chartCover b)
    (iSup_chartCover b) (Proj.twistingSheaf 𝒜 m) q

open scoped Classical in
/-- Reindexing the Čech complex from the open cover `chartCover b` to finite sets of
coordinates. -/
private abbrev cechCompIso :=
  cechComplexCompIso (chartFunctor b) (coordCover κ) (sectionsPresheaf (R := R) (M := M) m)
    fun _ ↦ isIso_piComparison_chartFunctor b

variable [Fintype κ] [DecidableEq κ]

/-- Laurent polynomials as sections of `𝒪(m)` over the standard opens. -/
private def laurentToSections :
    LaurentCech.presheaf (R := R) (κ := κ) m ⟶
      (chartFunctor b).op ⋙ sectionsPresheaf (R := R) (M := M) m where
  app S := AddCommGrpCat.ofHom (chartSectionsHom b m (ofDual S.unop))
  naturality S S' f := by
    ext g
    have hmem : ∀ e ∈ g.val.support, e ∈ chartExponents m (ofDual S.unop) :=
      fun e he ↦ (Finsupp.mem_supported R g.val).1 g.property he
    let φ := ((sectionsPresheaf (R := R) (M := M) m).map ((chartFunctor b).map f.unop).op).hom
    refine (chartSectionsHom_eq_sum b (S := ofDual S'.unop) ((presheaf m).map f g)).trans ?_
    rw [val_presheaf_map m f g]
    refine (Finset.sum_congr rfl fun e he ↦ ?_).trans <| (map_sum φ _ _).symm.trans
      (congrArg φ (chartSectionsHom_eq_sum b g).symm)
    have he' : e ∈ chartExponents m (ofDual S'.unop) :=
      chartExponents_mono (leOfHom f.unop) (hmem e he)
    rw [chartSectionHom_apply b (hmem e he) (fun i _ ↦ le_exponentBound e i),
      chartSectionHom_apply b he' (fun i _ ↦ le_exponentBound e i)]
    exact (res_chartSection b (leOfHom ((chartFunctor b).map f.unop)) (hmem e he) he' _ _ _).symm

private lemma isIso_laurentToSections_app {S : (Finset κ)ᵒᵈ} (hS : (ofDual S).Nonempty) :
    IsIso ((laurentToSections b m).app (op S)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨chartSectionsHom_injective b hS, chartSectionsHom_surjective b hS⟩

private lemma isIso_cechComplexFunctor_map_laurentToSections :
    IsIso ((cechComplexFunctor (coordCover κ)).map (laurentToSections b m)) := by
  have (n : ℕ) :
      IsIso (((cechComplexFunctor (coordCover κ)).map (laurentToSections b m)).f n) := by
    have (a : Fin (n + 1) → κ) :
        IsIso ((laurentToSections b m).app (op (∏ᶜ fun j ↦ coordCover κ (a j)))) :=
      isIso_laurentToSections_app b m
        ⟨a 0, Finset.singleton_subset_iff.1 (leOfHom (Pi.π (fun j ↦ coordCover κ (a j)) 0))⟩
    rw [cechComplexFunctor_map_f]
    exact Pi.map_isIso _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The cohomology of `𝒪(m)` is the Čech cohomology of the Laurent polynomials, by Leray's theorem
for the standard cover and the description of the sections over the charts. -/
private def cohomologyIsoHomologyLaurentCech (q : ℕ) :
    AddCommGrpCat.of (Cohomology (Proj.twistingSheaf 𝒜 m) q) ≅
      (LaurentCech.complex (R := R) (κ := κ) m).homology q :=
  haveI := isIso_cechComplexFunctor_map_laurentToSections b m
  (lerayIso b m q).symm ≪≫
    HomologicalComplex.homologyMapIso (cechCompIso b m) q ≪≫
    (HomologicalComplex.homologyMapIso
      (asIso ((cechComplexFunctor (coordCover κ)).map (laurentToSections b m))) q).symm

private lemma laurentSmul_comp_laurentToSections (r : R) :
    LaurentCech.smul m r ≫ laurentToSections b m = laurentToSections b m ≫
      Functor.whiskerLeft (chartFunctor b).op
        ((SheafOfModules.toSheaf _).map (twistingSheafSmul m r)).hom :=
  NatTrans.ext (funext fun S ↦ AddCommGrpCat.ext fun
      (f : Finsupp.supported R R (chartExponents m (ofDual S.unop))) ↦ by
    have hs : (LaurentCech.smul m r).app S f = r • f :=
      Subtype.ext (val_smul_app_apply m r S f)
    refine (congrArg (chartSectionsHom b m (ofDual S.unop)) hs).trans ?_
    refine (chartSectionsHom_smul b m (ofDual S.unop) r f).trans ?_
    -- the whiskered morphism of sheaves of abelian groups acts on sections over a chart as the
    -- underlying morphism of sheaves of modules
    change _ = (twistingSheafSmul m r).app _ (chartSectionsHom b m (ofDual S.unop) f)
    rw [globalSectionsSmul_app]
    rfl)

/-- The comparison of the cohomology of `𝒪(m)` with the Čech cohomology of the Laurent
polynomials is natural for compatible sheaf and Laurent morphisms. -/
private lemma cohomologyIsoHomologyLaurentCech_naturality {m' : ℤ}
    (φ : Proj.twistingSheaf 𝒜 m ⟶ Proj.twistingSheaf 𝒜 m')
    (ψ : LaurentCech.presheaf (R := R) (κ := κ) m ⟶ LaurentCech.presheaf m')
    (hcompat : ψ ≫ laurentToSections b m' = laurentToSections b m ≫
      Functor.whiskerLeft (chartFunctor b).op ((SheafOfModules.toSheaf _).map φ).hom)
    (q : ℕ) :
    AddCommGrpCat.ofHom (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        φ q).toAddMonoidHom ≫
        (cohomologyIsoHomologyLaurentCech b m' q).hom =
      (cohomologyIsoHomologyLaurentCech b m q).hom ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor (coordCover κ)).map ψ) q := by
  have := isIso_cechComplexFunctor_map_laurentToSections b m
  have := isIso_cechComplexFunctor_map_laurentToSections b m'
  have h₁ : AddCommGrpCat.ofHom (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        φ q).toAddMonoidHom ≫
      (lerayIso b m' q).inv = (lerayIso b m q).inv ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor (chartCover b)).map
          ((SheafOfModules.toSheaf _).map φ).hom) q := by
    have hφ : AddCommGrpCat.ofHom (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        φ q).toAddMonoidHom =
        (cohomologyFunctor (Proj 𝒜) q).map φ :=
      AddCommGrpCat.ext fun x ↦ Scheme.Modules.cohomologyMapBaseLinear_apply R _ _ q x
    rw [hφ]
    refine (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 ?_).trans (Category.assoc _ _ _).symm)
    exact (Scheme.Modules.homologyMap_comp_homologyCechComplexIsoCohomology_hom (chartCover b)
      (isAffineOpen_inf_chartCover b) (iSup_chartCover b) φ q).symm
  have h₂ : HomologicalComplex.homologyMap ((cechComplexFunctor (chartCover b)).map
        ((SheafOfModules.toSheaf _).map φ).hom) q ≫
        HomologicalComplex.homologyMap (cechCompIso b m').hom q =
      HomologicalComplex.homologyMap (cechCompIso b m).hom q ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor (coordCover κ)).map
          (Functor.whiskerLeft (chartFunctor b).op
            ((SheafOfModules.toSheaf _).map φ).hom)) q := by
    rw [← HomologicalComplex.homologyMap_comp, cechComplexFunctor_map_comp_cechComplexCompIso_hom,
      HomologicalComplex.homologyMap_comp]
  have h₃ : HomologicalComplex.homologyMap ((cechComplexFunctor (coordCover κ)).map
        (Functor.whiskerLeft (chartFunctor b).op
          ((SheafOfModules.toSheaf _).map φ).hom)) q ≫
        (HomologicalComplex.homologyMapIso
          (asIso ((cechComplexFunctor (coordCover κ)).map (laurentToSections b m'))) q).inv =
      (HomologicalComplex.homologyMapIso
          (asIso ((cechComplexFunctor (coordCover κ)).map (laurentToSections b m))) q).inv ≫
        HomologicalComplex.homologyMap
          ((cechComplexFunctor (coordCover κ)).map ψ) q := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, HomologicalComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMapIso_hom, asIso_hom, asIso_hom,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp, hcompat]
  simp only [cohomologyIsoHomologyLaurentCech, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_hom, Category.assoc]
  -- the cohomology groups appear both as objects `AddCommGrpCat.of (Cohomology _ q)` and as values
  -- of the cohomology functor, so the composites only match up to unfolding
  erw [← Category.assoc _ (lerayIso b m' q).inv, h₁, Category.assoc,
    ← Category.assoc (HomologicalComplex.homologyMap _ q), h₂, Category.assoc, h₃]

/-- The comparison of the cohomology of `𝒪(m)` with the Čech cohomology of the Laurent polynomials
is linear over the base ring. -/
private lemma cohomologyIsoHomologyLaurentCech_hom_smul (q : ℕ) (r : R)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) q) :
    (cohomologyIsoHomologyLaurentCech b m q).hom (r • x) =
      HomologicalComplex.homologyMap
        ((cechComplexFunctor (coordCover κ)).map (LaurentCech.smul m r)) q
          ((cohomologyIsoHomologyLaurentCech b m q).hom x) := by
  have h := ConcreteCategory.congr_hom
    (cohomologyIsoHomologyLaurentCech_naturality b m (twistingSheafSmul m r)
      (LaurentCech.smul m r) (laurentSmul_comp_laurentToSections b m r) q) x
  -- Expose the cohomology map inside the underlying morphism of abelian groups.
  change (cohomologyIsoHomologyLaurentCech b m q).hom
    (cohomologyMapBaseLinear R (Proj 𝒜) (twistingSheafSmul m r) q x) = _ at h
  simpa only [ConcreteCategory.comp_apply, cohomologyMapBaseLinear_apply, ← cohomology_smul,
    ← base_smul_cohomology] using h

/-- The top cohomology of `𝒪(m)` as an `R`-module, for an index type in the universe of the
ring. -/
private def cohomologyTopLinearEquivAux {n : ℕ} (e : κ ≃ Fin (n + 2)) :
    Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[R] (negativeExponents κ m →₀ R) :=
  { (cohomologyIsoHomologyLaurentCech b m (n + 1) ≪≫
      topHomologyIso m e).addCommGroupIsoToAddEquiv with
    map_smul' := fun r x ↦ by
      -- the inherited `toFun` field must be identified with the forward map of the composite
      -- isomorphism before applying its scalar-compatibility lemmas
      change (topHomologyIso m e).hom ((cohomologyIsoHomologyLaurentCech b m (n + 1)).hom (r • x)) =
        r • (topHomologyIso m e).hom ((cohomologyIsoHomologyLaurentCech b m (n + 1)).hom x)
      rw [cohomologyIsoHomologyLaurentCech_hom_smul, topHomologyIso_hom_smul] }

end Comparison

section ScalarExtension

open TauCeti.GradedAlgebra HomogeneousIdeal Opposite OrderDual TopologicalSpace
open Limits TauCeti.CategoryTheory
open _root_.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S] {κ : Type u}
  (b : Module.Basis κ R M)

local notation "𝒜" => homogeneousSubmodule R M
local notation "ℬ" => homogeneousSubmodule S (S ⊗[R] M)

private abbrev extendCoefficients : 𝒜 →+*ᵍ ℬ :=
  scalarTensorGradedAlgHom.toGradedRingHom.comp (baseChangeMap S 𝒜)

private lemma irrelevant_le_map_extendCoefficients :
    ℬ₊ ≤ 𝒜₊.map (extendCoefficients S (M := M)) :=
  irrelevant_le_map_comp (irrelevant_le_map_baseChangeMap S 𝒜)
    (irrelevant_le_map_of_surjective _ scalarTensorGradedAlgHom_rightInverse.surjective)

private lemma extendCoefficients_coordProd (T : Finset κ) :
    extendCoefficients S (coordProd b T) = coordProd (b.baseChange S) T := by
  simp only [coordProd, map_prod, Proj.scalarTensorGradedAlgHom_comp_baseChangeMap_ι,
    Module.Basis.baseChange_apply]

private lemma extendCoefficients_smul_basisMonomial (c : R) (d : κ →₀ ℕ) :
    extendCoefficients S (c • b.symmetricAlgebra d) =
      (algebraMap R S c) • (b.baseChange S).symmetricAlgebra d := by
  rw [Algebra.smul_def, map_mul, Proj.scalarTensorGradedAlgHom_comp_baseChangeMap_algebraMap,
    Proj.scalarTensorGradedAlgHom_comp_baseChangeMap_basisMonomial, ← Algebra.smul_def]

private lemma basicOpen_coordProd_le_preimage (T : Finset κ) :
    Proj.basicOpen ℬ (coordProd (b.baseChange S) T) ≤
      Proj.map (extendCoefficients S) (irrelevant_le_map_extendCoefficients S) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (coordProd b T) := by
  rw [Proj.map_preimage_basicOpen, extendCoefficients_coordProd]

private abbrev projectiveCoefficientMap : Proj ℬ ⟶ Proj 𝒜 :=
  Proj.map (extendCoefficients S) (irrelevant_le_map_extendCoefficients S)

open scoped Classical in
private lemma isIso_piComparison_charts_preimage (n : ℕ) (a : Fin (n + 1) → κ) :
    IsIso (piComparison
      (chartFunctor b ⋙ Opens.map (projectiveCoefficientMap (R := R) (M := M) S).base)
      fun j ↦ coordCover κ (a j)) := by
  classical
  let u := Opens.map (projectiveCoefficientMap (R := R) (M := M) S).base
  have := isIso_piComparison_chartFunctor b a
  have : IsIso (piComparison u fun j ↦ chartCover b (a j)) := inferInstance
  exact (iso_of_both_ways _
    (inv (piComparison u fun j ↦ chartCover b (a j)) ≫
      u.map (inv (piComparison (chartFunctor b) fun j ↦ coordCover κ (a j))))).isIso_hom

variable [Fintype κ] [DecidableEq κ]

/-- Pullback of a Laurent monomial acts on its scalar coefficient. -/
private lemma comap_chartSection {m : ℤ} (T : Finset κ) {e : κ → ℤ}
    (he : e ∈ chartExponents m T) (j : ℕ) (hj : ∀ i ∈ T, 0 ≤ e i + j) (c : R) :
    Proj.twistingSheaf.comap (extendCoefficients S) (irrelevant_le_map_extendCoefficients S)
        (basicOpen_coordProd_le_preimage S b T) (chartSection b m T he j hj c) =
      chartSection (b.baseChange S) m T he j hj (algebraMap R S c) := by
  rw [chartSection]
  erw [Proj.twistingSheaf.comap_const]
  rw [chartSection]
  apply Proj.twistingSheaf.const_ext
  rw [map_pow, extendCoefficients_coordProd, extendCoefficients_smul_basisMonomial]

private lemma comap_chartSectionHom (m : ℤ) (T : Finset κ) (e : κ → ℤ) (c : R) :
    Proj.twistingSheaf.comap (extendCoefficients S) (irrelevant_le_map_extendCoefficients S)
        (basicOpen_coordProd_le_preimage S b T) (chartSectionHom b m T e c) =
      chartSectionHom (b.baseChange S) m T e (algebraMap R S c) := by
  by_cases he : e ∈ chartExponents m T
  · rw [chartSectionHom_apply b he (fun i _ ↦ le_exponentBound e i),
      chartSectionHom_apply (b.baseChange S) he (fun i _ ↦ le_exponentBound e i)]
    exact comap_chartSection S b T he _ _ c
  · simp only [chartSectionHom, dite_eq_right he, AddMonoidHom.zero_apply, map_zero]

/-- The Laurent polynomial describing a pulled-back chart section is obtained by extending
its scalar coefficients. -/
private lemma comap_chartSectionsHom (m : ℤ) (T : Finset κ)
    (g : Finsupp.supported R R (chartExponents m T)) :
    Proj.twistingSheaf.comap (extendCoefficients S) (irrelevant_le_map_extendCoefficients S)
        (basicOpen_coordProd_le_preimage S b T) (chartSectionsHom b m T g) =
      chartSectionsHom (b.baseChange S) m T
        ((mapCoefficientsPresheaf m (algebraMap R S).toAddMonoidHom).app (op (toDual T)) g) := by
  let gS : Finsupp.supported S S (chartExponents m T) :=
    (mapCoefficientsPresheaf m (algebraMap R S).toAddMonoidHom).app (op (toDual T)) g
  -- Use the supported finitely supported function underlying the target chart component.
  change _ = chartSectionsHom (b.baseChange S) m T gS
  rw [chartSectionsHom_eq_sum, map_sum, chartSectionsHom_eq_sum (b.baseChange S) gS]
  have hg : gS.val = Finsupp.mapRange (algebraMap R S) (map_zero _) g.val :=
    val_mapCoefficientsPresheaf_app m (algebraMap R S).toAddMonoidHom (op (toDual T)) g
  rw [hg]
  -- Express the sum over the support as a Finsupp sum to change its coefficients.
  change _ = (Finsupp.mapRange (algebraMap R S) (map_zero _) g.val).sum _
  rw [Finsupp.sum_mapRange_index (fun e ↦ (chartSectionHom (b.baseChange S) m T e).map_zero)]
  exact Finset.sum_congr rfl fun e _ ↦ comap_chartSectionHom S b m T e _

/-- The inclusion of the scalar-extended chart into the preimage of the original chart. -/
private def chartExtension :
    chartFunctor (b.baseChange S) ⟶ chartFunctor b ⋙ Opens.map (projectiveCoefficientMap S).base
    where
  app T := homOfLE (basicOpen_coordProd_le_preimage S b (ofDual T))
  naturality _ _ _ := Subsingleton.elim _ _

private abbrev twistingSheafCoefficientMap (m : ℤ) :
    Proj.twistingSheaf 𝒜 m ⟶
      (AlgebraicGeometry.Scheme.Modules.pushforward (projectiveCoefficientMap S)).obj
        (Proj.twistingSheaf ℬ m) :=
  Proj.twistingSheafMap (extendCoefficients S) (irrelevant_le_map_extendCoefficients S) m

private def chartSectionsPullback (m : ℤ) :
    (chartFunctor b).op ⋙ sectionsPresheaf (R := R) (M := M) m ⟶
      (chartFunctor (b.baseChange S)).op ⋙ sectionsPresheaf (R := S) (M := S ⊗[R] M) m :=
  Functor.whiskerLeft (chartFunctor b).op
    ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map (twistingSheafCoefficientMap S m)).hom ≫
  Functor.whiskerRight (NatTrans.op (chartExtension S b))
    (sectionsPresheaf (R := S) (M := S ⊗[R] M) m)

private lemma laurentToSections_mapCoefficients (m : ℤ) :
    mapCoefficientsPresheaf m (algebraMap R S).toAddMonoidHom ≫
        laurentToSections (b.baseChange S) m =
      laurentToSections b m ≫ chartSectionsPullback S b m := by
  refine NatTrans.ext (funext fun T ↦ AddCommGrpCat.ext fun g ↦ ?_)
  let W := ofDual T.unop
  simp only [NatTrans.comp_app, laurentToSections, chartSectionsPullback]
  let i := (chartExtension S b).app T.unop
  let s := chartSectionsHom b m W g
  have hs := ConcreteCategory.congr_hom
    (Proj.twistingSheafMap_app (n := m) (extendCoefficients S)
      (irrelevant_le_map_extendCoefficients S) (Proj.basicOpen 𝒜 (coordProd b W))) s
  have hc := (Proj.twistingSheaf.res_comap (extendCoefficients S)
    (irrelevant_le_map_extendCoefficients S) Set.Subset.rfl i s).trans
      (comap_chartSectionsHom S b m W g)
  exact ((congrArg ((Proj.twistingSheaf ℬ m).presheaf.map i.op) hs).trans hc).symm

private abbrev chartExtensionRefinement :
    FormalCoproduct.mk _ (chartCover (b.baseChange S)) ⟶
      FormalCoproduct.mk _ (fun i ↦ (projectiveCoefficientMap S) ⁻¹ᵁ chartCover b i) :=
  ⟨id, fun i ↦ (chartExtension S b).app (coordCover κ i)⟩

private def cechTwistingSheafPullback (m : ℤ) :
    (cechComplexFunctor (chartCover b)).obj (sectionsPresheaf (R := R) (M := M) m) ⟶
      (cechComplexFunctor (chartCover (b.baseChange S))).obj
        (sectionsPresheaf (R := S) (M := S ⊗[R] M) m) :=
  (cechComplexFunctor (chartCover b)).map
    ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map (twistingSheafCoefficientMap S m)).hom ≫
  (cechComplexCompIso (Opens.map (projectiveCoefficientMap (R := R) (M := M) S).base) (chartCover b)
    (sectionsPresheaf (R := S) (M := S ⊗[R] M) m) fun _ _ ↦ inferInstance).inv ≫
  cechComplexMap (sectionsPresheaf (R := S) (M := S ⊗[R] M) m)
    (chartExtensionRefinement S b)

private lemma cechTwistingSheafPullback_laurentToSections (m : ℤ) :
    mapCoefficients m (algebraMap R S).toAddMonoidHom ≫
        (cechComplexFunctor (coordCover κ)).map (laurentToSections (b.baseChange S) m) ≫
        (cechCompIso (b.baseChange S) m).inv =
      (cechComplexFunctor (coordCover κ)).map (laurentToSections b m) ≫
        (cechCompIso b m).inv ≫ cechTwistingSheafPullback S b m := by
  let G := chartFunctor b
  let H := Opens.map (projectiveCoefficientMap (R := R) (M := M) S).base
  let P := sectionsPresheaf (R := S) (M := S ⊗[R] M) m
  let α := ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map
    (twistingSheafCoefficientMap S m)).hom
  let hH (n : ℕ) (a : Fin (n + 1) → κ) :
      IsIso (piComparison H fun j ↦ chartCover b (a j)) := inferInstance
  have hcomp := cechComplexCompIso_comp_hom G H (coordCover κ) P
    (fun _ a ↦ isIso_piComparison_chartFunctor b a) hH (isIso_piComparison_charts_preimage S b)
  have href := cechComplexMap_comp_cechComplexCompIso_hom_of_natTrans
    (chartExtension S b) (coordCover κ) P
    (fun _ a ↦ isIso_piComparison_chartFunctor (b.baseChange S) a)
    (isIso_piComparison_charts_preimage S b)
  have hnat := cechComplexFunctor_map_comp_cechComplexCompIso_hom G (coordCover κ)
    _ (fun _ a ↦ isIso_piComparison_chartFunctor b a) α
  have hlau := congrArg (fun f ↦ (cechComplexFunctor (coordCover κ)).map f)
    (laurentToSections_mapCoefficients S b m)
  simp only [chartSectionsPullback] at hlau
  erw [Functor.map_comp, Functor.map_comp,
    (cechComplexFunctor (coordCover κ)).map_comp (Functor.whiskerLeft G.op α)
      (Functor.whiskerRight (NatTrans.op (chartExtension S b)) P)] at hlau
  apply (cancel_mono (cechCompIso (b.baseChange S) m).hom).mp
  simp only [cechTwistingSheafPullback]
  erw [Category.assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [Category.assoc (cechComplexCompIso H (chartCover b) P hH).inv
    (cechComplexMap P (chartExtensionRefinement S b))]
  erw [href, hcomp]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc (cechComplexCompIso H (chartCover b) P hH)]
  erw [reassoc_of% hnat]
  erw [Iso.inv_hom_id_assoc (cechCompIso b m)]
  rw [mapCoefficients_def]
  exact hlau

omit [Fintype κ] [DecidableEq κ] in
private lemma isAffineHom_projectiveCoefficientMap :
    IsAffineHom (projectiveCoefficientMap (R := R) (M := M) S) := by
  have h : (Proj.symmetricAlgebraScalarTensorIso R S M).hom ≫
      Proj.baseChangeProjection 𝒜 S = projectiveCoefficientMap S :=
    Proj.symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection R S M
  rw [← h]
  infer_instance

omit [Fintype κ] [DecidableEq κ] in
private lemma cohomologyPullback_twistingSheaf_eq_cech (m : ℤ) (n : ℕ)
    (x : ((cechComplexFunctor (chartCover b)).obj
      (sectionsPresheaf (R := R) (M := M) m)).homology n) :
    cohomologyMap (Proj.pullbackTwistingSheafMap (extendCoefficients S)
        (irrelevant_le_map_extendCoefficients S) m) n
      ((projectiveCoefficientMap S).cohomologyPullback (Proj.twistingSheaf 𝒜 m) n
        ((lerayIso b m n).hom x)) =
    (lerayIso (b.baseChange S) m n).hom
      (HomologicalComplex.homologyMap (cechTwistingSheafPullback S b m) n x) := by
  let g := projectiveCoefficientMap (R := R) (M := M) S
  let _ : IsAffineHom g := isAffineHom_projectiveCoefficientMap S
  let U := chartCover (b.baseChange S)
  let V := fun i ↦ g ⁻¹ᵁ chartCover b i
  let N := Proj.twistingSheaf ℬ m
  let F := (toSheaf (Proj ℬ)).obj N
  let hV := g.isAffineOpen_finset_inf_preimage (isAffineOpen_inf_chartCover b)
  let hcov := g.iSup_preimage_eq_top (iSup_chartCover b)
  have hFU (s : Finset κ) (hs : s.Nonempty) (k : ℕ) : Subsingleton (F.H' (k + 1) (s.inf U)) :=
    subsingleton_cohomologyOn_succ_of_isAffineOpen N (isAffineOpen_inf_chartCover _ s hs) k
  have hFV (s : Finset κ) (hs : s.Nonempty) (k : ℕ) : Subsingleton (F.H' (k + 1) (s.inf V)) :=
    subsingleton_cohomologyOn_succ_of_isAffineOpen N (hV s hs) k
  have href :
      HomologicalComplex.homologyMap
          (cechComplexMap F.obj (chartExtensionRefinement S b)) n ≫
        (lerayIso (b.baseChange S) m n).hom =
      (homologyCechComplexIsoCohomology V hV hcov N n).hom := by
    have hu := homologyCechComplexIsoCohomology_def U
      (isAffineOpen_inf_chartCover (b.baseChange S)) (iSup_chartCover (b.baseChange S)) N hFU n
    have hv := homologyCechComplexIsoCohomology_def V hV hcov N hFV n
    have hr := TauCeti.Topology.homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom
      U (iSup_chartCover (b.baseChange S)) V hcov F hFU hFV (chartExtensionRefinement S b) n
    exact (congrArg (fun e ↦ _ ≫ e.hom) hu).trans (hr.trans (congrArg Iso.hom hv).symm)
  have h := g.cohomologyMap_cohomologyPullback_homologyCechComplexIsoCohomology_hom
    (chartCover b) (isAffineOpen_inf_chartCover b) (iSup_chartCover b)
    (twistingSheafCoefficientMap S m) n x
  let e := (pullbackPushforwardAdjunction g).homEquiv (Proj.twistingSheaf 𝒜 m) N
  have he : e.symm (twistingSheafCoefficientMap S m) =
      Proj.pullbackTwistingSheafMap (extendCoefficients S)
        (irrelevant_le_map_extendCoefficients S) m := by
    apply e.injective
    refine (e.apply_symm_apply _).trans ?_
    exact (((pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).trans
      (Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap (extendCoefficients S)
        (irrelevant_le_map_extendCoefficients S) m)).symm
  erw [he] at h
  let α := (cechComplexFunctor (chartCover b)).map
    ((toSheaf (Proj 𝒜)).map (twistingSheafCoefficientMap S m)).hom
  let β := (cechComplexCompIso (Opens.map g.base) (chartCover b) F.obj
    fun _ _ ↦ inferInstance).inv
  let ρ := cechComplexMap F.obj (chartExtensionRefinement S b)
  have hchain : cechTwistingSheafPullback S b m = (α ≫ β) ≫ ρ :=
    (Category.assoc α β ρ).symm
  have hhom := (congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hchain).trans
    (HomologicalComplex.homologyMap_comp (α ≫ β) ρ n)
  refine h.trans ?_
  have hpoint := ConcreteCategory.congr_hom href (HomologicalComplex.homologyMap (α ≫ β) n x)
  have hpoint' := ConcreteCategory.congr_hom hhom x
  erw [AddCommGrpCat.comp_apply] at hpoint hpoint'
  exact hpoint.symm.trans (congrArg (fun y ↦ (lerayIso (b.baseChange S) m n).hom y) hpoint'.symm)

private lemma cohomologyIsoHomologyLaurentCech_inv_eq (m : ℤ) (n : ℕ) :
    (cohomologyIsoHomologyLaurentCech b m n).inv =
      HomologicalComplex.homologyMap
        ((cechComplexFunctor (coordCover κ)).map (laurentToSections b m) ≫
          (cechCompIso b m).inv) n ≫ (lerayIso b m n).hom := by
  have := isIso_cechComplexFunctor_map_laurentToSections b m
  simp only [cohomologyIsoHomologyLaurentCech, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_inv, HomologicalComplex.homologyMapIso_hom, asIso_hom,
    HomologicalComplex.homologyMap_comp, Category.assoc]

private lemma cohomologyPullback_twistingSheaf_eq_laurent (m : ℤ) (n : ℕ)
    (x : (complex (κ := κ) (R := R) m).homology n) :
    cohomologyMap (Proj.pullbackTwistingSheafMap (extendCoefficients S)
        (irrelevant_le_map_extendCoefficients S) m) n
      ((projectiveCoefficientMap S).cohomologyPullback (Proj.twistingSheaf 𝒜 m) n
        ((cohomologyIsoHomologyLaurentCech b m n).inv x)) =
      (cohomologyIsoHomologyLaurentCech (b.baseChange S) m n).inv
        (HomologicalComplex.homologyMap
          (mapCoefficients m (algebraMap R S).toAddMonoidHom) n x) := by
  let sourceMap := (cechComplexFunctor (coordCover κ)).map (laurentToSections b m) ≫
    (cechCompIso b m).inv
  let targetMap := (cechComplexFunctor (coordCover κ)).map (laurentToSections (b.baseChange S) m) ≫
    (cechCompIso (b.baseChange S) m).inv
  let γ := cechTwistingSheafPullback S b m
  let μ := mapCoefficients m (κ := κ) (algebraMap R S).toAddMonoidHom
  have hC : sourceMap ≫ γ = μ ≫ targetMap :=
    (Category.assoc _ _ _).trans (cechTwistingSheafPullback_laurentToSections S b m).symm
  have hH := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hC
  erw [HomologicalComplex.homologyMap_comp sourceMap γ n,
    HomologicalComplex.homologyMap_comp μ targetMap n] at hH
  have hh := ConcreteCategory.congr_hom hH x
  erw [AddCommGrpCat.comp_apply (HomologicalComplex.homologyMap sourceMap n)
      (HomologicalComplex.homologyMap γ n),
    AddCommGrpCat.comp_apply (HomologicalComplex.homologyMap μ n)
      (HomologicalComplex.homologyMap targetMap n)] at hh
  have hR := ConcreteCategory.congr_hom (cohomologyIsoHomologyLaurentCech_inv_eq b m n) x
  have hS := ConcreteCategory.congr_hom
    (cohomologyIsoHomologyLaurentCech_inv_eq (b.baseChange S) m n)
    (HomologicalComplex.homologyMap μ n x)
  erw [AddCommGrpCat.comp_apply (HomologicalComplex.homologyMap sourceMap n)
    (lerayIso b m n).hom] at hR
  erw [AddCommGrpCat.comp_apply (HomologicalComplex.homologyMap targetMap n)
    (lerayIso (b.baseChange S) m n).hom] at hS
  refine (congrArg (fun z : Cohomology (Proj.twistingSheaf 𝒜 m) n ↦
    cohomologyMap (Proj.pullbackTwistingSheafMap (extendCoefficients S)
      (irrelevant_le_map_extendCoefficients S) m) n
      ((projectiveCoefficientMap S).cohomologyPullback (Proj.twistingSheaf 𝒜 m) n z)) hR).trans ?_
  exact (cohomologyPullback_twistingSheaf_eq_cech S b m n
    (HomologicalComplex.homologyMap sourceMap n x)).trans
      ((congrArg (lerayIso (b.baseChange S) m n).hom hh).trans hS.symm)

private lemma cohomologyTopLinearEquivAux_pullback (m : ℤ) {n : ℕ} (e : κ ≃ Fin (n + 2))
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :
    cohomologyTopLinearEquivAux (b.baseChange S) m e
      (cohomologyMap (Proj.pullbackTwistingSheafMap (extendCoefficients S)
          (irrelevant_le_map_extendCoefficients S) m) (n + 1)
        ((projectiveCoefficientMap S).cohomologyPullback (Proj.twistingSheaf 𝒜 m) (n + 1) x)) =
    Finsupp.mapRange (algebraMap R S) (map_zero _) (cohomologyTopLinearEquivAux b m e x) := by
  let eR := cohomologyIsoHomologyLaurentCech b m (n + 1)
  let eS := cohomologyIsoHomologyLaurentCech (b.baseChange S) m (n + 1)
  let y := eR.hom x
  have hx : eR.inv y = x := by
    have h := ConcreteCategory.congr_hom eR.hom_inv_id x
    erw [AddCommGrpCat.comp_apply eR.hom eR.inv] at h
    exact h
  have h := cohomologyPullback_twistingSheaf_eq_laurent S b m (n + 1) y
  erw [hx] at h
  let z := HomologicalComplex.homologyMap
    (mapCoefficients m (algebraMap R S).toAddMonoidHom) (n + 1) y
  have hz : eS.hom (eS.inv z) = z := by
    have h := ConcreteCategory.congr_hom eS.inv_hom_id z
    erw [AddCommGrpCat.comp_apply eS.inv eS.hom] at h
    exact h
  have hp := (congrArg eS.hom h).trans hz
  exact (congrArg (topHomologyIso m e).hom hp).trans
    (topHomologyIso_hom_mapCoefficients m e (algebraMap R S).toAddMonoidHom y)

private lemma isPullback_projectiveCoefficientMap :
    IsPullback (projectiveCoefficientMap (R := R) (M := M) S)
      (Proj ℬ ↘ Spec (.of S)) (Proj 𝒜 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [over_eq_projToSpec, over_eq_projToSpec]
  simpa only [Proj.symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection R S M]
    using Proj.isPullback_symmetricAlgebra_baseChange R S M

omit [Fintype κ] [DecidableEq κ] in
include b in
private lemma bijective_cohomologyBaseChange_top_aux (m : ℤ) {n : ℕ} (e : κ ≃ Fin (n + 2)) :
    Function.Bijective (AlgebraicGeometry.cohomologyBaseChange
      (isPullback_projectiveCoefficientMap (R := R) (M := M) S) (Proj.twistingSheaf 𝒜 m)
      (n + 1)) := by
  classical
  let _ : Fintype κ := Fintype.ofEquiv (Fin (n + 2)) e.symm
  let T : Type u := negativeExponents κ m
  let eR := cohomologyTopLinearEquivAux b m e
  let eS := cohomologyTopLinearEquivAux (b.baseChange S) m e
  let bR := (Finsupp.basisSingleOne (ι := T) (R := R)).map eR.symm
  let bS := (Finsupp.basisSingleOne (ι := T) (R := S)).map eS.symm
  let d := (bR.baseChange S).repr.trans bS.repr.symm
  let φ := Proj.pullbackTwistingSheafMap (extendCoefficients (R := R) (M := M) S)
    (irrelevant_le_map_extendCoefficients S) m
  let pull := AlgebraicGeometry.cohomologyBaseChange
    (isPullback_projectiveCoefficientMap (R := R) (M := M) S) (Proj.twistingSheaf 𝒜 m) (n + 1)
  let twist := cohomologyMapBaseLinear S (Proj ℬ) φ (n + 1)
  have heq : twist.comp pull = d.toLinearMap := by
    apply (bR.baseChange S).ext
    intro i
    apply eS.injective
    -- Evaluate the composite linear map and the comparison on the extended basis vector.
    change eS (twist (pull ((bR.baseChange S) i))) = eS (d ((bR.baseChange S) i))
    have hleft : eS (twist (pull ((bR.baseChange S) i))) = Finsupp.single i 1 := by
      dsimp only [twist, pull]
      rw [Module.Basis.baseChange_apply, AlgebraicGeometry.cohomologyBaseChange_tmul, one_smul,
        cohomologyMapBaseLinear_apply, cohomologyFunctor_map]
      erw [cohomologyTopLinearEquivAux_pullback S b m e]
      simp [bR, eR, Module.Basis.map_apply, Finsupp.coe_basisSingleOne, Finsupp.mapRange_single]
    have hright : eS (d ((bR.baseChange S) i)) = Finsupp.single i 1 := by
      -- Expose the intermediate basis coefficients of the comparison equivalence.
      change eS (bS.repr.symm ((bR.baseChange S).repr ((bR.baseChange S) i))) = _
      rw [(bR.baseChange S).repr_self, bS.repr_symm_single]
      simp [bS, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
    exact hleft.trans hright.symm
  have hc : Function.Bijective (twist.comp pull) := heq.symm ▸ d.bijective
  have ht : Function.Injective twist := by
    let eφ := asIso φ
    have h := ((cohomologyFunctor (Proj ℬ) (n + 1)).mapIso eφ).addCommGroupIsoToAddEquiv.injective
    intro x y hxy
    exact h ((cohomologyMapBaseLinear_apply S (Proj ℬ) φ (n + 1) x).symm.trans
      (hxy.trans (cohomologyMapBaseLinear_apply S (Proj ℬ) φ (n + 1) y)))
  refine ⟨fun x y h ↦ hc.injective (congrArg twist h), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hc.surjective (twist y)
  exact ⟨x, ht hx⟩

omit [Fintype κ] [DecidableEq κ] in
include b in
private lemma bijective_cohomologyBaseChange_top_of_eq {g : Proj ℬ ⟶ Proj 𝒜}
    (hg : g = projectiveCoefficientMap S)
    (H : IsPullback g (Proj ℬ ↘ Spec (.of S)) (Proj 𝒜 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (m : ℤ) {n : ℕ} (e : κ ≃ Fin (n + 2)) :
    Function.Bijective (AlgebraicGeometry.cohomologyBaseChange H (Proj.twistingSheaf 𝒜 m)
      (n + 1)) := by
  subst g
  exact bijective_cohomologyBaseChange_top_aux S b m e

/-- The canonical cohomology base-change map on the top cohomology of a projective twist is
bijective along every coefficient extension. In the Laurent description it extends the free
module on the monomials whose exponents are all negative. -/
theorem _root_.Module.Basis.bijective_cohomologyBaseChange_twistingSheaf_top
    {ι : Type*} [Fintype ι] (b₀ : Module.Basis ι R M) {n : ℕ}
    (hcard : Fintype.card ι = n + 2) (m : ℤ)
    (H : IsPullback
      ((Proj.symmetricAlgebraScalarTensorIso R S M).hom ≫ Proj.baseChangeProjection 𝒜 S)
      (Proj ℬ ↘ Spec (.of S)) (Proj 𝒜 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    Function.Bijective (AlgebraicGeometry.cohomologyBaseChange H (Proj.twistingSheaf 𝒜 m)
      (n + 1)) := by
  let i : ι ≃ ULift.{u} (Fin (n + 2)) :=
    (Fintype.equivFinOfCardEq hcard).trans Equiv.ulift.symm
  exact bijective_cohomologyBaseChange_top_of_eq S (b₀.reindex i)
    (Proj.symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection R S M) H m Equiv.ulift

end ScalarExtension

/-! ### Main results -/

section MainAux

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => homogeneousSubmodule R M

/-- The cohomology of `𝒪(m)` in degree `q > 0` vanishes when `q < n` or `m > -n - 1`, for an index
type in the universe of the ring. -/
private theorem subsingleton_cohomology_twistingSheaf_aux {κ : Type u} [Fintype κ]
    (b : Module.Basis κ R M) {m : ℤ} {q : ℕ} (hq : 0 < q)
    (h : q + 1 < Fintype.card κ ∨ -(Fintype.card κ : ℤ) < m) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  classical
  exact (AddCommGrpCat.isZero_iff_subsingleton (G := AddCommGrpCat.of (Cohomology _ q))).1
    ((isZero_homology (R := R) (κ := κ) m hq h).of_iso
      (cohomologyIsoHomologyLaurentCech b m q))

/-- The cohomology of `𝒪(m)` on projective space vanishes in degree `q > 0` when `q < n` or
`m > -n - 1`, for a basis indexed by a finite type in any universe. -/
private theorem subsingleton_cohomology_twistingSheaf_of_or {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (m : ℤ) {q : ℕ} (hq : 0 < q)
    (h : q + 1 < Fintype.card κ ∨ -(Fintype.card κ : ℤ) < m) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  -- reindexing by `ULift (Fin n)` puts the index type in the universe of the ring
  let e : κ ≃ ULift.{u} (Fin (Fintype.card κ)) := (Fintype.equivFin κ).trans Equiv.ulift.symm
  exact subsingleton_cohomology_twistingSheaf_aux (b.reindex e) hq (by simpa using h)

end MainAux

end TauCeti.SymmetricAlgebra

namespace Module.Basis

open TauCeti.SymmetricAlgebra (subsingleton_cohomology_twistingSheaf_of_or negativeExponents
  negativeExponentsCongr cohomologyTopLinearEquivAux)

universe u

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- **The intermediate cohomology of the twisting sheaves on projective space vanishes.** Let `M`
be a free `R`-module with a finite basis indexed by `κ`, so that `Proj (Sym M)` is projective space
of dimension `n = card κ - 1` over `R`. Then `Hᵠ(Proj (Sym M), 𝒪(m)) = 0` for `0 < q < n` and every
`m : ℤ`, over any commutative ring `R`. -/
theorem subsingleton_cohomology_twistingSheaf_of_lt_card {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (m : ℤ) {q : ℕ} (hq : 0 < q) (hqκ : q + 1 < Fintype.card κ) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) :=
  subsingleton_cohomology_twistingSheaf_of_or b m hq (.inl hqκ)

/-- **The twisting sheaves `𝒪(m)` with `m ≥ -n` on projective space have no higher cohomology.**
Let `M` be a free `R`-module with a finite basis indexed by `κ`, so that `Proj (Sym M)` is
projective space of dimension `n = card κ - 1` over `R`. If `m > -n - 1`, then
`Hᵠ(Proj (Sym M), 𝒪(m)) = 0` for every `q > 0`, over any commutative ring `R`. -/
theorem subsingleton_cohomology_twistingSheaf_of_neg_card_lt {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) {m : ℤ} (hm : -(Fintype.card κ : ℤ) < m) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) :=
  subsingleton_cohomology_twistingSheaf_of_or b m hq (.inr hm)

/-- **The basis of Laurent monomials of the top cohomology of projective space.** Let `M` be a free
`R`-module with a basis `x₀, …, x_{n+1}` indexed by `κ` and ordered by `e : κ ≃ Fin (n + 2)`, so
that `Proj (Sym M)` is projective space of dimension `n + 1` over `R`. The top cohomology
`H^{n+1}(𝒪(m))` is free on the Laurent monomials `xᵉ` of degree `m` all of whose exponents are
negative: the basis vector indexed by `xᵉ` is the class of the alternating Čech cocycle of the
standard cover by the charts `D₊(xᵢ)` taking the value `xᵉ` on the intersection of all the charts
listed in the order `e`. Multiplication by a monomial shifts the exponents
(`Module.Basis.cohomologyTopBasis_repr_cohomologyMul`). -/
def cohomologyTopBasis {κ : Type*} [Fintype κ] (b : Module.Basis κ R M) {n : ℕ}
    (e : κ ≃ Fin (n + 2)) (m : ℤ) :
    Module.Basis (negativeExponents κ m) R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :=
  -- reindexing by `ULift (Fin (n + 2))` puts the index type in the universe of the ring
  (Module.Basis.ofRepr (cohomologyTopLinearEquivAux
    (b.reindex (e.trans Equiv.ulift.symm)) m Equiv.ulift)).reindex
      (negativeExponentsCongr (e.trans Equiv.ulift.symm) m).symm

/-- The coordinates in the Laurent monomial basis are those of the Čech computation after
reindexing the coordinates by `ULift (Fin (n + 2))`. -/
private lemma cohomologyTopBasis_repr_apply {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    {n : ℕ} (e : κ ≃ Fin (n + 2)) (m : ℤ) (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1))
    (p : negativeExponents κ m) :
    (b.cohomologyTopBasis e m).repr x p =
      cohomologyTopLinearEquivAux (b.reindex (e.trans Equiv.ulift.symm)) m Equiv.ulift x
        (negativeExponentsCongr (e.trans Equiv.ulift.symm) m p) := by
  rw [cohomologyTopBasis, repr_reindex_apply, Equiv.symm_symm]

/-- **The top cohomology of the twisting sheaves on projective space.** Let `M` be a free `R`-module
with a basis `x₀, …, x_{n+1}` indexed by `κ`, so that `Proj (Sym M)` is projective space of
dimension `n + 1 ≥ 1` over `R`. Then `H^{n+1}(Proj (Sym M), 𝒪(m))` is isomorphic, as an `R`-module,
to the free `R`-module on the Laurent monomials `xᵉ` of degree `m` all of whose exponents are
negative, over any commutative ring `R`. No isomorphism is singled out: the one constructed in the
proof depends on an ordering of the coordinates. -/
theorem nonempty_linearEquiv_cohomology_top_twistingSheaf {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[R] (negativeExponents κ m →₀ R)) :=
  ⟨(b.cohomologyTopBasis (Fintype.equivFinOfCardEq hn) m).repr⟩

/-- The top cohomology `H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` of a twisting sheaf on projective space is a
free `R`-module. -/
theorem free_cohomology_top_twistingSheaf {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :=
  have ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf m hn
  .of_equiv φ.symm

/-- The top cohomology `H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` of a twisting sheaf on projective space is a
finitely generated `R`-module, since there are finitely many monomials of degree `m` with all
exponents negative. -/
theorem finite_cohomology_top_twistingSheaf {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :=
  have ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf m hn
  .equiv φ.symm

/-- Over a nontrivial commutative ring `R`, the rank of the top cohomology
`H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` of a twisting sheaf on projective space is the number of monomials of
degree `m` with all exponents negative. -/
theorem finrank_cohomology_top_twistingSheaf [Nontrivial R] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) =
      Nat.card (negativeExponents κ m) := by
  have := Fintype.ofFinite (negativeExponents κ m)
  obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf m hn
  rw [φ.finrank_eq, Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- **The cohomology of the twisting sheaves on projective space is finitely generated.** Let `M`
be a free `R`-module with a finite basis of at least two elements, so that `Proj (Sym M)` is
projective space of positive dimension over `R`. Then `Hᵠ(Proj (Sym M), 𝒪(m))` is a finitely
generated `R`-module for every `q` and every `m : ℤ`, over any commutative ring `R`. -/
theorem finite_cohomology_twistingSheaf {κ : Type*} [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) (q : ℕ) :
    Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  have := Fintype.ofFinite κ
  rcases q with _ | q
  · exact TauCeti.SymmetricAlgebra.finite_cohomology_zero_twistingSheaf m b
  rcases lt_trichotomy (q + 2) (Fintype.card κ) with h | h | h
  · have := b.subsingleton_cohomology_twistingSheaf_of_lt_card m q.succ_pos h
    infer_instance
  · exact b.finite_cohomology_top_twistingSheaf m h.symm
  · have := b.subsingleton_cohomology_proj_of_card_le (Proj.twistingSheaf 𝒜 m) (q + 1) (by omega)
    infer_instance

end Module.Basis
