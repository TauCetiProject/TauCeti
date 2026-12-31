/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.LaurentCech
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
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
`Hᵠ(ℙⁿ_R, 𝒪(m))` in every degree, and shows that they are finitely generated free `R`-modules.
The duality pairing of Hartshorne, Theorem III.5.1(d), is not treated here.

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
* `Module.Basis.subsingleton_cohomology_twistingSheaf_of_card_ne`:
  `Hᵠ(ℙⁿ_R, 𝒪(m)) = 0` for `q > 0` with `q ≠ n` and every `m : ℤ`.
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
* `Module.Basis.free_cohomology_twistingSheaf`: `Hᵠ(ℙⁿ_R, 𝒪(m))` is a free `R`-module for every
  `q` and `m`.
* `Module.Basis.finite_cohomology_twistingSheaf`: `Hᵠ(ℙⁿ_R, 𝒪(m))` is a finitely generated
  `R`-module for every `q` and `m`.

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
  have hchart : s.inf (chartCover b) =
      s.inf (fun i ↦ Proj.basicOpen 𝒜 (ι R M (b i))) :=
    Finset.inf_congr rfl fun i _ ↦ chartCover_apply b i
  rw [hchart]
  exact isAffineOpen_finset_inf_basicOpen_ι R M b s hs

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
  CategoryTheory.Functor.cechComplexCompIso (chartFunctor b) (coordCover κ) (sectionsPresheaf (R
    := R) (M := M) m)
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
    rw [← HomologicalComplex.homologyMap_comp,
      CategoryTheory.Functor.cechComplexFunctor_map_comp_cechComplexCompIso_hom,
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

/-- If `M` has a finite basis indexed by `κ` over a commutative ring `R`, then for any integer
`m` the cohomology of `𝒪(m)` on `Proj (Sym M)` vanishes in positive degree `q` unless the basis
has `q + 1` elements. -/
theorem subsingleton_cohomology_twistingSheaf_of_card_ne {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (m : ℤ) {q : ℕ} (hq : 0 < q) (h : Fintype.card κ ≠ q + 1) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact b.subsingleton_cohomology_proj_of_card_le _ q (Nat.le_of_lt_succ h)
  · exact b.subsingleton_cohomology_twistingSheaf_of_lt_card m hq h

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

/-- The cohomology of every twisting sheaf on projective space `Proj (Sym M)` is free in every
degree over any commutative base ring `R`, when `M` has a finite basis. -/
theorem free_cohomology_twistingSheaf {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M) (m : ℤ) (q : ℕ) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  have := Fintype.ofFinite κ
  rcases q with _ | q
  · exact TauCeti.SymmetricAlgebra.free_cohomology_zero_twistingSheaf m b
  by_cases h : Fintype.card κ = q + 2
  · exact b.free_cohomology_top_twistingSheaf m h
  have := b.subsingleton_cohomology_twistingSheaf_of_card_ne m q.succ_pos h
  exact Module.Free.of_subsingleton _ _

/-- **The cohomology of the twisting sheaves on projective space is finitely generated.** Let `M`
be a free `R`-module with a finite basis. Then `Hᵠ(Proj (Sym M), 𝒪(m))` is a finitely generated
`R`-module for every `q` and every `m : ℤ`, over any commutative ring `R`. -/
theorem finite_cohomology_twistingSheaf {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M) (m : ℤ) (q : ℕ) :
    Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  have := Fintype.ofFinite κ
  rcases q with _ | q
  · exact TauCeti.SymmetricAlgebra.finite_cohomology_zero_twistingSheaf m b
  by_cases h : Fintype.card κ = q + 2
  · exact b.finite_cohomology_top_twistingSheaf m h
  have := b.subsingleton_cohomology_twistingSheaf_of_card_ne m q.succ_pos h
  infer_instance

end Module.Basis
