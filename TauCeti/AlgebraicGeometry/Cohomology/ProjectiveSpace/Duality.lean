/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.MulSection
import all TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import all TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.LaurentCech

/-!
# Duality for the top cohomology of the twisting sheaves on projective space

Let `M` be a free `R`-module with a basis `x₀, …, x_{n+1}`, so that `Proj (Sym M)` is projective
space `ℙ^{n+1}_R` over an arbitrary commutative ring `R`, and write `A_j` for the forms of degree
`j`, which are the global sections of `𝒪(j)`
(`TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafLinearEquiv`). Multiplication by the global
section `r / 1` of `𝒪(j)` gives, for all `m`, `j` and `q`, an `R`-bilinear map
`A_j × Hᵠ(𝒪(m)) → Hᵠ(𝒪(m + j))`
(`TauCeti.SymmetricAlgebra.cohomologyMul`).

Ordering the coordinates by `e : κ ≃ Fin (n + 2)` singles out a basis of the top cohomology
`H^{n+1}(𝒪(m))`, indexed by the Laurent monomials `xᵉ` of degree `m` all of whose exponents are
negative (`Module.Basis.cohomologyTopBasis`). Multiplication by a monomial `xᵈ` shifts this basis:
the coefficient of `xᵖ` in `xᵈ · x` is the coefficient of `x^{p - d}` in `x`
(`Module.Basis.cohomologyTopBasis_repr_cohomologyMul`). In degree `-n - 2` the only such
Laurent monomial is `x₀⁻¹ ⋯ x_{n+1}⁻¹`, and its coefficient is an isomorphism
`H^{n+1}(𝒪(-n - 2)) ≃ₗ[R] R`, the trace (`Module.Basis.cohomologyTopTrace`).

In the top degree `q = n + 1` and for `m + j = -n - 2` the pairing `(r, x) ↦ tr(r · x)` is
perfect: it identifies `H^{n+1}(𝒪(m))` with the dual `A_j^∨` of the forms
(`Module.Basis.cohomologyTopLinearEquivDual`), sending the Laurent monomial `xᵉ` to the
coordinate function of the monomial `x^{-1 - e}`, so the pairing matrix in the monomial bases is
the identity. Equivalently, multiplication identifies `H^{n+1}(𝒪(m))` with the `R`-linear maps
`A_j → H^{n+1}(𝒪(-n - 2))` (`Module.Basis.bijective_cohomologyMul_flip`,
`Module.Basis.cohomologyTopLinearEquivLinearMap`). This is the duality of Hartshorne, Theorem
III.5.1(d), and of Stacks, Lemma 30.8.1 (01XT).

The coefficients come from the Čech description of the top cohomology for the standard cover by
the charts `D₊(xᵢ)` used for `Module.Basis.nonempty_linearEquiv_cohomology_top_twistingSheaf`: on
the Laurent polynomials over the charts, multiplication by `xᵈ` adds `d` to the exponents.

## Main definitions

* `TauCeti.SymmetricAlgebra.cohomologyMul`: the `R`-bilinear multiplication
  `A_j × Hᵠ(𝒪(m)) → Hᵠ(𝒪(m + j))` on `Proj (Sym M)`.
* `Module.Basis.cohomologyTopBasis`: the basis of `H^{n+1}(𝒪(m))` given by the Laurent
  monomials with all exponents negative.
* `Module.Basis.cohomologyTopTrace`: the trace `H^{n+1}(𝒪(-n - 2)) ≃ₗ[R] R`.
* `Module.Basis.cohomologyTopLinearEquivDual`: for `j = -m - n - 2`, the isomorphism
  `H^{n+1}(𝒪(m)) ≃ₗ[R] A_j^∨` sending `x` to `r ↦ tr(r · x)`.
* `Module.Basis.cohomologyTopLinearEquivLinearMap`: for `j = -m - n - 2`, the isomorphism
  `H^{n+1}(𝒪(m)) ≃ₗ[R] (A_j →ₗ[R] H^{n+1}(𝒪(m + j)))` on `ℙ^{n+1}_R`.

## Main results

* `Module.Basis.cohomologyTopBasis_repr_cohomologyMul`: multiplication by a monomial shifts the
  Laurent monomial basis.
* `Module.Basis.cohomologyTopLinearEquivDual_cohomologyTopBasis`: the duality sends the Laurent
  monomial basis to the basis dual to the monomial basis of the forms.
* `Module.Basis.bijective_cohomologyMul_flip`: the top cohomology pairing is perfect.
* `TauCeti.SymmetricAlgebra.cohomologyMul_one`: multiplication by the constant form `1`.
* `TauCeti.SymmetricAlgebra.cohomologyMul_mul`: compatibility with products of forms.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.1(d).
* [Stacks, Lemma 30.8.1 (01XT)](https://stacks.math.columbia.edu/tag/01XT)
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.SymmetricAlgebra

open _root_.AlgebraicGeometry Limits Opposite OrderDual TauCeti.CategoryTheory LaurentCech

/-! ### Multiplication by a monomial on Laurent polynomials -/

section Shift

variable {κ : Type*}

/-- Multiplying the Laurent monomial `xᵉ` by the monomial `xᵈ` adds `d` to the exponent. -/
private def addExponent (d : κ →₀ ℕ) (e : κ → ℤ) : κ → ℤ := fun i ↦ e i + d i

private lemma addExponent_injective (d : κ →₀ ℕ) : Function.Injective (addExponent d) :=
  fun e e' h ↦ funext fun i ↦ by simpa [addExponent] using congrFun h i

variable [Fintype κ]

private lemma addExponent_mem_chartExponents {m : ℤ} {j : ℕ} {S : Finset κ} {e : κ → ℤ}
    (he : e ∈ chartExponents m S) {d : κ →₀ ℕ} (hd : d.degree = j) :
    addExponent d e ∈ chartExponents (m + j) S := by
  subst hd
  refine ⟨?_, fun i hi ↦ he.2 (mem_negSupport.2 ?_)⟩
  · simp only [addExponent, Finset.sum_add_distrib, he.1, Finsupp.degree_eq_sum, Nat.cast_sum]
  · have := mem_negSupport.1 hi
    simp only [addExponent] at this
    omega

/-- A Laurent monomial `xᵉ` whose product with `xᵈ` has all exponents negative has all exponents
negative itself. -/
private lemma mem_negativeExponents_of_addExponent {m : ℤ} {j : ℕ} {d : κ →₀ ℕ}
    (hd : d.degree = j) {e : κ → ℤ} (he : addExponent d e ∈ negativeExponents κ (m + j)) :
    e ∈ negativeExponents κ m := by
  subst hd
  obtain ⟨hsum, hneg⟩ := mem_negativeExponents.1 he
  refine mem_negativeExponents.2 ⟨?_, fun i ↦ ?_⟩
  · simp only [addExponent, Finset.sum_add_distrib, Finsupp.degree_eq_sum, Nat.cast_sum] at hsum
    omega
  · have := hneg i
    simp only [addExponent] at this
    omega

/-- The only Laurent monomial of degree `-card κ` with all exponents negative is
`∏ᵢ xᵢ⁻¹`. -/
private lemma eq_neg_one_of_mem_negativeExponents {m : ℤ} (hm : m = -Fintype.card κ)
    {e : κ → ℤ} (he : e ∈ negativeExponents κ m) (i : κ) : e i = -1 := by
  obtain ⟨hsum, hneg⟩ := mem_negativeExponents.1 he
  have h : ∑ i, (e i + 1) = 0 := by
    rw [Finset.sum_add_distrib, hsum, hm]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ by have := hneg i; omega).1 h i
    (Finset.mem_univ i)
  omega

/-- There is at most one Laurent monomial of degree `-card κ` with all exponents negative. -/
private lemma subsingleton_negativeExponents {m : ℤ} (hm : m = -Fintype.card κ) :
    Subsingleton (negativeExponents κ m) :=
  ⟨fun e e' ↦ Subtype.ext (funext fun i ↦
    (eq_neg_one_of_mem_negativeExponents hm e.property i).trans
      (eq_neg_one_of_mem_negativeExponents hm e'.property i).symm)⟩

end Shift

section LaurentShift

variable {R : Type u} [CommRing R] {κ : Type u} [Fintype κ] (m : ℤ) {j : ℕ} (d : κ →₀ ℕ)
  (hd : d.degree = j)

/-- Multiplication by the monomial `xᵈ` on Laurent polynomials whose monomials are negative only
in coordinates of `S`. -/
private def laurentShiftHom (S : Finset κ) :
    Finsupp.supported R R (chartExponents m S) →ₗ[R]
      Finsupp.supported R R (chartExponents (m + j) S) :=
  (Finsupp.lmapDomain R R (addExponent d)).restrict fun f hf ↦
    (Finsupp.mem_supported R _).2 fun e he ↦ by
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
      exact addExponent_mem_chartExponents ((Finsupp.mem_supported R f).1 hf he') hd

/-- Multiplication by the monomial `xᵈ`, as a morphism of presheaves of Laurent polynomials. -/
private def laurentShift :
    LaurentCech.presheaf (R := R) (κ := κ) m ⟶ LaurentCech.presheaf (R := R) (m + j) where
  app S := AddCommGrpCat.ofHom (laurentShiftHom m d hd (ofDual S.unop)).toAddMonoidHom
  naturality _ _ _ := rfl

end LaurentShift

section Compatibility

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type u} [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ R M) (m : ℤ) {j : ℕ} (d : κ →₀ ℕ) (hd : d.degree = j)

local notation "𝒜" => homogeneousSubmodule R M

/-- The monomial `xᵈ` as a form of degree `j = |d|`. -/
private abbrev monomialForm : 𝒜 j :=
  ⟨b.symmetricAlgebra d, hd ▸ b.symmetricAlgebra_mem_homogeneousSubmodule d⟩

/-- Multiplication by the monomial `xᵈ` as a morphism `𝒪(m) ⟶ 𝒪(m + j)`. -/
private abbrev mulMonomial : Proj.twistingSheaf 𝒜 m ⟶ Proj.twistingSheaf 𝒜 (m + j) :=
  Proj.twistingSheaf.mulSection m (Proj.toTwistingSheaf 𝒜 rfl ⊤ (monomialForm b d hd))

/-- Multiplying the Laurent monomial `c xᵉ` over a chart by `xᵈ` gives `c x^{e + d}`. -/
private lemma mul_chartSectionHom {S : Finset κ} {e : κ → ℤ} (he : e ∈ chartExponents m S)
    (c : R) :
    Proj.twistingSheaf.mul 𝒜 _ m j (chartSectionHom b m S e c)
        (Proj.toTwistingSheaf 𝒜 rfl _ (monomialForm b d hd)) =
      chartSectionHom b (m + j) S (addExponent d e) c := by
  subst hd
  have hj : ∀ i ∈ S, 0 ≤ addExponent d e i + exponentBound e := fun i _ ↦ by
    have := le_exponentBound e i
    simp only [addExponent]
    omega
  rw [chartSectionHom_apply b he (fun i _ ↦ le_exponentBound e i),
    chartSectionHom_apply b (addExponent_mem_chartExponents he rfl) hj, chartSection,
    chartSection, Proj.toTwistingSheaf_eq_const, Proj.twistingSheaf.mul_const]
  refine Proj.twistingSheaf.const_ext ?_
  have hnum : numeratorExponent e S (exponentBound e) + d =
      numeratorExponent (addExponent d e) S (exponentBound e) := by
    ext i
    refine Nat.cast_injective (R := ℤ) ?_
    rw [Finsupp.coe_add, Pi.add_apply, Nat.cast_add,
      coe_numeratorExponent he.2 (fun i _ ↦ le_exponentBound e i),
      coe_numeratorExponent (addExponent_mem_chartExponents he rfl).2 hj]
    simp only [addExponent]
    ring
  rw [mul_one, smul_mul_assoc, ← b.symmetricAlgebra_add, hnum, mul_comm]

/-- Writing sections over the charts as Laurent polynomials carries multiplication by `xᵈ` on
`𝒪(m)` to the shift of exponents by `d`. -/
private lemma laurentShift_comp_laurentToSections :
    laurentShift (R := R) m d hd ≫ laurentToSections b (m + j) =
      laurentToSections b m ≫ Functor.whiskerLeft (chartFunctor b).op
        ((SheafOfModules.toSheaf _).map (mulMonomial b m d hd)).hom := by
  refine NatTrans.ext (funext fun S ↦ AddCommGrpCat.ext fun f ↦ ?_)
  obtain ⟨f, hf⟩ := f
  have hmem : ∀ e ∈ f.support, e ∈ chartExponents m (ofDual S.unop) :=
    fun e he ↦ (Finsupp.mem_supported R f).1 hf he
  -- both sides are evaluated on the Laurent polynomial `f` over the chart of `S`; the whiskered
  -- morphism of abelian sheaves acts there as the underlying morphism of sheaves of modules
  change Finsupp.liftAddHom (chartSectionHom b (m + j) (ofDual S.unop))
      (Finsupp.mapDomain (addExponent d) f) =
    (mulMonomial b m d hd).app _ (Finsupp.liftAddHom (chartSectionHom b m (ofDual S.unop)) f)
  rw [Proj.twistingSheaf.mulSection_app, Proj.res_toTwistingSheaf,
    ← LinearMap.flip_apply (Proj.twistingSheaf.mul 𝒜 _ m j), Finsupp.liftAddHom_apply,
    Finsupp.liftAddHom_apply, Finsupp.sum_mapDomain_index_addMonoidHom, map_finsuppSum]
  exact Finsupp.sum_congr fun e he ↦ (mul_chartSectionHom b m d hd (hmem e he) (f e)).symm

private lemma cohomologyIsoHomologyLaurentCech_hom_mulMonomial (q : ℕ)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) q) :
    (cohomologyIsoHomologyLaurentCech b (m + j) q).hom
        (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜) (mulMonomial b m d hd) q x) =
      HomologicalComplex.homologyMap ((cechComplexFunctor (coordCover κ)).map
        (laurentShift m d hd)) q ((cohomologyIsoHomologyLaurentCech b m q).hom x) := by
  exact ConcreteCategory.congr_hom (cohomologyIsoHomologyLaurentCech_naturality b m
    (mulMonomial b m d hd) (laurentShift m d hd)
    (laurentShift_comp_laurentToSections b m d hd) q) x

end Compatibility

/-! ### Multiplication by a monomial in top degree -/

section TopShift

variable {R : Type u} [CommRing R] {κ : Type u} [Fintype κ] (m : ℤ) (j : ℕ) (d : κ →₀ ℕ)

/-- Multiplication by `xᵈ` on the coefficients at the Laurent monomials with all exponents
negative: the coefficient of `xᵉ` in the product is that of `x^{e - d}`. -/
private def negShift : (negativeExponents κ m →₀ R) →ₗ[R] negativeExponents κ (m + j) →₀ R :=
  negPart (m + j) ∘ₗ Finsupp.lmapDomain R R (addExponent d) ∘ₗ negEmb m

variable {j d}

omit [Fintype κ] in
private lemma addExponent_sub (p : κ → ℤ) : addExponent d (fun i ↦ p i - d i) = p :=
  funext fun i ↦ by simp [addExponent]

private lemma negShift_apply (hd : d.degree = j) (f : negativeExponents κ m →₀ R)
    (p : negativeExponents κ (m + j)) :
    negShift m j d f p = f ⟨fun i ↦ p.val i - d i,
      mem_negativeExponents_of_addExponent hd ((addExponent_sub p.val).symm ▸ p.property)⟩ := by
  -- `negShift` is a composite of linear maps of finitely supported functions, with no lemma
  -- evaluating the composite at a point
  change Finsupp.mapDomain (addExponent d) (Finsupp.mapDomain Subtype.val f) p.val = _
  conv_lhs => rw [← addExponent_sub (d := d) p.val]
  rw [Finsupp.mapDomain_apply_of_injective (addExponent_injective d)]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective f
    (⟨_, mem_negativeExponents_of_addExponent hd
      ((addExponent_sub p.val).symm ▸ p.property)⟩ : negativeExponents κ m)

private lemma negPart_mapDomain_addExponent (hd : d.degree = j) (w : (κ → ℤ) →₀ R) :
    negPart (m + j) (Finsupp.mapDomain (addExponent d) w) = negShift m j d (negPart m w) := by
  ext p
  rw [negShift_apply m hd]
  -- `negPart` restricts the domain, which evaluates at the underlying exponent
  change Finsupp.mapDomain (addExponent d) w p.val = w (fun i ↦ p.val i - d i)
  conv_lhs => rw [← addExponent_sub (d := d) p.val]
  exact Finsupp.mapDomain_apply_of_injective (addExponent_injective d) w _

variable [DecidableEq κ] (hd : d.degree = j) {n : ℕ} (e : κ ≃ Fin (n + 2))

private lemma topHomologyIso_hom_laurentShift
    (y : (LaurentCech.complex (R := R) (κ := κ) m).homology (n + 1)) :
    (topHomologyIso (m + j) e).hom (HomologicalComplex.homologyMap
      ((cechComplexFunctor (coordCover κ)).map (laurentShift m d hd)) (n + 1) y) =
      negShift m j d ((topHomologyIso m e).hom y) := by
  let ρ : AddCommGrpCat.of (negativeExponents κ m →₀ R) ⟶
      AddCommGrpCat.of (negativeExponents κ (m + j) →₀ R) :=
    AddCommGrpCat.ofHom (negShift m j d).toAddMonoidHom
  have hco : ((cechComplexFunctor (coordCover κ)).map (laurentShift m d hd)).f (n + 1) ≫
      topCoefficient (m + j) e = topCoefficient m e ≫ ρ := by
    refine AddCommGrpCat.ext fun x ↦ ?_
    refine (congrArg (fun w ↦ negPart (m + j) (Subtype.val w)) (ConcreteCategory.congr_hom
      (cechComplexFunctor_map_f_π (coordCover κ) (LaurentCech.presheaf (R := R) (κ := κ) m)
        (laurentShift m d hd) (n + 1) e.symm) x)).trans ?_
    exact negPart_mapDomain_addExponent m hd _
  exact ConcreteCategory.congr_hom (topHomologyIso_hom_naturality m e _ ρ hco) y

end TopShift

section Pairing

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => homogeneousSubmodule R M

/-- **Multiplication by forms on the cohomology of the twisting sheaves.** On `Proj (Sym M)`, the
`R`-bilinear map `A_j × Hᵠ(𝒪(m)) → Hᵠ(𝒪(m + j))` sending a form `r` of degree `j` and a class `x`
to the image of `x` under multiplication by the global section `r / 1` of `𝒪(j)`. -/
def cohomologyMul (m : ℤ) (j q : ℕ) :
    𝒜 j →ₗ[R] Cohomology (Proj.twistingSheaf 𝒜 m) q →ₗ[R]
      Cohomology (Proj.twistingSheaf 𝒜 (m + j)) q where
  toFun r := Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
    (Proj.twistingSheaf.mulSection m (Proj.toTwistingSheaf 𝒜 rfl ⊤ r)) q
  map_add' r r' := by
    rw [map_add, Proj.twistingSheaf.mulSection_add, Scheme.Modules.cohomologyMapBaseLinear_add]
  map_smul' c r := by
    refine LinearMap.ext fun x ↦ ?_
    rw [toTwistingSheaf_top_smul, Scheme.Modules.base_smul_globalSections,
      Proj.twistingSheaf.mulSection_smul, Scheme.Modules.cohomologyMapBaseLinear_comp,
      LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply,
      Scheme.Modules.base_smul_cohomology, Scheme.Modules.cohomology_smul,
      Scheme.Modules.cohomologyMapBaseLinear_apply]

/-- `cohomologyMul m j q r` is the map on cohomology induced by multiplication by `r / 1`. -/
@[simp]
theorem cohomologyMul_apply_apply (m : ℤ) (j q : ℕ) (r : 𝒜 j)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) q) :
    cohomologyMul m j q r x = Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
      (Proj.twistingSheaf.mulSection m (Proj.toTwistingSheaf 𝒜 rfl ⊤ r)) q x :=
  (rfl)

/-- Multiplication by the constant form `1` is the identity on cohomology, with transport from
`m` to `m + 0`. -/
-- Specify the normalized coercion type to avoid an unreduced cast of the natural degree zero.
@[simp]
theorem cohomologyMul_one (m : ℤ) (q : ℕ) :
    DFunLike.coe (F := 𝒜 0 →ₗ[R] Cohomology (Proj.twistingSheaf 𝒜 m) q →ₗ[R]
      Cohomology (Proj.twistingSheaf 𝒜 (m + 0)) q)
      (cohomologyMul m 0 q) ⟨1, SetLike.GradedOne.one_mem⟩ =
      Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        (eqToHom (congrArg (Proj.twistingSheaf 𝒜) (add_zero m).symm)) q := by
  have h : Proj.toTwistingSheaf 𝒜 (j := 0) (n := 0) rfl ⊤
      ⟨1, SetLike.GradedOne.one_mem⟩ = Proj.sectionsLinearEquivTwistingSheafZero 𝒜 ⊤ 1 := by
    ext x
    -- Evaluate the constant section and the degree-zero comparison in the localizations.
    change Localization.mk (1 : SymmetricAlgebra R M) 1 =
      (1 : HomogeneousLocalization 𝒜 _).val
    rw [HomogeneousLocalization.val_one, Localization.mk_one]
  -- Identify the value of the bilinear map with its defining cohomology morphism.
  change Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
    (Proj.twistingSheaf.mulSection m _) q = _
  rw [h, Proj.twistingSheaf.mulSection_one]

/-- Multiplication by successive forms is multiplication by their product on cohomology, with
transport along the equality of the total twist degrees. -/
theorem cohomologyMul_mul (m : ℤ) (j k q : ℕ) (r : 𝒜 j) (s : 𝒜 k)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) q) :
    cohomologyMul (m + j) k q s (cohomologyMul m j q r x) =
      Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        (eqToHom (congrArg (Proj.twistingSheaf 𝒜)
          (by push_cast; omega : m + (j + k : ℕ) = (m + j) + k))) q
        (cohomologyMul m (j + k) q
          ⟨r.val * s.val, SetLike.mul_mem_graded r.property s.property⟩ x) := by
  have h : Proj.twistingSheaf.mulSection m (Proj.toTwistingSheaf 𝒜 rfl ⊤ r) ≫
      Proj.twistingSheaf.mulSection (m + j) (Proj.toTwistingSheaf 𝒜 rfl ⊤ s) =
      Proj.twistingSheaf.mulSection m (Proj.toTwistingSheaf 𝒜 rfl ⊤
        ⟨r.val * s.val, SetLike.mul_mem_graded r.property s.property⟩) ≫
        eqToHom (congrArg (Proj.twistingSheaf 𝒜)
          (by push_cast; omega : m + (j + k : ℕ) = (m + j) + k)) := by
    rw [Proj.twistingSheaf.mulSection_comp, Proj.mul_toTwistingSheaf]
  simp only [cohomologyMul_apply_apply]
  rw [← LinearMap.comp_apply, ← Scheme.Modules.cohomologyMapBaseLinear_comp, h,
    Scheme.Modules.cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

end Pairing

section TopComparison

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type u} [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ R M) (m : ℤ) {j : ℕ} {d : κ →₀ ℕ} (hd : d.degree = j)
  {n : ℕ} (e : κ ≃ Fin (n + 2))

local notation "𝒜" => homogeneousSubmodule R M

omit [DecidableEq κ] in
/-- The description of the top cohomology by Laurent monomials is the composite of the
comparison with Čech cohomology and the computation of the top Čech cohomology. -/
private lemma cohomologyTopLinearEquivAux_apply (m : ℤ) [DecidableEq κ]
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :
    cohomologyTopLinearEquivAux b m e x = (topHomologyIso (R := R) (κ := κ) m e).hom
      ((cohomologyIsoHomologyLaurentCech b m (n + 1)).hom x) :=
  rfl

/-- In the description of the top cohomology by Laurent monomials with all exponents negative,
multiplication by `xᵈ` shifts the exponents by `d`. -/
private lemma cohomologyTopLinearEquivAux_mulMonomial
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :
    cohomologyTopLinearEquivAux b (m + j) e
        (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜) (mulMonomial b m d hd) (n + 1) x) =
      negShift m j d (cohomologyTopLinearEquivAux b m e x) := by
  rw [cohomologyTopLinearEquivAux_apply b e m x, ← topHomologyIso_hom_laurentShift m hd e,
    ← cohomologyIsoHomologyLaurentCech_hom_mulMonomial]
  exact cohomologyTopLinearEquivAux_apply b e (m + j) _

/-- In the description of the top cohomology by Laurent monomials with all exponents negative, the
coefficient of `xᵖ` in the product of a class with `xᵈ` is the coefficient of `x^{p - d}` in the
class. -/
private lemma cohomologyTopLinearEquivAux_cohomologyMul
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) {p : negativeExponents κ (m + j)}
    {q : negativeExponents κ m} (hpq : ∀ i, p.val i = q.val i + d i) :
    cohomologyTopLinearEquivAux b (m + j) e (cohomologyMul m j (n + 1) (monomialForm b d hd) x) p =
      cohomologyTopLinearEquivAux b m e x q := by
  rw [cohomologyMul_apply_apply, cohomologyTopLinearEquivAux_mulMonomial b m hd e x,
    negShift_apply m hd]
  exact congrArg _ (Subtype.ext (funext fun i ↦ by simp [hpq]))

end TopComparison

end TauCeti.SymmetricAlgebra

namespace Module.Basis

open _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (cohomologyMul negativeExponents negativeExponentsCongr
  negativeExponentsEquivSym)

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*} [Fintype κ]
  (b : Module.Basis κ R M) {n : ℕ} (e : κ ≃ Fin (n + 2))

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-! ### The Laurent monomial basis of the top cohomology -/

/-- **The basis of Laurent monomials of the top cohomology of projective space.** Let `M` be a free
`R`-module with a basis `x₀, …, x_{n+1}` indexed by `κ` and ordered by `e : κ ≃ Fin (n + 2)`, so
that `Proj (Sym M)` is projective space of dimension `n + 1` over `R`. The top cohomology
`H^{n+1}(𝒪(m))` is free on the Laurent monomials `xᵉ` of degree `m` all of whose exponents are
negative: the basis vector indexed by `xᵉ` is the class of the alternating Čech cocycle of the
standard cover by the charts `D₊(xᵢ)` taking the value `xᵉ` on the intersection of all the charts
listed in the order `e`. Multiplication by a monomial shifts the exponents
(`Module.Basis.cohomologyTopBasis_repr_cohomologyMul`). -/
def cohomologyTopBasis (m : ℤ) :
    Module.Basis (negativeExponents κ m) R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :=
  -- reindexing by `ULift (Fin (n + 2))` puts the index type in the universe of the ring
  (Module.Basis.ofRepr (TauCeti.SymmetricAlgebra.cohomologyTopLinearEquivAux
    (b.reindex (e.trans Equiv.ulift.symm)) m Equiv.ulift)).reindex
      (negativeExponentsCongr (e.trans Equiv.ulift.symm) m).symm

/-- The coordinates in the Laurent monomial basis are those of the Čech computation after
reindexing the coordinates by `ULift (Fin (n + 2))`. -/
private lemma cohomologyTopBasis_repr_apply (m : ℤ)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) (p : negativeExponents κ m) :
    (b.cohomologyTopBasis e m).repr x p =
      TauCeti.SymmetricAlgebra.cohomologyTopLinearEquivAux (b.reindex (e.trans Equiv.ulift.symm))
        m Equiv.ulift x (negativeExponentsCongr (e.trans Equiv.ulift.symm) m p) := by
  rw [cohomologyTopBasis, repr_reindex_apply, Equiv.symm_symm]

/-- **Multiplication by a monomial shifts the Laurent monomial basis of the top cohomology.** On
projective space of dimension `n + 1`, the coefficient of the Laurent monomial `xᵖ` in the product
of a class `x ∈ H^{n+1}(𝒪(m))` with the monomial `xᵈ` of degree `j` is the coefficient of
`x^{p - d}` in `x`. Since `d ≥ 0`, the exponent `p - d` is again negative, so this describes the
product completely. -/
theorem cohomologyTopBasis_repr_cohomologyMul {m : ℤ} {j : ℕ} {d : κ →₀ ℕ} (hd : d.degree = j)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) {p : negativeExponents κ (m + j)}
    {q : negativeExponents κ m} (hpq : ∀ i, p.val i = q.val i + d i) :
    (b.cohomologyTopBasis e (m + j)).repr (cohomologyMul m j (n + 1)
        ⟨b.symmetricAlgebra d, hd ▸ b.symmetricAlgebra_mem_homogeneousSubmodule d⟩ x) p =
      (b.cohomologyTopBasis e m).repr x q := by
  set ε := e.trans Equiv.ulift.symm
  have hd' : (Finsupp.equivMapDomain ε d).degree = j := by
    rw [← hd, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    simpa only [Finsupp.equivMapDomain_apply] using Equiv.sum_comp ε.symm d
  have hform : (⟨b.symmetricAlgebra d, hd ▸ b.symmetricAlgebra_mem_homogeneousSubmodule d⟩ : 𝒜 j) =
      TauCeti.SymmetricAlgebra.monomialForm (b.reindex ε) (Finsupp.equivMapDomain ε d) hd' :=
    Subtype.ext (by
      simp [symmetricAlgebra_reindex, Finsupp.equivCongrLeft_symm, ← Finsupp.equivMapDomain_trans])
  rw [cohomologyTopBasis_repr_apply, cohomologyTopBasis_repr_apply, hform]
  exact TauCeti.SymmetricAlgebra.cohomologyTopLinearEquivAux_cohomologyMul _ m hd' Equiv.ulift x
    fun i ↦ by simp [hpq, ε]

/-! ### The trace and the duality with the forms -/

/-- The Laurent monomial `x₀⁻¹ ⋯ x_{n+1}⁻¹`, the only one of degree `-card κ` with all exponents
negative. -/
private def negOneExponent {m : ℤ} (hm : m = -Fintype.card κ) : negativeExponents κ m :=
  ⟨fun _ ↦ -1, TauCeti.SymmetricAlgebra.mem_negativeExponents.2 ⟨by simp [hm], fun _ ↦ by omega⟩⟩

/-- **The trace on the top cohomology of projective space.** On projective space of dimension
`n + 1` with coordinates ordered by `e`, the top cohomology `H^{n+1}(𝒪(m))` of the twist
`m = -(n + 2)` is free of rank one on the Laurent monomial `x₀⁻¹ ⋯ x_{n+1}⁻¹`, and the trace is
the coordinate in this basis. -/
def cohomologyTopTrace {m : ℤ} (hm : m = -Fintype.card κ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[R] R :=
  have := TauCeti.SymmetricAlgebra.subsingleton_negativeExponents (κ := κ) hm
  (b.cohomologyTopBasis e m).repr ≪≫ₗ Finsupp.uniqueLinearEquiv R R (negOneExponent hm)

/-- The trace is the coefficient of the unique Laurent monomial of degree `-(n + 2)` with all
exponents negative. -/
theorem cohomologyTopTrace_apply {m : ℤ} (hm : m = -Fintype.card κ)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) (p : negativeExponents κ m) :
    b.cohomologyTopTrace e hm x = (b.cohomologyTopBasis e m).repr x p := by
  have := TauCeti.SymmetricAlgebra.subsingleton_negativeExponents (κ := κ) hm
  rw [cohomologyTopTrace, LinearEquiv.trans_apply, Finsupp.uniqueLinearEquiv_apply,
    Subsingleton.elim (negOneExponent hm) p]

/-- The trace takes the value `1` on the Laurent monomial `x₀⁻¹ ⋯ x_{n+1}⁻¹`. -/
@[simp]
theorem cohomologyTopTrace_cohomologyTopBasis {m : ℤ} (hm : m = -Fintype.card κ)
    (p : negativeExponents κ m) : b.cohomologyTopTrace e hm (b.cohomologyTopBasis e m p) = 1 := by
  rw [cohomologyTopTrace_apply b e hm _ p, repr_self, Finsupp.single_eq_same]

/-- The trace of the product of the Laurent monomial `xᵖ` of degree `m` with the monomial of
degree `j = -m - (n + 2)` indexed by `s` is `1` if `s` is `x^{-1 - p}`, and `0` otherwise. -/
private lemma cohomologyTopTrace_cohomologyMul_cohomologyTopBasis [DecidableEq κ] {m : ℤ} {j : ℕ}
    (hj : (j : ℤ) = -m - Fintype.card κ) (p : negativeExponents κ m) (s : Sym κ j) :
    b.cohomologyTopTrace e (by omega) (cohomologyMul m j (n + 1)
        (b.symmetricAlgebraHomogeneous j s) (b.cohomologyTopBasis e m p)) =
      (b.symmetricAlgebraHomogeneous j).dualBasis (negativeExponentsEquivSym κ hj p)
        (b.symmetricAlgebraHomogeneous j s) := by
  -- the monomial basis vector indexed by `s` is the monomial `xᵈ` of its multiplicities
  let d := (Sym.equivFinsuppDegree κ j s).val
  have hd : d.degree = j := (Sym.equivFinsuppDegree κ j s).property
  have hs : b.symmetricAlgebraHomogeneous j s =
      ⟨b.symmetricAlgebra d, hd ▸ b.symmetricAlgebra_mem_homogeneousSubmodule d⟩ :=
    Subtype.ext ((_root_.SymmetricAlgebra.equivMvPolynomial b).injective (by
      rw [TauCeti.SymmetricAlgebra.equivMvPolynomial_symmetricAlgebraHomogeneous_apply,
        b.equivMvPolynomial_symmetricAlgebra_apply]))
  rw [dualBasis_apply_self, cohomologyTopTrace_apply b e (by omega) _ (negOneExponent (by omega)),
    hs, b.cohomologyTopBasis_repr_cohomologyMul e hd _
      (q := (negativeExponentsEquivSym κ hj).symm s) fun i ↦ ?_, repr_self, Finsupp.single_apply]
  · simp only [Equiv.eq_symm_apply, eq_comm]
  · simp [negOneExponent, d]

/-- The top cohomology pairing with values in `R` is perfect: it identifies the Laurent monomial
basis of `H^{n+1}(𝒪(m))` with the basis dual to the monomial basis of the forms. -/
private theorem bijective_cohomologyMul_flip_compr₂_cohomologyTopTrace {m : ℤ} {j : ℕ}
    (hj : (j : ℤ) = -m - Fintype.card κ) :
    Function.Bijective ((cohomologyMul (R := R) (M := M) m j (n + 1)).flip.compr₂
      (b.cohomologyTopTrace e (by omega)).toLinearMap) := by
  classical
  let B := b.symmetricAlgebraHomogeneous j
  suffices h : (cohomologyMul (R := R) (M := M) m j (n + 1)).flip.compr₂
      (b.cohomologyTopTrace e (by omega)).toLinearMap =
      ((b.cohomologyTopBasis e m).equiv B.dualBasis (negativeExponentsEquivSym κ hj)).toLinearMap by
    rw [h]
    exact LinearEquiv.bijective _
  refine (b.cohomologyTopBasis e m).ext fun p ↦ B.ext fun s ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, equiv_apply, LinearMap.compr₂_apply, LinearMap.flip_apply,
    LinearEquiv.coe_toLinearMap]
  exact b.cohomologyTopTrace_cohomologyMul_cohomologyTopBasis e hj p s

/-- **Duality for the top cohomology of projective space, with values in the base ring.** Let `M`
be a free `R`-module with a basis indexed by `κ` and ordered by `e : κ ≃ Fin (n + 2)`, so that
`Proj (Sym M)` is projective space of dimension `n + 1` over `R`, and let `j : ℕ` with
`j = -m - (n + 2)`. Sending a class `x` to the linear form `r ↦ tr(r · x)` on the forms `A_j` of
degree `j` is an isomorphism `H^{n+1}(𝒪(m)) ≃ₗ[R] (A_j)^∨`, over any commutative ring `R`
(Hartshorne, Theorem III.5.1(d); Stacks, Lemma 30.8.1 (01XT)). Here `tr` is the trace
`H^{n+1}(𝒪(-n - 2)) ≃ₗ[R] R` of `Module.Basis.cohomologyTopTrace`. -/
def cohomologyTopLinearEquivDual {m : ℤ} {j : ℕ} (hj : (j : ℤ) = -m - Fintype.card κ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[R] Module.Dual R (𝒜 j) :=
  LinearEquiv.ofBijective _ (b.bijective_cohomologyMul_flip_compr₂_cohomologyTopTrace e hj)

@[simp]
theorem cohomologyTopLinearEquivDual_apply_apply {m : ℤ} {j : ℕ}
    (hj : (j : ℤ) = -m - Fintype.card κ) (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1))
    (r : 𝒜 j) :
    b.cohomologyTopLinearEquivDual e hj x r =
      b.cohomologyTopTrace e (by omega) (cohomologyMul m j (n + 1) r x) :=
  (rfl)

/-- The duality `Module.Basis.cohomologyTopLinearEquivDual` sends the Laurent monomial `xᵖ` to the
coordinate function of the monomial `x^{-1 - p}` in the monomial basis of the forms. -/
@[simp]
theorem cohomologyTopLinearEquivDual_cohomologyTopBasis [DecidableEq κ] {m : ℤ} {j : ℕ}
    (hj : (j : ℤ) = -m - Fintype.card κ) (p : negativeExponents κ m) :
    b.cohomologyTopLinearEquivDual e hj (b.cohomologyTopBasis e m p) =
      (b.symmetricAlgebraHomogeneous j).dualBasis (negativeExponentsEquivSym κ hj p) :=
  (b.symmetricAlgebraHomogeneous j).ext fun s ↦ by
    rw [cohomologyTopLinearEquivDual_apply_apply,
      cohomologyTopTrace_cohomologyMul_cohomologyTopBasis]

include b in
/-- **The top cohomology of projective space is dual to the forms.** Let `M` be a free `R`-module
with a basis indexed by `κ` of cardinality `n + 2`, so that `Proj (Sym M)` is projective space of
dimension `n + 1` over `R`, and let `j : ℕ` with `j = -m - (n + 2)`. Multiplication by forms of
degree `j` identifies `H^{n+1}(𝒪(m))` with the `R`-linear maps from the forms `A_j` of degree `j`
to `H^{n+1}(𝒪(m + j)) = H^{n+1}(𝒪(-n - 2))`, which is free of rank one: the pairing
`A_j × H^{n+1}(𝒪(m)) → H^{n+1}(𝒪(-n - 2))` is perfect, over any commutative ring `R`
(Hartshorne, Theorem III.5.1(d)). -/
theorem bijective_cohomologyMul_flip {j : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ}
    (hj : (j : ℤ) = -m - Fintype.card κ) :
    Function.Bijective (cohomologyMul (R := R) (M := M) m j (n + 1)).flip := by
  let e := Fintype.equivFinOfCardEq hn
  let tr := b.cohomologyTopTrace e (by omega : m + j = -Fintype.card κ)
  have h : (cohomologyMul (R := R) (M := M) m j (n + 1)).flip =
      ((b.cohomologyTopLinearEquivDual e hj).trans (LinearEquiv.congrRight tr).symm).toLinearMap :=
    LinearMap.ext fun x ↦ LinearMap.ext fun r ↦ by
      rw [LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.congrRight_symm_apply_apply, cohomologyTopLinearEquivDual_apply_apply,
        LinearEquiv.symm_apply_apply]
  rw [h]
  exact LinearEquiv.bijective _

include b in
/-- **Duality for the top cohomology of projective space**, as an `R`-linear isomorphism
`H^{n+1}(𝒪(m)) ≃ₗ[R] (A_j →ₗ[R] H^{n+1}(𝒪(m + j)))` for `j = -m - (n + 2)`, sending a class `x`
to `r ↦ cohomologyMul m j (n + 1) r x`; see `Module.Basis.bijective_cohomologyMul_flip`. -/
def cohomologyTopLinearEquivLinearMap {j : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ}
    (hj : (j : ℤ) = -m - Fintype.card κ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[R]
      (𝒜 j →ₗ[R] Cohomology (Proj.twistingSheaf 𝒜 (m + j)) (n + 1)) :=
  LinearEquiv.ofBijective _ (b.bijective_cohomologyMul_flip hn hj)

@[simp]
theorem cohomologyTopLinearEquivLinearMap_apply_apply {j : ℕ} (hn : Fintype.card κ = n + 2)
    {m : ℤ} (hj : (j : ℤ) = -m - Fintype.card κ) (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1))
    (r : 𝒜 j) : b.cohomologyTopLinearEquivLinearMap hn hj x r = cohomologyMul m j (n + 1) r x :=
  (rfl)

end Module.Basis
