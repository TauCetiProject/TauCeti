/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.MulSection
import all TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-!
# Duality for the top cohomology of the twisting sheaves on projective space

Let `M` be a free `R`-module with a basis `x₀, …, x_{n+1}`, so that `Proj (Sym M)` is projective
space `ℙ^{n+1}_R` over an arbitrary commutative ring `R`, and write `A_j` for the forms of degree
`j`, which are the global sections of `𝒪(j)`
(`TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafLinearEquiv`). Multiplication by the global
section `r / 1` of `𝒪(j)` makes the cohomology of the twisting sheaves a graded module over `Sym M`:
for all `m`, `j` and `q` it gives an `R`-bilinear map `A_j × Hᵠ(𝒪(m)) → Hᵠ(𝒪(m + j))`
(`TauCeti.SymmetricAlgebra.cohomologyMul`).

In the top degree `q = n + 1` and for `m + j = -n - 2` this pairing is perfect
(`Module.Basis.bijective_cohomologyMul_flip`): it identifies `H^{n+1}(𝒪(m))` with the `R`-linear
maps `A_j → H^{n+1}(𝒪(-n - 2))` (`Module.Basis.cohomologyTopLinearEquivLinearMap`), and
`H^{n+1}(𝒪(-n - 2))` is free of rank one
(`Module.Basis.nonempty_linearEquiv_cohomology_top_twistingSheaf_neg_card`). This is the duality
of Hartshorne, Theorem III.5.1(d), and identifies the top cohomology with the dual of the forms
canonically up to the choice of a generator of `H^{n+1}(𝒪(-n - 2))`.

The proof computes multiplication by a monomial `xᵈ` in the Čech description of the top cohomology
used for `Module.Basis.nonempty_linearEquiv_cohomology_top_twistingSheaf`: on the Laurent
polynomials over the standard charts it adds `d` to the exponents, so in the basis of Laurent
monomials `xᵉ` with all exponents negative it sends `xᵉ` to `x^{e + d}` when all exponents of
`e + d` are still negative and to zero otherwise. In degree `-n - 2` the only such monomial is
`x^{(-1, …, -1)}`, so `xᵈ` pairs the Laurent monomial `xᵉ` with `1` exactly when `e = -1 - d`, and
the pairing matrix in the monomial bases is the identity.

## Main definitions

* `TauCeti.SymmetricAlgebra.cohomologyMul`: the `R`-bilinear multiplication
  `A_j × Hᵠ(𝒪(m)) → Hᵠ(𝒪(m + j))` on `Proj (Sym M)`.
* `Module.Basis.cohomologyTopLinearEquivLinearMap`: for `j = -m - n - 2`, the isomorphism
  `H^{n+1}(𝒪(m)) ≃ₗ[R] (A_j →ₗ[R] H^{n+1}(𝒪(m + j)))` on `ℙ^{n+1}_R`.

## Main results

* `Module.Basis.bijective_cohomologyMul_flip`: the top cohomology pairing is perfect.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.1(d).
* [Stacks, Lemma 30.8.1 (01XT)](https://stacks.math.columbia.edu/tag/01XT)
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.SymmetricAlgebra

open _root_.AlgebraicGeometry Limits Opposite OrderDual TauCeti.CategoryTheory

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
    laurentPresheaf (R := R) (κ := κ) m ⟶ laurentPresheaf (R := R) (m + j) where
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

/-- The comparison of the cohomology of `𝒪(m)` with the Čech cohomology of the Laurent
polynomials carries multiplication by `xᵈ` to the shift of exponents by `d`. -/
private lemma cohomologyIsoHomologyLaurentCech_naturality (q : ℕ) :
    AddCommGrpCat.ofHom (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        (mulMonomial b m d hd) q).toAddMonoidHom ≫
        (cohomologyIsoHomologyLaurentCech b (m + j) q).hom =
      (cohomologyIsoHomologyLaurentCech b m q).hom ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor (coordCover κ)).map (laurentShift m d hd)) q := by
  have := isIso_cechComplexFunctor_map_laurentToSections b m
  have := isIso_cechComplexFunctor_map_laurentToSections b (m + j)
  have h₁ : AddCommGrpCat.ofHom (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        (mulMonomial b m d hd) q).toAddMonoidHom ≫
      (lerayIso b (m + j) q).inv = (lerayIso b m q).inv ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor (chartCover b)).map
          ((SheafOfModules.toSheaf _).map (mulMonomial b m d hd)).hom) q := by
    have hφ : AddCommGrpCat.ofHom (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜)
        (mulMonomial b m d hd) q).toAddMonoidHom =
        (cohomologyFunctor (Proj 𝒜) q).map (mulMonomial b m d hd) :=
      AddCommGrpCat.ext fun x ↦ Scheme.Modules.cohomologyMapBaseLinear_apply R _ _ q x
    rw [hφ]
    refine (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 ?_).trans (Category.assoc _ _ _).symm)
    exact (Scheme.Modules.homologyMap_comp_homologyCechComplexIsoCohomology_hom (chartCover b)
      (isAffineOpen_inf_chartCover b) (iSup_chartCover b) (mulMonomial b m d hd) q).symm
  have h₂ : HomologicalComplex.homologyMap ((cechComplexFunctor (chartCover b)).map
        ((SheafOfModules.toSheaf _).map (mulMonomial b m d hd)).hom) q ≫
        HomologicalComplex.homologyMap (cechCompIso b (m + j)).hom q =
      HomologicalComplex.homologyMap (cechCompIso b m).hom q ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor (coordCover κ)).map
          (Functor.whiskerLeft (chartFunctor b).op
            ((SheafOfModules.toSheaf _).map (mulMonomial b m d hd)).hom)) q := by
    rw [← HomologicalComplex.homologyMap_comp, cechComplexFunctor_map_comp_cechComplexCompIso_hom,
      HomologicalComplex.homologyMap_comp]
  have h₃ : HomologicalComplex.homologyMap ((cechComplexFunctor (coordCover κ)).map
        (Functor.whiskerLeft (chartFunctor b).op
          ((SheafOfModules.toSheaf _).map (mulMonomial b m d hd)).hom)) q ≫
        (HomologicalComplex.homologyMapIso
          (asIso ((cechComplexFunctor (coordCover κ)).map (laurentToSections b (m + j)))) q).inv =
      (HomologicalComplex.homologyMapIso
          (asIso ((cechComplexFunctor (coordCover κ)).map (laurentToSections b m))) q).inv ≫
        HomologicalComplex.homologyMap
          ((cechComplexFunctor (coordCover κ)).map (laurentShift m d hd)) q := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, HomologicalComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMapIso_hom, asIso_hom, asIso_hom,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp, laurentShift_comp_laurentToSections]
  simp only [cohomologyIsoHomologyLaurentCech, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_hom, Category.assoc]
  -- the cohomology groups appear both as objects `AddCommGrpCat.of (Cohomology _ q)` and as values
  -- of the cohomology functor, so the composites only match up to unfolding
  erw [← Category.assoc _ (lerayIso b (m + j) q).inv, h₁, Category.assoc,
    ← Category.assoc (HomologicalComplex.homologyMap _ q), h₂, Category.assoc, h₃]

private lemma cohomologyIsoHomologyLaurentCech_hom_mulMonomial (q : ℕ)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) q) :
    (cohomologyIsoHomologyLaurentCech b (m + j) q).hom
        (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜) (mulMonomial b m d hd) q x) =
      HomologicalComplex.homologyMap ((cechComplexFunctor (coordCover κ)).map
        (laurentShift m d hd)) q ((cohomologyIsoHomologyLaurentCech b m q).hom x) := by
  exact ConcreteCategory.congr_hom (cohomologyIsoHomologyLaurentCech_naturality b m d hd q) x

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
    (y : (laurentCech (R := R) (κ := κ) m).homology (n + 1)) :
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
      (cechComplexFunctor_map_f_π (coordCover κ) (laurentPresheaf (R := R) (κ := κ) m)
        (laurentShift m d hd) (n + 1) e.symm) x)).trans ?_
    exact negPart_mapDomain_addExponent m hd _
  have hcomm : (cechComplexFunctor (coordCover κ)).map (laurentShift m d hd) ≫
      toTop (m + j) e = toTop m e ≫
        (HomologicalComplex.single _ (ComplexShape.up ℕ) (n + 1)).map ρ := by
    ext : 1
    simp only [HomologicalComplex.comp_f, toTop, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hco]
  have h : HomologicalComplex.homologyMap
      ((cechComplexFunctor (coordCover κ)).map (laurentShift m d hd)) (n + 1) ≫
        (topHomologyIso (m + j) e).hom = (topHomologyIso m e).hom ≫ ρ := by
    simp only [topHomologyIso, ← Category.assoc, ← HomologicalComplex.homologyMap_comp, hcomm]
    simp only [HomologicalComplex.homologyMap_comp, Category.assoc,
      HomologicalComplex.singleObjHomologySelfIso_hom_naturality]
  exact ConcreteCategory.congr_hom h y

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

omit [DecidableEq κ] in
include b e in
/-- The top cohomology pairing for an index type in the universe of the ring: in coordinates it
pairs the Laurent monomial `xᵉ` with the monomial `x^{-1 - e}`. -/
private theorem bijective_cohomologyMul_flip_aux (hj : (j : ℤ) = -m - Fintype.card κ) :
    Function.Bijective (cohomologyMul (R := R) (M := M) m j (n + 1)).flip := by
  classical
  have hm : m + j = -(Fintype.card κ : ℤ) := by omega
  have := subsingleton_negativeExponents (κ := κ) hm
  let p₀ : negativeExponents κ (m + j) :=
    ⟨fun _ ↦ -1, mem_negativeExponents.2 ⟨by simp [hm], fun _ ↦ by omega⟩⟩
  let B := b.symmetricAlgebraHomogeneous j
  let ε : R ≃ₗ[R] Cohomology (Proj.twistingSheaf 𝒜 (m + j)) (n + 1) :=
    (Finsupp.uniqueLinearEquiv R R p₀).symm ≪≫ₗ
      (cohomologyTopLinearEquivAux b (m + j) e).symm
  let L := cohomologyTopLinearEquivAux b m e ≪≫ₗ
    Finsupp.domLCongr (negativeExponentsEquivSym κ hj) ≪≫ₗ
    Finsupp.linearEquivFunOnFinite R R (Sym κ j) ≪≫ₗ LinearEquiv.piCongrRight (fun _ ↦ ε) ≪≫ₗ
    B.constr R
  suffices h : (cohomologyMul m j (n + 1)).flip = L.toLinearMap by
    rw [h]
    exact L.bijective
  refine LinearMap.ext fun x ↦ B.ext fun s ↦ ?_
  -- the monomial basis vector indexed by `s` is the monomial `xᵈ` of its multiplicities
  let d := (Sym.equivFinsuppDegree κ j s).val
  have hd : d.degree = j := (Sym.equivFinsuppDegree κ j s).property
  have hBs : B s = monomialForm b d hd :=
    Subtype.ext ((_root_.SymmetricAlgebra.equivMvPolynomial b).injective (by
      rw [equivMvPolynomial_symmetricAlgebraHomogeneous_apply,
        b.equivMvPolynomial_symmetricAlgebra_apply]))
  rw [LinearMap.flip_apply, cohomologyMul_apply_apply]
  simp only [L, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, Module.Basis.constr_basis,
    LinearEquiv.piCongrRight_apply, Finsupp.linearEquivFunOnFinite_apply,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rw [hBs]
  apply (cohomologyTopLinearEquivAux b (m + j) e).injective
  rw [cohomologyTopLinearEquivAux_mulMonomial b m hd e x]
  simp only [ε, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  ext p
  rw [Finsupp.uniqueLinearEquiv_symm_apply_apply, negShift_apply m hd]
  congr 1
  refine Subtype.ext (funext fun i ↦ ?_)
  -- the exponent built by `negShift_apply` is `p - d`, given as a function under a subtype
  change p.val i - (d i : ℤ) = _
  rw [negativeExponentsEquivSym_symm_apply_coe, eq_neg_one_of_mem_negativeExponents hm p.property]
  simp only [d, Sym.coe_equivFinsuppDegree_apply, Multiset.toFinsupp_apply]

end TopComparison

end TauCeti.SymmetricAlgebra

namespace Module.Basis

open _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (cohomologyMul)

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- **The top cohomology of projective space is dual to the forms.** Let `M` be a free `R`-module
with a basis indexed by `κ` of cardinality `n + 2`, so that `Proj (Sym M)` is projective space of
dimension `n + 1` over `R`, and let `j : ℕ` with `j = -m - (n + 2)`. Multiplication by forms of
degree `j` identifies `H^{n+1}(𝒪(m))` with the `R`-linear maps from the forms `A_j` of degree `j`
to `H^{n+1}(𝒪(m + j)) = H^{n+1}(𝒪(-n - 2))`, which is free of rank one: the pairing
`A_j × H^{n+1}(𝒪(m)) → H^{n+1}(𝒪(-n - 2))` is perfect, over any commutative ring `R`
(Hartshorne, Theorem III.5.1(d)). -/
theorem bijective_cohomologyMul_flip {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    {n j : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ} (hj : (j : ℤ) = -m - Fintype.card κ) :
    Function.Bijective (cohomologyMul (R := R) (M := M) m j (n + 1)).flip := by
  classical
  -- reindexing by `ULift (Fin n)` puts the index type in the universe of the ring
  let e₀ : κ ≃ ULift.{u} (Fin (Fintype.card κ)) := (Fintype.equivFin κ).trans Equiv.ulift.symm
  exact TauCeti.SymmetricAlgebra.bijective_cohomologyMul_flip_aux (b.reindex e₀) m
    (Equiv.ulift.trans (finCongr hn)) (by simpa using hj)

/-- **Duality for the top cohomology of projective space**, as an `R`-linear isomorphism
`H^{n+1}(𝒪(m)) ≃ₗ[R] (A_j →ₗ[R] H^{n+1}(𝒪(m + j)))` for `j = -m - (n + 2)`, sending a class `x`
to `r ↦ cohomologyMul m j (n + 1) r x`; see `Module.Basis.bijective_cohomologyMul_flip`. -/
def cohomologyTopLinearEquivLinearMap {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    {n j : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ} (hj : (j : ℤ) = -m - Fintype.card κ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[R]
      (𝒜 j →ₗ[R] Cohomology (Proj.twistingSheaf 𝒜 (m + j)) (n + 1)) :=
  LinearEquiv.ofBijective _ (b.bijective_cohomologyMul_flip hn hj)

@[simp]
theorem cohomologyTopLinearEquivLinearMap_apply_apply {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) {n j : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ}
    (hj : (j : ℤ) = -m - Fintype.card κ) (x : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1))
    (r : 𝒜 j) : b.cohomologyTopLinearEquivLinearMap hn hj x r = cohomologyMul m j (n + 1) r x :=
  (rfl)

end Module.Basis
