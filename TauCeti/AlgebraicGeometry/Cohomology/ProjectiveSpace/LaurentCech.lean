/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import TauCeti.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.MayerVietoris
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TupleSign

/-!
# Čech cohomology of homogeneous Laurent polynomials

On a set of coordinates `S`, take the finitely supported sums of monomials of degree `m`
whose negative exponents occur only in `S`. Inclusions of coordinate sets give a presheaf.
This file computes its Čech cohomology for the cover by single coordinates. Write `n + 1` for the
number of coordinates when the index type is nonempty.

This presheaf is the direct sum, over the sets `T` of coordinates, of the parts spanned by the
monomials `xᵉ` whose set of negative exponents is exactly `T`. For `T` missing a coordinate `c`,
the part indexed by `T` does not change when `S` is replaced by `S ∪ {c}`; its Čech complex is
therefore that of a presheaf restricted to the chart of `c`, which is a member of the cover, and it
is exact in positive degrees (`TauCeti.CategoryTheory.quasiIso_cechAugmentation_prod_of_hom`). The
part indexed by `T = κ` is zero on a set `S` of fewer than `n + 1` coordinates, so it contributes
nothing to the Čech complex in degrees `q < n`, and it vanishes altogether when `m > -n - 1`,
because a monomial with all exponents negative has degree at most `-n - 1`.

Suppose the top degree `n` is positive, so there are at least two coordinates. Only the part
indexed by `T = κ` contributes in degree `n`. It vanishes on every tuple of `n + 1` coordinates
that is not a permutation of all of them.
Its Čech cohomology in degree `n` consists of its cocycles, which are alternating functions on the
orderings of the coordinates: the cocycle condition at a tuple repeating one entry two places later
changes the sign under an adjacent transposition. Such a cocycle is determined by its value at one
ordering, and conversely every value is attained, by the cocycle `a ↦ det(Pₐ) xᵉ`, where `Pₐ` is
the matrix of the tuple `a` whose rows are standard basis vectors. Its cocycle condition is the
expansion along the first column of a matrix whose first column is the sum of the others.

## Main results

* `TauCeti.SymmetricAlgebra.LaurentCech.isZero_homology` gives vanishing in
  intermediate degrees and in positive degrees for twists `m > -card κ`.
* `TauCeti.SymmetricAlgebra.LaurentCech.topHomologyIso` identifies the top positive cohomology
  with the free module on `TauCeti.SymmetricAlgebra.negativeExponents` as an additive group.
  `TauCeti.SymmetricAlgebra.LaurentCech.topHomologyIso_hom_smul` describes its scalar action.

## References

* [Stacks Project, Lemma 30.8.1](https://stacks.math.columbia.edu/tag/01XS)
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.SymmetricAlgebra

universe u

/-! ### Laurent monomials with all exponents negative -/

/-- The exponents `e : κ → ℤ` of total degree `m` whose entries are all negative. When `κ` has at
least two elements, the top cohomology of `𝒪(m)` on projective space with homogeneous coordinates
indexed by `κ` is isomorphic to the free module on the Laurent monomials `xᵉ` with these
exponents. -/
def negativeExponents (κ : Type*) [Fintype κ] (m : ℤ) : Set (κ → ℤ) :=
  {e | ∑ i, e i = m ∧ ∀ i, e i < 0}

@[simp]
theorem mem_negativeExponents {κ : Type*} [Fintype κ] {m : ℤ} {e : κ → ℤ} :
    e ∈ negativeExponents κ m ↔ ∑ i, e i = m ∧ ∀ i, e i < 0 :=
  Iff.rfl

/-- There are finitely many exponents of a given degree with all entries negative, since each
entry lies between the degree and `-1`. -/
instance (κ : Type*) [Fintype κ] (m : ℤ) : Finite (negativeExponents κ m) := by
  refine Set.Finite.to_subtype ((Set.Finite.pi (t := fun _ : κ ↦ Set.Icc m (-1))
    fun _ ↦ Set.finite_Icc _ _).subset ?_)
  classical
  rintro e ⟨hsum, hneg⟩ i -
  refine ⟨?_, by have := hneg i; omega⟩
  have : ∑ j ∈ Finset.univ.erase i, e j ≤ 0 := Finset.sum_nonpos fun j _ ↦ (hneg j).le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  omega

/-- Reindexing the coordinates identifies the exponents of degree `m` with all entries
negative. -/
def negativeExponentsCongr {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ ≃ κ') (m : ℤ) :
    negativeExponents κ m ≃ negativeExponents κ' m :=
  (e.arrowCongr (Equiv.refl ℤ)).subtypeEquiv fun x ↦ and_congr
    (by simp [Equiv.sum_comp e.symm x])
    ⟨fun h i ↦ h _, fun h i ↦ by simpa using h (e i)⟩

/-- `negativeExponentsCongr e m` transports coordinates along `e.symm`. -/
@[simp]
theorem coe_negativeExponentsCongr_apply_apply {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : κ ≃ κ') (m : ℤ) (x : negativeExponents κ m) (i : κ') :
    (negativeExponentsCongr e m x : κ' → ℤ) i = (x : κ → ℤ) (e.symm i) := by
  unfold negativeExponentsCongr
  rfl

/-- The inverse of `negativeExponentsCongr e m` transports coordinates along `e`. -/
@[simp]
theorem coe_negativeExponentsCongr_symm_apply_apply {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : κ ≃ κ') (m : ℤ) (x : negativeExponents κ' m) (i : κ) :
    ((negativeExponentsCongr e m).symm x : κ → ℤ) i = (x : κ' → ℤ) (e i) := by
  unfold negativeExponentsCongr
  rfl

namespace LaurentCech

section Exponents

variable {κ : Type*} [Fintype κ]

/-- The coordinates in which a Laurent exponent is negative. -/
def negSupport (e : κ → ℤ) : Finset κ := {i | e i < 0}

@[simp]
lemma mem_negSupport {e : κ → ℤ} {i : κ} : i ∈ negSupport e ↔ e i < 0 := by
  simp [negSupport]

/-- The Laurent exponents of total degree `m` which are negative only in coordinates of `S`: the
monomials of degree `m` of the localization at the product of the coordinates in `S`. -/
def chartExponents (m : ℤ) (S : Finset κ) : Set (κ → ℤ) :=
  {e | ∑ i, e i = m ∧ negSupport e ⊆ S}

/-- An exponent occurs on a chart exactly when it has degree `m` and every coordinate
with negative exponent is inverted on that chart. -/
@[simp]
lemma mem_chartExponents {m : ℤ} {S : Finset κ} {e : κ → ℤ} :
    e ∈ chartExponents m S ↔ ∑ i, e i = m ∧ negSupport e ⊆ S :=
  Iff.rfl

instance [DecidableEq κ] (m : ℤ) (S : Finset κ) : DecidablePred (· ∈ chartExponents m S) :=
  fun e ↦ decidable_of_iff (∑ i, e i = m ∧ ∀ i, e i < 0 → i ∈ S) (by
    simp only [mem_chartExponents, Finset.subset_iff, mem_negSupport])

/-- Enlarging the set of inverted coordinates allows more Laurent exponents. -/
lemma chartExponents_mono {m : ℤ} {S S' : Finset κ} (h : S ⊆ S') :
    chartExponents m S ⊆ chartExponents m S' :=
  fun _ he ↦ ⟨he.1, he.2.trans h⟩

end Exponents

/-- The singleton coordinate set `{i}`, viewed in `(Finset κ)ᵒᵈ` as the index of the `i`-th
chart. -/
abbrev coordCover (κ : Type*) (i : κ) : (Finset κ)ᵒᵈ := OrderDual.toDual {i}

/-! ### The Čech complex of Laurent polynomials -/

section Complex

open Limits Opposite OrderDual TauCeti.CategoryTheory

variable {R : Type u} [Ring R] {κ : Type u} [Fintype κ] (m : ℤ)

/-- The Laurent polynomials of degree `m` whose monomials are negative only in coordinates of `S`,
as a presheaf on the finite sets of coordinates ordered by reverse inclusion. -/
@[expose] def presheaf : ((Finset κ)ᵒᵈ)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (Finsupp.supported R R (chartExponents m (ofDual S.unop)))
  map f := AddCommGrpCat.ofHom (Submodule.inclusion
    (Finsupp.supported_mono (chartExponents_mono (leOfHom f.unop)))).toAddMonoidHom

/-- Restriction in `presheaf` acts as the identity on underlying Laurent polynomials. -/
@[simp]
lemma val_presheaf_map {S S' : ((Finset κ)ᵒᵈ)ᵒᵖ} (f : S ⟶ S')
    (x : (presheaf (R := R) m).obj S) :
    ((presheaf m).map f x).val = x.val :=
  (rfl)

/-- Multiplication by `r` on Laurent polynomials. -/
def smul (r : R) :
    presheaf (R := R) (κ := κ) m ⟶ presheaf (R := R) m where
  app _ := AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom _ r)
  naturality S _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    fun x : Finsupp.supported R R (chartExponents m (ofDual S.unop)) ↦
      (map_smul (Submodule.inclusion (Finsupp.supported_mono
        (chartExponents_mono (leOfHom f.unop)))) r x).symm)

/-- The scalar endomorphism acts on each chart by multiplication on its Laurent polynomials. -/
@[simp]
lemma val_smul_app_apply (r : R) (S : ((Finset κ)ᵒᵈ)ᵒᵖ)
    (x : (presheaf (R := R) m).obj S) :
    ((smul m r).app S x).val = r • x.val :=
  (rfl)

variable [DecidableEq κ]

/-- The Čech complex of Laurent polynomials for the cover of the standard charts. -/
abbrev complex : CochainComplex AddCommGrpCat.{u} ℕ :=
  (cechComplexFunctor (coordCover κ)).obj (presheaf (R := R) (κ := κ) m)

variable {S : Type u} [Ring S]

/-- An additive map on coefficients takes Laurent polynomials over each chart to Laurent
polynomials with the same permitted exponents over the new coefficient ring. -/
def mapCoefficientsPresheaf (f : R →+ S) :
    presheaf (R := R) (κ := κ) m ⟶ presheaf (R := S) m where
  app W :=
    let exponents := chartExponents m (ofDual W.unop)
    AddCommGrpCat.ofHom (((Finsupp.mapRange.addMonoidHom f).comp
      (Finsupp.supported R R exponents).subtype.toAddMonoidHom).codRestrict
        (Finsupp.supported S S exponents) fun x ↦
      (Finsupp.mem_supported S _).2 fun _ hi ↦
        (Finsupp.mem_supported R _).1 x.property
          (Finsupp.support_mapRange (hf := map_zero f) hi))
  naturality _ _ _ := AddCommGrpCat.ext fun _ ↦ Subtype.ext rfl

omit [DecidableEq κ] in
/-- Changing coefficients on a chart acts coefficientwise. -/
@[simp]
theorem val_mapCoefficientsPresheaf_app (f : R →+ S) (W : ((Finset κ)ᵒᵈ)ᵒᵖ)
    (x : (presheaf (R := R) m).obj W) :
    ((mapCoefficientsPresheaf m f).app W x).val = Finsupp.mapRange f (map_zero f) x.val :=
  (rfl)

/-- The map of Laurent Čech complexes induced by changing coefficients on every chart. -/
def mapCoefficients (f : R →+ S) :
    complex (R := R) (κ := κ) m ⟶ complex (R := S) (κ := κ) m :=
  (cechComplexFunctor (coordCover κ)).map (mapCoefficientsPresheaf m (κ := κ) f)

/-- The coefficient map on the Laurent complex is the Čech functor applied to the coefficient
map on chart sections. -/
theorem mapCoefficients_def (f : R →+ S) :
    mapCoefficients m (κ := κ) f =
      (cechComplexFunctor (coordCover κ)).map (mapCoefficientsPresheaf m (κ := κ) f) :=
  (rfl)

/-- Changing coefficients commutes with taking the component on a chart intersection. -/
@[reassoc]
theorem mapCoefficients_f_π (f : R →+ S) (q : ℕ) (a : Fin (q + 1) → κ) :
    (mapCoefficients m (κ := κ) f).f q ≫
        Pi.π (fun a : Fin (q + 1) → κ ↦
          (presheaf (R := S) m).obj (op (∏ᶜ fun j ↦ coordCover κ (a j)))) a =
      Pi.π (fun a : Fin (q + 1) → κ ↦
          (presheaf (R := R) m).obj (op (∏ᶜ fun j ↦ coordCover κ (a j)))) a ≫
        (mapCoefficientsPresheaf m f).app (op (∏ᶜ fun j ↦ coordCover κ (a j))) :=
  cechComplexFunctor_map_f_π _ _ _ q a

/-- The factor indexed by `a` of a Čech cochain of Laurent polynomials. -/
private abbrev cechπ {q : ℕ} (a : Fin (q + 1) → κ) :
    (complex (R := R) (κ := κ) m).X q ⟶
      (presheaf (R := R) m).obj (op (∏ᶜ fun j ↦ coordCover κ (a j))) :=
  Pi.π _ a

/-- The Čech differential of Laurent polynomials is the alternating sum of the factors indexed by
the faces, since restriction of Laurent polynomials is an inclusion. -/
private lemma val_cechπ_d (q : ℕ) (k : Fin (q + 2) → κ)
    (x : (complex (R := R) (κ := κ) m).X q) :
    (cechπ m k ((complex m).d q (q + 1) x)).val =
      ∑ p : Fin (q + 2), (-1 : ℤ) ^ (p : ℕ) • (cechπ m (k ∘ p.succAbove) x).val := by
  have h := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_π
    (coordCover κ) (presheaf (R := R) m) q k) x
  refine (congrArg Subtype.val (h.trans ((DFunLike.congr_fun
    (map_sum AddCommGrpCat.homAddEquiv _ _) x).trans
      (AddMonoidHom.finsetSum_apply _ _ x)))).trans ?_
  let ι := (Finsupp.supported R R
    (chartExponents m (ofDual (∏ᶜ fun j ↦ coordCover κ (k j))))).subtype.toAddMonoidHom
  refine (map_sum ι _ _).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  let f := (Pi.lift fun j ↦ Pi.π (fun j ↦ coordCover κ (k j)) (p.succAbove j)).op
  have hzsmul : (AddCommGrpCat.homAddEquiv
      ((-1 : ℤ) ^ (p : ℕ) • (cechπ m (k ∘ p.succAbove) ≫ (presheaf m).map f))) x =
      (-1 : ℤ) ^ (p : ℕ) • (presheaf m).map f (cechπ m (k ∘ p.succAbove) x) := by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, AddCommGrpCat.homAddEquiv_apply,
      ConcreteCategory.comp_apply]
  exact (congrArg ι hzsmul).trans ((map_zsmul ι _ _).trans
    (congrArg ((-1 : ℤ) ^ (p : ℕ) • ·) (val_presheaf_map m f _)))

/-! #### Splitting Laurent polynomials by negative support -/

/-- The projection onto the Laurent monomials with negative support exactly `T`. -/
private def negSupportProj (T : Finset κ) :
    presheaf (R := R) (κ := κ) m ⟶ presheaf (R := R) (κ := κ) m where
  app _ := AddCommGrpCat.ofHom
    (LinearMap.toAddMonoidHom (Finsupp.filterSupported (negSupport · = T) fun _ he _ ↦ he))
  -- restriction is an inclusion, so both composites filter the same Laurent polynomial
  naturality _ _ f := AddCommGrpCat.hom_ext (congrArg LinearMap.toAddMonoidHom
    ((Finsupp.filterSupported_comp_inclusion (negSupport · = T)
      (chartExponents_mono (leOfHom f.unop)) fun _ he _ ↦ he).trans
      (Finsupp.inclusion_comp_filterSupported (negSupport · = T) (fun _ he _ ↦ he)
        (chartExponents_mono (leOfHom f.unop))).symm))

private lemma sum_negSupportProj :
    ∑ T : Finset κ, negSupportProj (R := R) (κ := κ) m T = 𝟙 _ := by
  refine NatTrans.ext (funext fun S ↦ ?_)
  rw [NatTrans.app_sum, NatTrans.id_app]
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ ?_)
  -- a morphism of abelian groups acts through `AddCommGrpCat.homAddEquiv`, which is additive
  change AddCommGrpCat.homAddEquiv (∑ T : Finset κ, (negSupportProj (R := R) m T).app S) f = f
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  exact Finsupp.sum_filterSupported_eq negSupport f

/-- Restriction of Laurent polynomials to the intersection with the chart of `c`. -/
private def restrictToChart (c : κ) :
    presheaf (R := R) (κ := κ) m ⟶
      (prod.functor.obj (coordCover κ c)).op ⋙ presheaf (R := R) (κ := κ) m where
  app S := (presheaf m).map (prod.snd : coordCover κ c ⨯ S.unop ⟶ S.unop).op
  naturality _ _ f := by
    simp only [Functor.comp_map, Functor.op_map, ← Functor.map_comp]
    exact congrArg (presheaf m).map (Quiver.Hom.op_inj.eq_iff.2 (Subsingleton.elim _ _))

/-- A Laurent monomial with negative support `T` which is negative only in coordinates of
`{c} ∪ S`, for a coordinate `c ∉ T`, is negative only in coordinates of `S`. -/
private lemma mem_chartExponents_of_subset_union {c : κ} {T : Finset κ} (hc : c ∉ T)
    {S S' : Finset κ} (h : S' ⊆ {c} ∪ S) :
    ∀ e ∈ chartExponents m S', negSupport e = T → e ∈ chartExponents m S :=
  fun e he heT ↦ ⟨he.1, fun i hi ↦ by
    have hi' := Finset.mem_union.1 (h (he.2 hi))
    rw [Finset.mem_singleton] at hi'
    exact hi'.resolve_left fun h ↦ hc (h ▸ heT ▸ hi)⟩

/-- On the monomials with negative support `T`, a Laurent polynomial on the intersection with the
chart of a coordinate `c ∉ T` is already a Laurent polynomial on the original chart. -/
private def extendFromChart {c : κ} {T : Finset κ} (hc : c ∉ T) :
    (prod.functor.obj (coordCover κ c)).op ⋙ presheaf (R := R) (κ := κ) m ⟶
      presheaf (R := R) (κ := κ) m where
  -- a binary product of finite sets of coordinates is their union
  app S := AddCommGrpCat.ofHom (LinearMap.toAddMonoidHom (Finsupp.filterSupported (negSupport · = T)
    (mem_chartExponents_of_subset_union m hc
      (CompleteLattice.prod_eq_inf (coordCover κ c) S.unop).ge)))
  -- restriction is an inclusion, so both composites filter the same Laurent polynomial
  naturality X Y f := AddCommGrpCat.hom_ext (congrArg LinearMap.toAddMonoidHom
    ((Finsupp.filterSupported_comp_inclusion (negSupport · = T)
      (chartExponents_mono (leOfHom ((prod.functor.obj (coordCover κ c)).map f.unop)))
      (mem_chartExponents_of_subset_union m hc
        (CompleteLattice.prod_eq_inf (coordCover κ c) Y.unop).ge)).trans
      (Finsupp.inclusion_comp_filterSupported (negSupport · = T)
        (mem_chartExponents_of_subset_union m hc
          (CompleteLattice.prod_eq_inf (coordCover κ c) X.unop).ge)
        (chartExponents_mono (leOfHom f.unop))).symm))

private lemma restrictToChart_comp_extendFromChart {c : κ} {T : Finset κ} (hc : c ∉ T) :
    restrictToChart (R := R) (κ := κ) m c ≫ extendFromChart (R := R) m hc =
      negSupportProj (R := R) m T :=
  -- restriction is an inclusion and both sides filter the same Laurent polynomial
  NatTrans.ext (funext fun S ↦ AddCommGrpCat.hom_ext (congrArg LinearMap.toAddMonoidHom
    (Finsupp.filterSupported_comp_inclusion (negSupport · = T)
      (chartExponents_mono (leOfHom (prod.snd : coordCover κ c ⨯ S.unop ⟶ S.unop)))
      (mem_chartExponents_of_subset_union m hc
        (CompleteLattice.prod_eq_inf (coordCover κ c) S.unop).ge))))

/-! #### Vanishing of the Čech cohomology -/

/-- The monomials with negative support `T ∌ c` contribute nothing to Čech cohomology in positive
degrees: they come from the chart of `c`, on which the cover has a member equal to the whole
chart. -/
private lemma homologyMap_negSupportProj_of_notMem {c : κ} {T : Finset κ} (hc : c ∉ T) (q : ℕ) :
    HomologicalComplex.homologyMap
      ((cechComplexFunctor (coordCover κ)).map (negSupportProj (R := R) m T)) (q + 1) = 0 := by
  have hex := ((quasiIso_cechAugmentation_iff _ isTerminalTop _).1
    (quasiIso_cechAugmentation_prod_of_hom (coordCover κ) isTerminalTop
      (presheaf (R := R) (κ := κ) m) (coordCover κ c) (𝟙 _))).2 q
  rw [← restrictToChart_comp_extendFromChart m hc, Functor.map_comp,
    HomologicalComplex.homologyMap_comp, hex.isZero_homology.eq_of_tgt
      (HomologicalComplex.homologyMap _ _) 0, zero_comp]

/-- In positive degrees, every summand with `T ≠ univ` vanishes in Čech cohomology, so the
projection onto the monomials with all exponents negative induces the identity on `H^{q+1}`. -/
private lemma homologyMap_negSupportProj_univ_eq_id (q : ℕ) :
    HomologicalComplex.homologyMap
      ((cechComplexFunctor (coordCover κ)).map (negSupportProj (R := R) m Finset.univ)) (q + 1) =
      𝟙 _ := by
  have hsum : ∑ T : Finset κ,
      (cechComplexFunctor (coordCover κ)).map (negSupportProj (R := R) m T) =
      𝟙 (complex (R := R) (κ := κ) m) := by
    rw [← Functor.map_sum, sum_negSupportProj, CategoryTheory.Functor.map_id]
  rw [← HomologicalComplex.homologyMap_id, ← hsum, ← HomologicalComplex.homologyFunctor_map,
    ← HomologicalComplex.homologyFunctor_map, Functor.map_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun T _ hT ↦ ?_]
  obtain ⟨c, hc⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 hT)
  rw [HomologicalComplex.homologyFunctor_map]
  exact homologyMap_negSupportProj_of_notMem m hc q

/-- The monomials with all exponents negative contribute nothing to Čech cohomology in degree `q`
when `q + 1` coordinates do not suffice to cover all coordinates, or when there are no such
monomials of degree `m`. -/
private lemma homologyMap_negSupportProj_univ {q : ℕ}
    (h : q + 1 < Fintype.card κ ∨ -(Fintype.card κ : ℤ) < m) :
    HomologicalComplex.homologyMap
      ((cechComplexFunctor (coordCover κ)).map (negSupportProj (R := R) m Finset.univ)) q = 0 := by
  refine HomologicalComplex.homologyMap_eq_zero_of_f_eq_zero _ _ ?_
  rw [cechComplexFunctor_map_f]
  refine Pi.hom_ext _ _ fun a ↦ (Pi.map_π _ a).trans (Eq.trans ?_ zero_comp.symm)
  -- no Laurent monomial over a product of `q + 1` charts has all exponents negative
  have hno : ∀ e ∈ chartExponents m (ofDual (∏ᶜ fun j ↦ coordCover κ (a j))),
      negSupport e ≠ Finset.univ := by
    rintro e ⟨hsum, hneg⟩ huniv
    rcases h with h | h
    · have := (Finset.card_le_card
        (hneg.trans (CompleteLattice.ofDual_finite_product_toDual_singleton a).le)).trans
        Finset.card_image_le
      rw [huniv, Finset.card_univ, Finset.card_fin] at this
      omega
    · have hlt : ∀ i, e i ≤ -1 := fun i ↦ by
        have := mem_negSupport.1 (huniv ▸ Finset.mem_univ i : i ∈ negSupport e)
        omega
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlt i
      rw [hsum, Finset.sum_const, Finset.card_univ] at this
      simp only [nsmul_eq_mul, mul_neg, mul_one] at this
      omega
  have hzero : (negSupportProj (R := R) m Finset.univ).app
      (op (∏ᶜ fun j ↦ coordCover κ (a j))) = 0 := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ Subtype.ext ?_)
    -- the projection is the filter on the underlying Laurent polynomial
    refine (Finsupp.filterSupported_apply _ _ f).trans ?_
    exact (Finsupp.filter_eq_zero_iff _ _).2 fun e he ↦ Finsupp.notMem_support_iff.1 fun hf ↦
      hno e ((Finsupp.mem_supported R f.val).1 f.property hf) he
  rw [hzero]
  exact comp_zero

/-- Positive Čech cohomology vanishes below the top degree or above the last nonzero twist. -/
lemma isZero_homology {q : ℕ} (hq : 0 < q)
    (h : q + 1 < Fintype.card κ ∨ -(Fintype.card κ : ℤ) < m) :
    IsZero ((complex (R := R) (κ := κ) m).homology q) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hq
  rw [zero_add] at h ⊢
  rw [IsZero.iff_id_eq_zero, ← homologyMap_negSupportProj_univ_eq_id m q]
  exact homologyMap_negSupportProj_univ m h

end Complex

section NegativePart

variable {R κ : Type u} [Fintype κ] (m : ℤ)

private lemma negativeExponents_subset : negativeExponents κ m ⊆ chartExponents m Finset.univ :=
  fun _ he ↦ ⟨he.1, Finset.subset_univ _⟩

/-- Over a chart missing a coordinate, a Laurent monomial has a nonnegative exponent. -/
private lemma notMem_negativeExponents {S : Finset κ} (hS : S ≠ Finset.univ) {e : κ → ℤ}
    (he : e ∈ chartExponents m S) : e ∉ negativeExponents κ m := by
  rintro ⟨-, hneg⟩
  obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 hS)
  exact hi (he.2 (mem_negSupport.2 (hneg i)))

section Semiring

variable [Semiring R]

/-- The coefficients of a Laurent polynomial at the monomials of degree `m` with all exponents
negative. -/
private abbrev negPart : ((κ → ℤ) →₀ R) →ₗ[R] negativeExponents κ m →₀ R :=
  Finsupp.lsubtypeDomain _

/-- The Laurent polynomial with given coefficients at the monomials of degree `m` with all
exponents negative. -/
private abbrev negEmb : (negativeExponents κ m →₀ R) →ₗ[R] (κ → ℤ) →₀ R :=
  Finsupp.lmapDomain R R Subtype.val

private lemma negPart_negEmb (f : negativeExponents κ m →₀ R) : negPart m (negEmb m f) = f := by
  ext x
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective f x

private lemma negEmb_mem_supported (f : negativeExponents κ m →₀ R) :
    negEmb m f ∈ Finsupp.supported R R (chartExponents m Finset.univ) := by
  refine (Finsupp.mem_supported R _).2 fun e he ↦ ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
  exact negativeExponents_subset m x.property

private lemma negPart_eq_zero {S : Finset κ} (hS : S ≠ Finset.univ) {w : (κ → ℤ) →₀ R}
    (hw : w ∈ Finsupp.supported R R (chartExponents m S)) : negPart m w = 0 := by
  ext ⟨e, he⟩
  rw [Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply, FunLike.coe_zero, Pi.zero_apply]
  exact Finsupp.notMem_support_iff.1 fun h ↦
    notMem_negativeExponents m hS ((Finsupp.mem_supported R w).1 hw h) he

/-- On Laurent polynomials, restricting to the monomials with all exponents negative and back is
the projection onto the monomials with negative support `univ`. -/
private lemma negEmb_negPart [DecidableEq κ] {S : Finset κ} {w : (κ → ℤ) →₀ R}
    (hw : w ∈ Finsupp.supported R R (chartExponents m S)) :
    negEmb m (negPart m w) = Finsupp.filter (negSupport · = Finset.univ) w := by
  ext e
  by_cases he : e ∈ negativeExponents κ m
  · rw [Finsupp.filter_apply_pos (fun x ↦ negSupport x = Finset.univ) w
      (Finset.eq_univ_iff_forall.2 fun i ↦ mem_negSupport.2 (he.2 i))]
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _
      (⟨e, he⟩ : negativeExponents κ m)
  · rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ ↦ he
      (hx ▸ x.property)]
    by_cases h : negSupport e = Finset.univ
    · rw [Finsupp.filter_apply_pos (fun x ↦ negSupport x = Finset.univ) w h]
      exact (Finsupp.notMem_support_iff.1 fun hs ↦ he ⟨((Finsupp.mem_supported R w).1 hw hs).1,
        fun i ↦ mem_negSupport.1 (h ▸ Finset.mem_univ i)⟩).symm
    · rw [Finsupp.filter_apply_neg (fun x ↦ negSupport x = Finset.univ) w h]

end Semiring

variable [Ring R]

/-- The coefficients at the monomials with all exponents negative vanish on every Čech factor
indexed by a nonsurjective tuple of coordinates. -/
private lemma negPart_cechπ_eq_zero [DecidableEq κ] {q : ℕ} {c : Fin (q + 1) → κ}
    (hc : ¬Function.Surjective c) (z : (complex (R := R) (κ := κ) m).X q) :
    negPart m (cechπ m c z).val = 0 :=
  negPart_eq_zero m
    (mt (Limits.CompleteLattice.ofDual_finite_product_toDual_singleton_eq_univ_iff c).1 hc)
    (cechπ m c z).property

end NegativePart

/-! ### The top Čech cohomology of the Laurent polynomials -/

section TopDegree

open Limits Opposite OrderDual TauCeti.CategoryTheory

variable {R : Type u} [Ring R] {κ : Type u} [Fintype κ] [DecidableEq κ] (m : ℤ) {n : ℕ}
  (e : κ ≃ Fin (n + 2))

/-- The factor indexed by `a` of the alternating cochain of degree `n + 1` with value `f` at the
ordering `e.symm` of the coordinates. -/
private def topCochainComponent (a : Fin (n + 2) → κ) :
    (negativeExponents κ m →₀ R) →+
      (presheaf (R := R) m).obj (op (∏ᶜ fun j ↦ coordCover κ (a j))) where
  toFun f := ⟨e.tupleSign ℤ a • negEmb m f, by
    by_cases ha : Function.Surjective a
    · -- the carrier of `presheaf` at a chart is a module of Laurent polynomials by
      -- definition, but its membership predicate is only visible after unfolding it
      change _ ∈ Finsupp.supported R R (chartExponents m (ofDual (∏ᶜ fun j ↦ coordCover κ (a j))))
      rw [(CompleteLattice.ofDual_finite_product_toDual_singleton_eq_univ_iff a).2 ha]
      exact Submodule.smul_of_tower_mem _ _ (negEmb_mem_supported m f)
    · rw [e.tupleSign_eq_zero_of_not_surjective ℤ ha, zero_smul]
      exact zero_mem _⟩
  -- rewriting under the subtype is blocked by the membership proof, so the equalities of
  -- underlying Laurent polynomials are stated explicitly
  map_zero' := Subtype.ext (show e.tupleSign ℤ a • negEmb m 0 = 0 by rw [map_zero, smul_zero])
  map_add' f g := Subtype.ext (show e.tupleSign ℤ a • negEmb m (f + g) =
    e.tupleSign ℤ a • negEmb m f + e.tupleSign ℤ a • negEmb m g by rw [map_add, smul_add])

/-- The alternating Čech cochain of degree `n + 1` taking the value `f` at the ordering `e.symm`
of the coordinates. -/
private def topCochain :
    AddCommGrpCat.of (negativeExponents κ m →₀ R) ⟶ (complex (R := R) (κ := κ) m).X (n + 1) :=
  Pi.lift fun a ↦ AddCommGrpCat.ofHom (topCochainComponent m e a)

private lemma val_cechπ_topCochain (a : Fin (n + 2) → κ) (f : negativeExponents κ m →₀ R) :
    (cechπ m a (topCochain m e f)).val = e.tupleSign ℤ a • negEmb m f :=
  congrArg Subtype.val (ConcreteCategory.congr_hom
    (Pi.lift_comp_π (fun a ↦ AddCommGrpCat.ofHom (topCochainComponent (R := R) m e a)) a) f)

/-- The coefficients at the monomials with all exponents negative of the factor of a Čech cochain
of degree `n + 1` indexed by the ordering `e.symm` of the coordinates. -/
private def topCoefficient :
    (complex (R := R) (κ := κ) m).X (n + 1) ⟶ AddCommGrpCat.of (negativeExponents κ m →₀ R) :=
  cechπ m e.symm ≫ AddCommGrpCat.ofHom
    ((negPart m).toAddMonoidHom.comp (Finsupp.supported R R _).subtype.toAddMonoidHom)

private lemma topCoefficient_apply (x : (complex (R := R) (κ := κ) m).X (n + 1)) :
    topCoefficient m e x = negPart m (cechπ m e.symm x).val :=
  rfl

private lemma topCochain_comp_topCoefficient :
    topCochain (R := R) m e ≫ topCoefficient m e = 𝟙 _ := by
  refine AddCommGrpCat.ext fun f ↦ ?_
  rw [ConcreteCategory.comp_apply, topCoefficient_apply, val_cechπ_topCochain,
    Equiv.tupleSign_symm, one_smul, negPart_negEmb, ConcreteCategory.id_apply]

/-- The alternating cochain is a cocycle, by the cocycle identity for signs of tuples. -/
private lemma topCochain_comp_d :
    topCochain (R := R) m e ≫ (complex m).d (n + 1) (n + 2) = 0 := by
  refine Pi.hom_ext (f := fun k : Fin (n + 3) → κ ↦
    (presheaf (R := R) m).obj (op (∏ᶜ fun j ↦ coordCover κ (k j)))) _ _ fun k ↦ ?_
  refine AddCommGrpCat.ext fun f ↦ Subtype.ext ?_
  -- composites of morphisms of abelian groups act by composition; this exposes the factor at `k`
  -- in the form used by `val_cechπ_d`
  change (cechπ m k ((complex m).d (n + 1) (n + 2) (topCochain m e f))).val =
    (cechπ m k 0).val
  rw [map_zero, val_cechπ_d]
  calc ∑ p : Fin (n + 3), (-1 : ℤ) ^ (p : ℕ) • (cechπ m (k ∘ p.succAbove) (topCochain m e f)).val
      = ∑ p : Fin (n + 3), ((-1 : ℤ) ^ (p : ℕ) * e.tupleSign ℤ (k ∘ p.succAbove)) • negEmb m f :=
        Finset.sum_congr rfl fun p _ ↦ by rw [val_cechπ_topCochain, smul_smul]
    _ = 0 := by rw [← Finset.sum_smul, e.sum_neg_one_pow_mul_tupleSign_comp_succAbove ℤ, zero_smul]

/-- Coboundaries have no coefficients at the monomials with all exponents negative: the faces of a
tuple of `n + 2` coordinates are tuples of `n + 1` coordinates, whose charts miss a coordinate. -/
private lemma d_comp_topCoefficient :
    (complex (R := R) (κ := κ) m).d n (n + 1) ≫ topCoefficient m e = 0 := by
  refine AddCommGrpCat.ext fun x ↦ ?_
  rw [ConcreteCategory.comp_apply, topCoefficient_apply, val_cechπ_d, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hnotSurj : ¬Function.Surjective (e.symm ∘ p.succAbove) := fun h ↦
    let ⟨j, hj⟩ := h (e.symm p)
    Fin.succAbove_ne p j (e.symm.injective hj)
  rw [map_zsmul, negPart_cechπ_eq_zero m hnotSurj, smul_zero]

/-! #### Cocycles of top degree are alternating -/

private lemma sum_negPart_cechπ {z : (complex (R := R) (κ := κ) m).X (n + 1)}
    (hz : (complex m).d (n + 1) (n + 2) z = 0) (k : Fin (n + 3) → κ) :
    ∑ p : Fin (n + 3), (-1 : ℤ) ^ (p : ℕ) • negPart m (cechπ m (k ∘ p.succAbove) z).val = 0 := by
  have h := congrArg (fun y ↦ negPart m (cechπ m k y).val) hz
  simp only [val_cechπ_d, map_sum, map_zsmul] at h
  exact h.trans (by rw [map_zero]; rfl)

include e in
/-- The coefficients of a cocycle of top degree at the monomials with all exponents negative
change sign when two adjacent entries of the tuple are swapped: this is the cocycle condition at
the tuple obtained by repeating the first of the two entries after the second. -/
private lemma negPart_cechπ_comp_swap {z : (complex (R := R) (κ := κ) m).X (n + 1)}
    (hz : (complex m).d (n + 1) (n + 2) z = 0) (c : Fin (n + 2) → κ) (i : Fin (n + 1)) :
    negPart m (cechπ m (c ∘ Equiv.swap i.castSucc i.succ) z).val = -negPart m (cechπ m c z).val
        := by
  let p₀ : Fin (n + 3) := i.castSucc.castSucc
  let p₂ : Fin (n + 3) := i.succ.succ
  let c' : Fin (n + 3) → κ := p₂.insertNth (α := fun _ ↦ κ) (c i.castSucc) c
  have hp₀ : p₂.succAbove i.castSucc = p₀ :=
    Fin.succAbove_of_castSucc_lt p₂ i.castSucc (by simp [p₂, Fin.lt_def])
  have h₀ : c' ∘ p₀.succAbove = c ∘ Equiv.swap i.castSucc i.succ :=
    Fin.insertNth_comp_succAbove_eq_comp_swap i c
  have h₂ : c' ∘ p₂.succAbove = c :=
    funext (Fin.insertNth_apply_succAbove (α := fun _ ↦ κ) p₂ (c i.castSucc) c)
  have hzero (p : Fin (n + 3)) (hp : p ≠ p₀ ∧ p ≠ p₂) :
      (-1 : ℤ) ^ (p : ℕ) • negPart m (cechπ m (c' ∘ p.succAbove) z).val = 0 := by
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hp.1.symm
    obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hp.2.symm
    rw [negPart_cechπ_eq_zero m (fun hsurj ↦ ?_) z, smul_zero]
    have hinj := (Finite.injective_iff_surjective_of_equiv e.symm).2 hsurj
    have hj : j₀ = j₂ := hinj (by
      simp only [Function.comp_apply, hj₀, hj₂, c']
      rw [← hp₀, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same])
    have hval := congrArg Fin.val (hj₀.symm.trans (hj ▸ hj₂))
    simp only [p₀, p₂, Fin.val_castSucc, Fin.val_succ] at hval
    omega
  have hp₀₂ : p₀ ≠ p₂ := fun h ↦ by
    have hval := congrArg Fin.val h
    simp only [p₀, p₂, Fin.val_castSucc, Fin.val_succ] at hval
    omega
  have hsign : (-1 : ℤ) ^ (p₂ : ℕ) = (-1 : ℤ) ^ (p₀ : ℕ) := by
    simp only [p₀, p₂, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  have hsum := sum_negPart_cechπ m hz c'
  rw [Fintype.sum_eq_add p₀ p₂ hp₀₂ hzero, h₀, h₂, hsign, ← smul_add] at hsum
  exact eq_neg_of_add_eq_zero_left (((isUnit_neg_one (α := ℤ)).pow _).smul_eq_zero.1 hsum)

/-- The coefficients of a cocycle of top degree at the monomials with all exponents negative are
alternating in the ordering of the coordinates, since adjacent transpositions generate the
symmetric group. -/
private lemma negPart_cechπ_comp_perm {z : (complex (R := R) (κ := κ) m).X (n + 1)}
    (hz : (complex m).d (n + 1) (n + 2) z = 0) (σ : Equiv.Perm (Fin (n + 2))) :
    negPart m (cechπ m (e.symm ∘ σ) z).val =
      (Equiv.Perm.sign σ : ℤ) • negPart m (cechπ m e.symm z).val := by
  induction σ using Submonoid.induction_of_closure_eq_top_right
    (Equiv.Perm.mclosure_swap_castSucc_succ (n + 1)) with
  | one =>
    rw [Equiv.Perm.sign_one, Units.val_one, one_smul, Equiv.Perm.coe_one, Function.comp_id]
  | mul_right σ τ hτ ih =>
    obtain ⟨i, rfl⟩ := hτ
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, negPart_cechπ_comp_swap m e hz, ih,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
    simp

/-- A cocycle of top degree is determined, at the monomials with all exponents negative, by its
factor at the ordering `e.symm`: the factor at a tuple `c` is this one multiplied by the sign of
`c`. -/
private lemma negPart_cechπ_eq_tupleSign_smul {z : (complex (R := R) (κ := κ) m).X (n + 1)}
    (hz : (complex m).d (n + 1) (n + 2) z = 0) (c : Fin (n + 2) → κ) :
    negPart m (cechπ m c z).val = e.tupleSign ℤ c • negPart m (cechπ m e.symm z).val := by
  by_cases hc : Function.Surjective c
  · have hbij : Function.Bijective (e ∘ c) :=
      e.bijective.comp ⟨(Finite.injective_iff_surjective_of_equiv e.symm).2 hc, hc⟩
    have hσ : e.symm ∘ Equiv.ofBijective _ hbij = c := funext fun j ↦ by simp
    rw [← hσ, negPart_cechπ_comp_perm m e hz, Equiv.tupleSign_comp_perm, Equiv.tupleSign_symm,
      mul_one, Int.cast_id]
  · rw [negPart_cechπ_eq_zero m hc z, e.tupleSign_eq_zero_of_not_surjective ℤ hc, zero_smul]

/-! #### The homology in top degree -/

/-- The chain map to the complex concentrated in degree `n + 1` taking the coefficients of the
factor at the ordering `e.symm` at the monomials with all exponents negative. -/
private def toTop : complex (R := R) (κ := κ) m ⟶
    (HomologicalComplex.single _ (ComplexShape.up ℕ) (n + 1)).obj
      (AddCommGrpCat.of (negativeExponents κ m →₀ R)) :=
  HomologicalComplex.mkHomToSingle (topCoefficient m e) fun i hi ↦ by
    obtain rfl : i = n := by simpa using hi
    exact d_comp_topCoefficient m e

/-- The chain map from the complex concentrated in degree `n + 1` given by the alternating
cocycles. -/
private def fromTop :
    (HomologicalComplex.single _ (ComplexShape.up ℕ) (n + 1)).obj
      (AddCommGrpCat.of (negativeExponents κ m →₀ R)) ⟶ complex (R := R) (κ := κ) m :=
  HomologicalComplex.mkHomFromSingle (topCochain m e) fun k hk ↦ by
    obtain rfl : k = n + 2 := by
      simp only [ComplexShape.up_Rel] at hk
      omega
    exact topCochain_comp_d m e

private lemma fromTop_comp_toTop : fromTop (R := R) m e ≫ toTop m e = 𝟙 _ := by
  ext : 1
  simp [toTop, fromTop, reassoc_of% topCochain_comp_topCoefficient]

/-- On cocycles of top degree, the projection onto the monomials with all exponents negative is
the alternating cocycle with the same factor at the ordering `e.symm`. -/
private lemma iCycles_comp_negSupportProj_univ :
    (complex (R := R) (κ := κ) m).iCycles (n + 1) ≫
        ((cechComplexFunctor (coordCover κ)).map (negSupportProj m Finset.univ)).f (n + 1) =
      (complex m).iCycles (n + 1) ≫ (toTop m e ≫ fromTop m e).f (n + 1) := by
  refine Pi.hom_ext (f := fun a : Fin (n + 2) → κ ↦
    (presheaf (R := R) m).obj (op (∏ᶜ fun j ↦ coordCover κ (a j)))) _ _
    fun a ↦ AddCommGrpCat.ext fun x ↦ Subtype.ext ?_
  have hz : (complex (R := R) (κ := κ) m).d (n + 1) (n + 2)
      ((complex m).iCycles (n + 1) x) = 0 := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  simp only [HomologicalComplex.comp_f, toTop, fromTop, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc]
  refine (congrArg Subtype.val (ConcreteCategory.congr_hom (cechComplexFunctor_map_f_π
    (coordCover κ) (presheaf (R := R) m) (negSupportProj m Finset.univ) (n + 1) a)
      ((complex m).iCycles (n + 1) x))).trans ?_
  -- composites of morphisms of abelian groups act by composition; this states both sides in terms
  -- of the factors of the cocycle
  change ((negSupportProj (R := R) m Finset.univ).app _
      (cechπ m a ((complex m).iCycles (n + 1) x))).val =
    (cechπ m a (topCochain m e (topCoefficient m e ((complex m).iCycles (n + 1) x)))).val
  rw [val_cechπ_topCochain, topCoefficient_apply, ← map_zsmul,
    ← negPart_cechπ_eq_tupleSign_smul m e hz, negEmb_negPart m (cechπ m a _).property]
  exact Finsupp.filterSupported_apply _ _ _

private lemma homologyMap_toTop_comp_fromTop :
    HomologicalComplex.homologyMap (toTop (R := R) m e ≫ fromTop m e) (n + 1) = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_eq_of_iCycles_comp (iCycles_comp_negSupportProj_univ m e)]
  exact homologyMap_negSupportProj_univ_eq_id m n

/-- The top Čech cohomology of the Laurent polynomials is the group of Laurent polynomials whose
monomials have all exponents negative. -/
def topHomologyIso : (complex (R := R) (κ := κ) m).homology (n + 1) ≅
    AddCommGrpCat.of (negativeExponents κ m →₀ R) where
  hom := HomologicalComplex.homologyMap (toTop m e) (n + 1) ≫
    (HomologicalComplex.singleObjHomologySelfIso _ _ _).hom
  inv := (HomologicalComplex.singleObjHomologySelfIso _ _ _).inv ≫
    HomologicalComplex.homologyMap (fromTop m e) (n + 1)
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← HomologicalComplex.homologyMap_comp,
      homologyMap_toTop_comp_fromTop]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (HomologicalComplex.homologyMap _ _),
      ← HomologicalComplex.homologyMap_comp, fromTop_comp_toTop,
      HomologicalComplex.homologyMap_id, Category.id_comp, Iso.inv_hom_id]

/-- A map of Laurent Čech complexes compatible with the top coefficients induces the
corresponding coefficient map on top homology. -/
private lemma topHomologyIso_hom_naturality {S : Type u} [Ring S] {m' : ℤ}
    (f : complex (R := R) (κ := κ) m ⟶ complex (R := S) (κ := κ) m')
    (ρ : AddCommGrpCat.of (negativeExponents κ m →₀ R) ⟶
      AddCommGrpCat.of (negativeExponents κ m' →₀ S))
    (hco : f.f (n + 1) ≫ topCoefficient m' e = topCoefficient m e ≫ ρ) :
    HomologicalComplex.homologyMap f (n + 1) ≫ (topHomologyIso m' e).hom =
      (topHomologyIso m e).hom ≫ ρ := by
  have hcomm : f ≫ toTop m' e = toTop m e ≫
      (HomologicalComplex.single _ (ComplexShape.up ℕ) (n + 1)).map ρ := by
    ext : 1
    simp only [HomologicalComplex.comp_f, toTop, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hco]
  simp only [topHomologyIso, ← Category.assoc, ← HomologicalComplex.homologyMap_comp, hcomm]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality]

/-- On top Laurent Čech homology, changing coefficients acts on the Laurent monomials with every
exponent negative by the given additive map on coefficients. -/
theorem topHomologyIso_hom_mapCoefficients {S : Type u} [Ring S] (f : R →+ S)
    (x : (complex (R := R) (κ := κ) m).homology (n + 1)) :
    (topHomologyIso m e).hom
        (HomologicalComplex.homologyMap (mapCoefficients m (κ := κ) f) (n + 1) x) =
      Finsupp.mapRange f (map_zero f) ((topHomologyIso m e).hom x) := by
  let ρ : AddCommGrpCat.of (negativeExponents κ m →₀ R) ⟶
      AddCommGrpCat.of (negativeExponents κ m →₀ S) :=
    AddCommGrpCat.ofHom (Finsupp.mapRange.addMonoidHom f)
  have hco : (mapCoefficients m (κ := κ) f).f (n + 1) ≫ topCoefficient (R := S) m e =
      topCoefficient (R := R) m e ≫ ρ := by
    refine AddCommGrpCat.ext fun y ↦ ?_
    apply Finsupp.ext
    intro a
    have h := ConcreteCategory.congr_hom (mapCoefficients_f_π m f (n + 1) e.symm) y
    have hρ : (topCoefficient m e ≫ ρ) y a = f ((cechπ m e.symm y).val (a : κ → ℤ)) := by
      calc
        _ = f (topCoefficient m e y a) := Finsupp.mapRange_apply (hf := map_zero f)
        _ = _ := congrArg (fun w ↦ f (w a)) (topCoefficient_apply m e y)
    refine (congrArg (fun z ↦ z.val (a : κ → ℤ)) h).trans ?_
    exact (Finsupp.mapRange_apply (f := f) (hf := map_zero f) (a := (a : κ → ℤ))).trans hρ.symm
  exact ConcreteCategory.congr_hom (topHomologyIso_hom_naturality m e _ ρ hco) x

/-- Taking the top Laurent coefficients commutes with scalar multiplication. -/
lemma topHomologyIso_hom_smul (r : R)
    (y : (complex (R := R) (κ := κ) m).homology (n + 1)) :
    (topHomologyIso m e).hom (HomologicalComplex.homologyMap
      ((cechComplexFunctor (coordCover κ)).map (smul m r)) (n + 1) y) =
      r • (topHomologyIso m e).hom y := by
  let ρ : AddCommGrpCat.of (negativeExponents κ m →₀ R) ⟶
      AddCommGrpCat.of (negativeExponents κ m →₀ R) :=
    AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom _ r)
  have hco : ((cechComplexFunctor (coordCover κ)).map (smul m r)).f (n + 1) ≫
      topCoefficient m e = topCoefficient m e ≫ ρ := by
    refine AddCommGrpCat.ext fun x ↦ ?_
    refine (congrArg (fun w ↦ negPart m (Subtype.val w)) (ConcreteCategory.congr_hom
      (cechComplexFunctor_map_f_π (coordCover κ) (presheaf (R := R) (κ := κ) m)
        (smul (κ := κ) m r) (n + 1) e.symm) x)).trans ?_
    exact map_smul (negPart (R := R) (κ := κ) m) r _
  exact ConcreteCategory.congr_hom (topHomologyIso_hom_naturality m e _ ρ hco) y

end TopDegree

end LaurentCech

end TauCeti.SymmetricAlgebra
