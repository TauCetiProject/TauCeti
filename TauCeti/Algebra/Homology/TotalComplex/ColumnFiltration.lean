/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.StupidTrunc
public import TauCeti.Algebra.Homology.TotalComplex.Product
public import TauCeti.CategoryTheory.Filtration.Basic

/-!
# The column filtration of the product total complex

The decreasing filtration of a product total complex by columns has step `F^p` given by
product totalisation of the brutal truncation to columns `i ≥ p`. Its quotient is the product
total complex of the truncation to columns `i < p`. The quotient projections exhibit the
product total complex as the inverse limit of these quotients in each degree
(`HomologicalComplex₂.isComplete_totalProductColumnFiltration`). Each coordinate is recovered
from the first quotient that retains its column. If an antidiagonal vanishes below some column,
the filtration in that degree has a step equal to the whole product.

The column filtration is the product version of the direct-sum filtration in
[The Stacks Project, Tag 012X](https://stacks.math.columbia.edu/tag/012X), with the product total
complex from [Tag 09J0](https://stacks.math.columbia.edu/tag/09J0).
-/

public section

open CategoryTheory Limits Opposite

namespace HomologicalComplex₂

noncomputable section

section Columns

local notation "upInt" => ComplexShape.up ℤ

variable {C : Type*} [Category* C] [Abelian C] [HasCountableProducts C]
  (K : HomologicalComplex₂ C upInt upInt)

/-- The inclusion of the product total complex on columns `i > p` and the projection onto the
product total complex on columns `i ≤ p`. -/
abbrev totalProductColumnShortComplex (p : ℤ) : ShortComplex (CochainComplex C ℤ) :=
  totalProductShortComplex upInt (CochainComplex.stupidTruncShortComplex K p)

/-- The column inclusion and quotient projection form a short exact sequence. -/
lemma totalProductColumnShortComplex_shortExact (p : ℤ) :
    (K.totalProductColumnShortComplex p).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (totalProductShortComplexSplitting upInt _ (fun i j ↦
      (CochainComplex.stupidTruncShortComplexSplitting K p i).map
        (HomologicalComplex.eval C upInt j)) n).shortExact

omit [HasCountableProducts C] in
private lemma isIso_πStupidTruncLE_f_f (p i j : ℤ) (hi : i ≤ p) :
    IsIso (((K.πStupidTrunc (ComplexShape.embeddingUpIntLE p)).f i).f j) := by
  rw [CochainComplex.πStupidTruncLE_f K p hi]
  infer_instance

/-- An incoming morphism vanishes after projecting onto the columns `i ≤ p` precisely when
its projections onto the retained terms all vanish. -/
lemma comp_totalProductColumnShortComplex_g_f_eq_zero_iff (p n : ℤ)
    {A : C} (a : A ⟶ (K.totalProduct upInt).X n) :
    a ≫ (K.totalProductColumnShortComplex p).g.f n = 0 ↔
      ∀ i j (h : i + j = n), i ≤ p → a ≫ K.πTotalProduct upInt i j n (by simpa using h) = 0 := by
  constructor
  · intro ha i j h hi
    have := K.isIso_πStupidTruncLE_f_f p i j hi
    apply (cancel_mono (((K.πStupidTrunc (ComplexShape.embeddingUpIntLE p)).f i).f j)).mp
    have heq := ha =≫ πTotalProduct (K.stupidTrunc (ComplexShape.embeddingUpIntLE p))
      upInt i j n (by simpa using h)
    rw [Category.assoc, totalProduct.map_f_πTotalProduct, zero_comp] at heq
    simpa only [Category.assoc, zero_comp] using heq
  · intro ha
    apply totalProduct.hom_ext
    intro i j h
    rw [Category.assoc, totalProduct.map_f_πTotalProduct, zero_comp]
    by_cases hi : i ≤ p
    · rw [← Category.assoc, ha i j (by simpa using h) hi, zero_comp]
    · simp [CochainComplex.πStupidTruncLE_f_of_lt K p (lt_of_not_ge hi)]

private lemma totalProductColumnShortComplex_f_f_πTotalProduct_of_le (p i j n : ℤ)
    (h : i + j = n) (hi : i ≤ p) :
    (K.totalProductColumnShortComplex p).f.f n ≫
      K.πTotalProduct upInt i j n (by simpa using h) = 0 :=
  (K.comp_totalProductColumnShortComplex_g_f_eq_zero_iff p n _).1
    (by rw [← HomologicalComplex.comp_f, (K.totalProductColumnShortComplex p).zero,
      HomologicalComplex.zero_f]) i j h hi

/-- Inclusion from columns `i > q` followed by projection to columns `i ≤ p` is zero
when `p ≤ q`. -/
@[reassoc]
lemma totalProductColumnShortComplex_f_comp_g_eq_zero {p q : ℤ} (h : p ≤ q) :
    (K.totalProductColumnShortComplex q).f ≫ (K.totalProductColumnShortComplex p).g = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  exact (K.comp_totalProductColumnShortComplex_g_f_eq_zero_iff p n _).2 fun i j hij hi ↦
    K.totalProductColumnShortComplex_f_f_πTotalProduct_of_le q i j n hij (hi.trans h)

/-- The decreasing column filtration of the product total complex. The step at `p` includes
the product total complex of the brutal truncation to columns `i ≥ p`. -/
@[expose, implicit_reducible]
def totalProductColumnFiltration : FilteredObject (CochainComplex C ℤ) ℤᵒᵖ where
  X := K.totalProduct upInt
  filtration.toMonoOver :=
    { obj p := by
        haveI := (K.totalProductColumnShortComplex_shortExact (p.unop - 1)).mono_f
        exact MonoOver.mk (K.totalProductColumnShortComplex (p.unop - 1)).f
      map := fun {p q} φ ↦ by
        have h : q.unop - 1 ≤ p.unop - 1 := sub_le_sub_right (leOfHom φ.unop) 1
        let hk := (K.totalProductColumnShortComplex_shortExact (q.unop - 1)).fIsKernel
        let l := KernelFork.IsLimit.lift' hk (K.totalProductColumnShortComplex (p.unop - 1)).f
          (totalProductColumnShortComplex_f_comp_g_eq_zero K h)
        exact MonoOver.homMk l.val l.property }

/-- The underlying complex of the column filtration is the product total complex. -/
@[simp]
lemma totalProductColumnFiltration_X :
    K.totalProductColumnFiltration.X = K.totalProduct upInt := (rfl)

/-- The inclusion of a filtration step is the inclusion of the corresponding truncated total. -/
lemma totalProductColumnFiltration_stepι (p : ℤᵒᵖ) :
    K.totalProductColumnFiltration.stepι p =
      (K.totalProductColumnShortComplex (p.unop - 1)).f := by
  rw [← FilteredObject.filtration_ι_app, Filtration.ι_app]
  rfl

/-- A bicomplex morphism induces a morphism of the column-filtered product total complexes. -/
def totalProductColumnFiltrationMap
    {K L : HomologicalComplex₂ C upInt upInt} (φ : K ⟶ L) :
    K.totalProductColumnFiltration ⟶ L.totalProductColumnFiltration :=
  FilteredObject.homMk (totalProduct.map φ upInt)
    (fun p ↦ totalProduct.map
      (HomologicalComplex.stupidTruncMap φ (ComplexShape.embeddingUpIntGE (p.unop - 1 + 1)))
      upInt) fun p ↦ by
    rw [FilteredObject.filtration_ι_app, FilteredObject.filtration_ι_app,
      totalProductColumnFiltration_stepι, totalProductColumnFiltration_stepι]
    -- Both inclusions are the product totalisations of the brutal truncation inclusions.
    change totalProduct.map _ upInt ≫ totalProduct.map _ upInt =
      totalProduct.map _ upInt ≫ totalProduct.map _ upInt
    rw [← totalProduct.map_comp, ← totalProduct.map_comp,
      HomologicalComplex.ιStupidTrunc_naturality]

/-- The underlying map of the filtered morphism is the induced map on product total complexes. -/
@[simp]
lemma totalProductColumnFiltrationMap_hom
    {K L : HomologicalComplex₂ C upInt upInt} (φ : K ⟶ L) :
    (totalProductColumnFiltrationMap φ).hom = totalProduct.map φ upInt := (rfl)

/-- Taking the column filtration of the product total complex is functorial. -/
def totalProductColumnFiltrationFunctor :
    HomologicalComplex₂ C upInt upInt ⥤ FilteredObject (CochainComplex C ℤ) ℤᵒᵖ where
  obj K := K.totalProductColumnFiltration
  map φ := totalProductColumnFiltrationMap φ
  map_id K := FilteredObject.hom_ext (by
    rw [totalProductColumnFiltrationMap_hom, totalProduct.map_id, FilteredObject.id_hom]
    rfl)
  map_comp φ ψ := FilteredObject.hom_ext (by simp)

/-- If the terms in total degree `n` below column `p` vanish, the filtration step at `p`
is the whole product total complex in degree `n`. -/
lemma isIso_totalProductColumnFiltration_stepι_f_of_isZero (p n : ℤ)
    (hK : ∀ i < p, IsZero ((K.X i).X (n - i))) :
    IsIso ((K.totalProductColumnFiltration.stepι (op p)).f n) := by
  rw [totalProductColumnFiltration_stepι]
  have hn := (K.totalProductColumnShortComplex_shortExact (p - 1)).map_of_exact
    (HomologicalComplex.eval C upInt n)
  apply hn.isIso_f_iff.2
  rw [IsZero.iff_id_eq_zero]
  apply totalProduct.hom_ext
  intro i j hij
  have hz : IsZero (((K.stupidTrunc (ComplexShape.embeddingUpIntLE (p - 1))).X i).X j) := by
    by_cases hi : i < p
    · have h : i + j = n := by simpa using hij
      have hj : j = n - i := by omega
      exact K.isZero_stupidTrunc_X_X _ (hj.symm ▸ hK i hi)
    · exact (HomologicalComplex.eval C upInt j).map_isZero
        (CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X K (p - 1) (by omega))
  exact hz.eq_of_tgt _ _

private def isCokernelTotalProductColumnFiltration (p : ℤᵒᵖ) :
    IsColimit (CokernelCofork.ofπ (K.totalProductColumnShortComplex (p.unop - 1)).g
      (f := K.totalProductColumnFiltration.stepι p)
      (by
        rw [totalProductColumnFiltration_stepι]
        exact (K.totalProductColumnShortComplex (p.unop - 1)).zero)) :=
  IsCokernel.ofIsoComp _ _ (Iso.refl _) (by simp [totalProductColumnFiltration_stepι])
    (K.totalProductColumnShortComplex_shortExact (p.unop - 1)).gIsCokernel

/-- The quotient by the column filtration step at `p` is the product total complex of the
truncation to columns strictly below `p`. -/
def totalProductColumnQuotientIso (p : ℤᵒᵖ) :
    cokernel (K.totalProductColumnFiltration.stepι p) ≅
      (K.totalProductColumnShortComplex (p.unop - 1)).X₃ :=
  (cokernelIsCokernel (K.totalProductColumnFiltration.stepι p)).coconePointUniqueUpToIso
    (K.isCokernelTotalProductColumnFiltration p)

/-- The quotient isomorphism is induced by the brutal truncation projection. -/
@[reassoc (attr := simp)]
lemma π_totalProductColumnQuotientIso_hom (p : ℤᵒᵖ) :
    cokernel.π (K.totalProductColumnFiltration.stepι p) ≫ (K.totalProductColumnQuotientIso p).hom =
      (K.totalProductColumnShortComplex (p.unop - 1)).g :=
  (cokernelIsCokernel (K.totalProductColumnFiltration.stepι p)).comp_coconePointUniqueUpToIso_hom
    (K.isCokernelTotalProductColumnFiltration p) WalkingParallelPair.one

/-- Projection from the degree-`n` quotient at filtration step `p` onto its term in bidegree
`(i, j)` for a column `i < p` on the antidiagonal `i + j = n`. -/
def totalProductColumnQuotientπ (p : ℤᵒᵖ) {n i j : ℤ} (h : i + j = n) (hi : i < p.unop) :
    (cokernel (K.totalProductColumnFiltration.stepι p)).X n ⟶ (K.X i).X j :=
  have := K.isIso_πStupidTruncLE_f_f (p.unop - 1) i j (by omega)
  (K.totalProductColumnQuotientIso p).hom.f n ≫
    πTotalProduct (K.stupidTrunc (ComplexShape.embeddingUpIntLE (p.unop - 1))) upInt i j n
      (by simpa using h) ≫
    inv (((K.πStupidTrunc (ComplexShape.embeddingUpIntLE (p.unop - 1))).f i).f j)

/-- Taking a quotient and then a retained projection gives the original product projection. -/
@[reassoc (attr := simp)]
lemma π_f_totalProductColumnQuotientπ
    (p : ℤᵒᵖ) {n i j : ℤ} (h : i + j = n) (hi : i < p.unop) :
    (cokernel.π (K.totalProductColumnFiltration.stepι p)).f n ≫
      K.totalProductColumnQuotientπ p h hi = K.πTotalProduct upInt i j n (by simpa using h) := by
  have := K.isIso_πStupidTruncLE_f_f (p.unop - 1) i j (by omega)
  have he : (cokernel.π (K.totalProductColumnFiltration.stepι p)).f n ≫
        (K.totalProductColumnQuotientIso p).hom.f n =
      (K.totalProductColumnShortComplex (p.unop - 1)).g.f n :=
    congrArg (fun f ↦ f.f n) (K.π_totalProductColumnQuotientIso_hom p)
  rw [totalProductColumnQuotientπ, ← Category.assoc, he]
  -- The expression in the short complex is the product total of the truncation map.
  change (totalProduct.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (p.unop - 1)))
    upInt).f n ≫ πTotalProduct _ upInt i j n (by simpa using h) ≫ _ = _
  rw [totalProduct.map_f_πTotalProduct_assoc, IsIso.hom_inv_id, Category.comp_id]

/-- A morphism into a term of the quotient complex is determined by the projections onto the
retained columns. -/
lemma totalProductColumnQuotient_hom_ext (p : ℤᵒᵖ) {n : ℤ} {A : C}
    {f g : A ⟶ (cokernel (K.totalProductColumnFiltration.stepι p)).X n}
    (hfg : ∀ i j (h : i + j = n) (hi : i < p.unop),
      f ≫ K.totalProductColumnQuotientπ p h hi = g ≫ K.totalProductColumnQuotientπ p h hi) :
    f = g := by
  apply (cancel_mono ((K.totalProductColumnQuotientIso p).hom.f n)).mp
  apply totalProduct.hom_ext
  intro i j h
  by_cases hi : i < p.unop
  · have := K.isIso_πStupidTruncLE_f_f (p.unop - 1) i j (by omega)
    apply (cancel_mono (inv (((K.πStupidTrunc (ComplexShape.embeddingUpIntLE
      (p.unop - 1))).f i).f j))).mp
    simpa only [Category.assoc, totalProductColumnQuotientπ] using hfg i j (by simpa using h) hi
  · have hz := CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X K (p.unop - 1)
      (i := i) (by omega)
    exact ((HomologicalComplex.eval C upInt j).map_isZero hz).eq_of_tgt _ _

/-- The transition maps between quotients preserve the projections onto columns retained in the
target. -/
@[reassoc]
lemma map_f_totalProductColumnQuotientπ
    {p q : ℤᵒᵖ} (φ : p ⟶ q) {n i j : ℤ} (h : i + j = n) (hi : i < q.unop) :
    (K.totalProductColumnFiltration.quotientDiagram.map φ).f n ≫
      K.totalProductColumnQuotientπ q h hi =
        K.totalProductColumnQuotientπ p h (hi.trans_le (leOfHom φ.unop)) := by
  apply (cancel_epi ((cokernel.π (K.totalProductColumnFiltration.stepι p)).f n)).mp
  have hw : (cokernel.π (K.totalProductColumnFiltration.stepι p)).f n ≫
        (K.totalProductColumnFiltration.quotientDiagram.map φ).f n =
      (cokernel.π (K.totalProductColumnFiltration.stepι q)).f n :=
    congrArg (fun f ↦ f.f n) (K.totalProductColumnFiltration.cokernel_π_quotientDiagram_map φ)
  erw [← Category.assoc, hw, π_f_totalProductColumnQuotientπ, π_f_totalProductColumnQuotientπ]

/-- In every total degree the product total complex is the limit of its column quotients,
through the canonical quotient projections. -/
def isLimitTotalProductColumnFiltrationQuotientConeEval (n : ℤ) :
    IsLimit ((HomologicalComplex.eval C upInt n).mapCone
      K.totalProductColumnFiltration.quotientCone) where
  lift s := totalProductLift fun i j h ↦
    s.π.app (op (i + 1)) ≫ K.totalProductColumnQuotientπ (op (i + 1)) (by simpa using h) (by simp)
  fac s p := by
    apply K.totalProductColumnQuotient_hom_ext p
    intro i j h hi
    let φ : p ⟶ op (i + 1) := (homOfLE (show i + 1 ≤ p.unop by omega)).op
    have hs := s.w φ
    simp only [Functor.comp_map, HomologicalComplex.eval_map] at hs
    -- Evaluate the canonical cone leg as the degreewise component of the cokernel projection.
    change (totalProductLift _ ≫ (cokernel.π (K.totalProductColumnFiltration.stepι p)).f n) ≫
      K.totalProductColumnQuotientπ p h hi = _
    rw [Category.assoc, π_f_totalProductColumnQuotientπ, totalProductLift_πTotalProduct]
    erw [← hs, Category.assoc, map_f_totalProductColumnQuotientπ]
    rfl
  uniq s m hm := by
    apply totalProduct.hom_ext
    intro i j h
    have hh : m ≫ (cokernel.π (K.totalProductColumnFiltration.stepι (op (i + 1)))).f n =
        s.π.app (op (i + 1)) := hm (op (i + 1))
    -- The cone point in this degree is the antidiagonal product.
    change m ≫ K.πTotalProduct upInt i j n h = totalProductLift _ ≫ K.πTotalProduct upInt i j n h
    rw [totalProductLift_πTotalProduct]
    have hp := hh =≫ K.totalProductColumnQuotientπ (op (i + 1)) (by simpa using h) (by simp)
    erw [Category.assoc, π_f_totalProductColumnQuotientπ] at hp
    exact hp

/-- The decreasing column filtration of the product total complex is complete. -/
theorem isComplete_totalProductColumnFiltration : K.totalProductColumnFiltration.IsComplete :=
  FilteredObject.IsComplete.mk (HomologicalComplex.isLimitOfEval _ _
    K.isLimitTotalProductColumnFiltrationQuotientConeEval)

end Columns

end

end HomologicalComplex₂
