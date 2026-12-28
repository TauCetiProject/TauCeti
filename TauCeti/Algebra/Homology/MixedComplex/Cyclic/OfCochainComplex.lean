/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.Algebra.Homology.MixedComplex.OfCochainComplex
public import TauCeti.Algebra.Homology.MixedComplex.SBI
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.Algebra.Homology.ShortComplex.LeftHomology

/-!
# The cyclic homology of a mixed complex with `b = 0`

Let `K` be a cochain complex indexed by `ℤ`, regarded as the mixed complex `(K, 0, d)`. The term of
its cyclic complex in degree `n` is `⊕_{i ≥ 0} K_{n - 2 i}`, and the differential is `d` from the
column `i + 1` in degree `n` to the column `i` in degree `n - 1`; it vanishes on the column
`i = 0`. So a cycle in degree `n` is a family of cocycles in the columns `i ≥ 1` and an arbitrary
element of `K_n` in the column `i = 0`, and

`HC_n(K, 0, d) ≅ K_n / d K_{n - 1} ⊕ H^{n - 2}(K) ⊕ H^{n - 4}(K) ⊕ ⋯`.

Connes' periodicity map `S : HC_n ⟶ HC_{n - 2}` vanishes on the first summand, is the inclusion of
`H^{n - 2}(K)` into `K_{n - 2} / d K_{n - 3}` on the second, and the identity on the others. For the
de Rham complex of a smooth algebra in characteristic zero this describes the cyclic homology of
the algebra.

The degree `m = n - 2 i` of a summand is a separate argument, with a proof of `m + 2 i = n`, so that
the formulas for the differential and for `S` contain no transport along equalities of degrees.

## Main definitions

* `TauCeti.MixedComplex.OfCochainComplex.columnι`: the inclusion of the column `i`.
* `TauCeti.MixedComplex.OfCochainComplex.opcyclesToCyclicHomology`: the map
  `K_n / d K_{n - 1} ⟶ HC_n(K, 0, d)`.
* `TauCeti.MixedComplex.OfCochainComplex.homologyToCyclicHomology`: the map
  `H^m(K) ⟶ HC_n(K, 0, d)` for `m = n - 2 (i + 1)`.
* `TauCeti.MixedComplex.OfCochainComplex.cyclicHomologyIso`: the decomposition of
  `HC_n(K, 0, d)`, in an abelian category in which countable coproducts are exact.

## Main results

* `TauCeti.MixedComplex.OfCochainComplex.cyclicHomologyIso_hom_cyclicHomologyS`: the map `S` under
  the decomposition.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565–591, §2.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti

namespace MixedComplex.OfCochainComplex

universe v u

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C] [HasCoproductsOfShape ℕ C] (K : CochainComplex C ℤ)

/-- The inclusion `K_m ⟶ CC(K, 0, d)_n` of the column of `u ^ (-i)`, for `m = n - 2 i`. -/
noncomputable def columnι (n : ℤ) (i : ℕ) (m : ℤ) (h : m + 2 * i = n) :
    K.X m ⟶ ((ofCochainComplex C).obj K).cyclic.X n :=
  (K.XIsoOfEq (by omega)).hom ≫ ((ofCochainComplex C).obj K).cyclicι n i

variable {K} in
/-- Two morphisms out of `CC(K, 0, d)_n` agreeing on every column are equal. -/
lemma column_hom_ext {n : ℤ} {Z : C}
    {f g : ((ofCochainComplex C).obj K).cyclic.X n ⟶ Z}
    (w : ∀ (i : ℕ) (m : ℤ) (h : m + 2 * i = n),
      columnι K n i m h ≫ f = columnι K n i m h ≫ g) : f = g :=
  cyclic_hom_ext _ fun i ↦ by
    simpa [columnι] using w i (n - 2 * i) (by omega)

/-- The morphism out of `CC(K, 0, d)_n` given by `φ i m` on the column of `u ^ (-i)`. -/
noncomputable def columnDesc (n : ℤ) {Z : C}
    (φ : ∀ (i : ℕ) (m : ℤ), m + 2 * i = n → (K.X m ⟶ Z)) :
    ((ofCochainComplex C).obj K).cyclic.X n ⟶ Z :=
  cyclicDesc _ n fun i ↦ φ i (n - 2 * i) (by omega)

/-- On the column of `u ^ (-i)`, `columnDesc K n φ` is `φ i m`. -/
@[reassoc (attr := simp)]
lemma columnι_desc (n : ℤ) {Z : C}
    (φ : ∀ (i : ℕ) (m : ℤ), m + 2 * i = n → (K.X m ⟶ Z)) (i : ℕ) (m : ℤ) (h : m + 2 * i = n) :
    columnι K n i m h ≫ columnDesc K n φ = φ i m h := by
  obtain rfl : m = n - 2 * i := by omega
  simp [columnι, columnDesc]

/-- The differential of `CC(K, 0, d)` vanishes on the column of `u ^ 0`. -/
@[reassoc (attr := simp)]
lemma columnι_d_zero (n n' : ℤ) (m : ℤ) (h : m + 2 * (0 : ℕ) = n) :
    columnι K n 0 m h ≫ ((ofCochainComplex C).obj K).cyclic.d n n' = 0 := by
  rw [columnι, Category.assoc, cyclicι_d_zero]
  simp

/-- The differential of `CC(K, 0, d)` is `d` from the column of `u ^ (-(i + 1))` to that of
`u ^ (-i)`. -/
@[reassoc]
lemma columnι_d_succ (n n' : ℤ) (i : ℕ) (m m' : ℤ)
    (h : m + 2 * (i + 1 : ℕ) = n) (h' : m' + 2 * i = n') :
    columnι K n (i + 1) m h ≫ ((ofCochainComplex C).obj K).cyclic.d n n' =
      K.d m m' ≫ columnι K n' i m' h' := by
  obtain rfl : m = n - 2 * (i + 1 : ℕ) := by omega
  obtain rfl : m' = n' - 2 * i := by omega
  simp [columnι]

/-- Multiplication by `u` vanishes on the column of `u ^ 0`. -/
@[reassoc (attr := simp)]
lemma columnι_cyclicS_f_zero (n m : ℤ) (h : m + 2 * (0 : ℕ) = n) :
    columnι K n 0 m h ≫ ((ofCochainComplex C).obj K).cyclicS.f n = 0 := by
  rw [columnι, Category.assoc, cyclicι_cyclicS_f_zero, comp_zero]

/-- Multiplication by `u` is the identity from the column of `u ^ (-(i + 1))` in degree `n` to that
of `u ^ (-i)` in degree `n - 2`. -/
@[reassoc (attr := simp)]
lemma columnι_cyclicS_f_succ (n : ℤ) (i : ℕ) (m : ℤ)
    (h : m + 2 * (i + 1 : ℕ) = n) :
    columnι K n (i + 1) m h ≫ ((ofCochainComplex C).obj K).cyclicS.f n =
      columnι K (n - 2) i m (by omega) := by
  rw [columnι, Category.assoc, cyclicι_cyclicS_f_succ, ofCochainComplex_obj_complex_XIsoOfEq,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, columnι]

variable {K} in
/-- The inclusions of the columns are natural. -/
@[reassoc (attr := simp)]
lemma columnι_naturality {L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) (i : ℕ) (m : ℤ)
    (h : m + 2 * i = n) :
    columnι K n i m h ≫ (cyclicMap ((ofCochainComplex C).map f)).f n =
      f.f m ≫ columnι L n i m h := by
  obtain rfl : m = n - 2 * i := by omega
  simp [columnι]

end Preadditive

section Abelian

variable [Abelian C] [HasCoproductsOfShape ℕ C] (K : CochainComplex C ℤ)

/-- The inclusion of the column of `u ^ (-(i + 1))` into the cyclic complex around degree `n`: it is
the column of `u ^ (-(i + 2))` in degree `n + 1` and that of `u ^ (-i)` in degree `n - 1`. -/
@[simps]
private noncomputable def cyclicColumnMap (n : ℤ) (i : ℕ) (m : ℤ) (h : m + 2 * (i + 1 : ℕ) = n) :
    K.sc m ⟶ ((ofCochainComplex C).obj K).cyclic.sc n where
  τ₁ := columnι K _ (i + 2) _ (by simp; omega)
  τ₂ := columnι K n (i + 1) m h
  τ₃ := columnι K _ i _ (by simp; omega)
  comm₁₂ := columnι_d_succ ..
  comm₂₃ := columnι_d_succ ..

/-- The map `H^m(K) ⟶ HC_n(K, 0, d)`, for `m = n - 2 (i + 1)`, placing a cocycle in the column of
`u ^ (-(i + 1))`. -/
noncomputable def homologyToCyclicHomology (n : ℤ) (i : ℕ) (m : ℤ)
    (h : m + 2 * (i + 1 : ℕ) = n) :
    K.homology m ⟶ ((ofCochainComplex C).obj K).cyclic.homology n :=
  ShortComplex.homologyMap (cyclicColumnMap K n i m h)

/-- `homologyToCyclicHomology` sends the class of a cocycle to the class of the cycle consisting of
this cocycle in the column of `u ^ (-(i + 1))`. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyToCyclicHomology (n : ℤ) (i : ℕ) (m : ℤ)
    (h : m + 2 * (i + 1 : ℕ) = n) :
    K.homologyπ m ≫ homologyToCyclicHomology K n i m h =
      ((ofCochainComplex C).obj K).cyclic.liftCycles
          (K.iCycles m ≫ columnι K n (i + 1) m h) (n - 1) (by simp)
          (by rw [Category.assoc, columnι_d_succ K n (n - 1) i m (m + 1) h
            (by omega), iCycles_d_assoc, zero_comp]) ≫
        ((ofCochainComplex C).obj K).cyclic.homologyπ n := by
  refine (ShortComplex.homologyπ_naturality (cyclicColumnMap K n i m h)).trans ?_
  refine congrArg (· ≫ _) ((cancel_mono (((ofCochainComplex C).obj K).cyclic.iCycles n)).1 ?_)
  rw [liftCycles_i]
  exact ShortComplex.cyclesMap_i _

/-- The map `K_m / d K_{m - 1} ⟶ HC_n(K, 0, d)`, for `m = n`, placing an element of `K_n` in the
column of `u ^ 0`. -/
noncomputable def opcyclesToCyclicHomology (n m : ℤ) (h : m = n) :
    K.opcycles m ⟶ ((ofCochainComplex C).obj K).cyclic.homology n :=
  K.descOpcycles (((ofCochainComplex C).obj K).cyclic.liftCycles
      (columnι K n 0 m (by simpa using h)) (n - 1) (by simp) (by simp) ≫
        ((ofCochainComplex C).obj K).cyclic.homologyπ n) (m - 1) (by simp) (by
    rw [comp_liftCycles_assoc]
    exact liftCycles_homologyπ_eq_zero_of_boundary _ _ _ _
      (columnι K (n + 1) 1 (m - 1) (by omega))
      (columnι_d_succ ..).symm)

/-- `opcyclesToCyclicHomology` sends the class of an element of `K_n` to the class of the cycle
consisting of this element in the column of `u ^ 0`. -/
@[reassoc (attr := simp)]
lemma pOpcycles_opcyclesToCyclicHomology (n m : ℤ) (h : m = n) :
    K.pOpcycles m ≫ opcyclesToCyclicHomology K n m h =
      ((ofCochainComplex C).obj K).cyclic.liftCycles
        (columnι K n 0 m (by simpa using h)) (n - 1) (by simp) (by simp) ≫
          ((ofCochainComplex C).obj K).cyclic.homologyπ n :=
  K.p_descOpcycles ..

/-- The map `I : HH_n ⟶ HC_n` for `(K, 0, d)`, where `HH_n = K_n`, is the projection of `K_n` onto
`K_n / d K_{n - 1}` followed by `opcyclesToCyclicHomology`. -/
lemma homologyMap_toCyclic (n : ℤ) :
    homologyMap ((ofCochainComplex C).obj K).toCyclic n =
      (ofCochainComplexHomologyIso K n).hom ≫ K.pOpcycles n ≫
        opcyclesToCyclicHomology K n n rfl := by
  rw [← cancel_epi (homologyπ _ _), homologyπ_naturality,
    homologyπ_ofCochainComplexHomologyIso_hom_assoc, pOpcycles_opcyclesToCyclicHomology,
    comp_liftCycles_assoc]
  refine congrArg (· ≫ _) ((cancel_mono (iCycles _ _)).1 ?_)
  rw [cyclesMap_i, liftCycles_i, toCyclic_f, ofCochainComplex_obj_complex_XIsoOfEq, columnι]

variable {K} in
/-- `opcyclesToCyclicHomology` is natural. -/
@[reassoc (attr := simp)]
lemma opcyclesToCyclicHomology_naturality {L : CochainComplex C ℤ} (f : K ⟶ L) (n m : ℤ)
    (h : m = n) :
    opcyclesToCyclicHomology K n m h ≫ homologyMap (cyclicMap ((ofCochainComplex C).map f)) n =
      opcyclesMap f m ≫ opcyclesToCyclicHomology L n m h := by
  rw [← cancel_epi (K.pOpcycles m), pOpcycles_opcyclesToCyclicHomology_assoc,
    p_opcyclesMap_assoc, pOpcycles_opcyclesToCyclicHomology, homologyπ_naturality,
    liftCycles_comp_cyclesMap_assoc, comp_liftCycles_assoc]
  simp only [columnι_naturality]

variable {K} in
/-- `homologyToCyclicHomology` is natural. -/
@[reassoc (attr := simp)]
lemma homologyToCyclicHomology_naturality {L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) (i : ℕ)
    (m : ℤ) (h : m + 2 * (i + 1 : ℕ) = n) :
    homologyToCyclicHomology K n i m h ≫ homologyMap (cyclicMap ((ofCochainComplex C).map f)) n =
      homologyMap f m ≫ homologyToCyclicHomology L n i m h := by
  rw [← cancel_epi (K.homologyπ m), homologyπ_homologyToCyclicHomology_assoc,
    homologyπ_naturality_assoc, homologyπ_homologyToCyclicHomology, homologyπ_naturality,
    liftCycles_comp_cyclesMap_assoc, comp_liftCycles_assoc]
  simp only [Category.assoc, columnι_naturality, cyclesMap_i_assoc]

/-- `S` vanishes on the image of `K_n / d K_{n - 1}`. -/
@[reassoc (attr := simp)]
lemma opcyclesToCyclicHomology_cyclicHomologyS (n m : ℤ) (h : m = n) :
    opcyclesToCyclicHomology K n m h ≫ ((ofCochainComplex C).obj K).cyclicHomologyS n = 0 := by
  have h₀ : ((ofCochainComplex C).obj K).cyclic.liftCycles (i := n - 2) (0 : K.X m ⟶ _)
      (n - 2 - 1) (by simp)
      zero_comp = 0 := by
    rw [← cancel_mono (iCycles _ _), liftCycles_i, zero_comp]
  rw [← cancel_epi (K.pOpcycles m), pOpcycles_opcyclesToCyclicHomology_assoc,
    liftCycles_homologyπ_cyclicHomologyS_of_eq _ _ zero_comp (columnι_cyclicS_f_zero ..), h₀,
    zero_comp, comp_zero]

/-- On the summand `H^{n - 2}(K)`, the map `S` is the inclusion of `H^{n - 2}(K)` into
`K_{n - 2} / d K_{n - 3}`. -/
@[reassoc (attr := simp)]
lemma homologyToCyclicHomology_cyclicHomologyS_zero (n m : ℤ) (h : m + 2 * (0 + 1 : ℕ) = n) :
    homologyToCyclicHomology K n 0 m h ≫ ((ofCochainComplex C).obj K).cyclicHomologyS n =
      K.homologyι m ≫ opcyclesToCyclicHomology K (n - 2) m (by omega) := by
  rw [← cancel_epi (K.homologyπ m), homologyπ_homologyToCyclicHomology_assoc,
    homology_π_ι_assoc, pOpcycles_opcyclesToCyclicHomology, comp_liftCycles_assoc]
  exact liftCycles_homologyπ_cyclicHomologyS_of_eq _ _ _ <| by
    rw [Category.assoc, columnι_cyclicS_f_succ]

/-- On the summand `H^m(K)` with `m = n - 2 (i + 2)`, the map `S` is the identity onto the same
summand of `HC_{n - 2}`. -/
@[reassoc (attr := simp)]
lemma homologyToCyclicHomology_cyclicHomologyS_succ (n : ℤ) (i : ℕ) (m : ℤ)
    (h : m + 2 * (i + 1 + 1 : ℕ) = n) :
    homologyToCyclicHomology K n (i + 1) m h ≫ ((ofCochainComplex C).obj K).cyclicHomologyS n =
      homologyToCyclicHomology K (n - 2) i m (by omega) := by
  rw [← cancel_epi (K.homologyπ m), homologyπ_homologyToCyclicHomology_assoc,
    homologyπ_homologyToCyclicHomology]
  exact liftCycles_homologyπ_cyclicHomologyS_of_eq _ _ _ <| by
    rw [Category.assoc, columnι_cyclicS_f_succ]

/-! ### The columns of the cyclic complex around degree `n` -/

open scoped ZeroObject in
/-- The last term of `cyclicColumn`: `K_{n - 2 i + 1}` for `i ≥ 1`, and zero for `i = 0`. -/
private noncomputable abbrev cyclicColumnX₃ (n : ℤ) : ℕ → C
  | 0 => 0
  | i + 1 => K.X ((ComplexShape.up ℤ).next (n - 2 * (i + 1 : ℕ)))

/-- The second map of `cyclicColumn`: `d` for `i ≥ 1`, and zero for `i = 0`. -/
private noncomputable def cyclicColumnG (n : ℤ) :
    ∀ i : ℕ, K.X (n - 2 * i) ⟶ cyclicColumnX₃ K n i
  | 0 => 0
  | i + 1 => K.d (n - 2 * (i + 1 : ℕ)) _

/-- The short complexes `K_{n - 2 i - 1} ⟶ K_{n - 2 i} ⟶ K_{n - 2 i + 1}`, with the last term
replaced by zero when `i = 0`. -/
private noncomputable abbrev cyclicColumn (n : ℤ) (i : ℕ) : ShortComplex C where
  X₁ := K.X ((ComplexShape.up ℤ).prev (n - 2 * i))
  X₂ := K.X (n - 2 * i)
  X₃ := cyclicColumnX₃ K n i
  f := K.d _ _
  g := cyclicColumnG K n i
  zero := by
    cases i with
    | zero => exact comp_zero
    | succ i => exact K.d_comp_d _ _ _

/-- The last component of `cyclicColumnι`. -/
private noncomputable def cyclicColumnι₃ (n : ℤ) :
    ∀ i, cyclicColumnX₃ K n i ⟶ ((ofCochainComplex C).obj K).cyclic.X
      ((ComplexShape.down ℤ).next n)
  | 0 => 0
  | i + 1 => columnι K _ i _ (by simp; omega)

/-- The inclusion of the column of `u ^ (-i)` into the cyclic complex around degree `n`. -/
@[simps]
private noncomputable def cyclicColumnι (n : ℤ) (i : ℕ) :
    cyclicColumn K n i ⟶ ((ofCochainComplex C).obj K).cyclic.sc n where
  τ₁ := columnι K _ (i + 1)
    ((ComplexShape.up ℤ).prev (n - 2 * i)) (by simp; omega)
  τ₂ := columnι K n i (n - 2 * i) (by omega)
  τ₃ := cyclicColumnι₃ K n i
  comm₁₂ := columnι_d_succ ..
  comm₂₃ := by
    cases i with
    | zero => exact (columnι_d_zero ..).trans zero_comp.symm
    | succ i =>
      exact columnι_d_succ K _ _ i (n - 2 * (i + 1 : ℕ))
        ((ComplexShape.up ℤ).next (n - 2 * (i + 1 : ℕ))) (by omega) (by simp; omega)

section Desc

variable {n : ℤ} {S : ShortComplex C}

/-- `cyclicColumnsDesc` on the column of `u ^ (-i)` in degree `n + 1`. -/
private noncomputable def descComponent₁ (ι : ∀ i, cyclicColumn K n i ⟶ S)
    (n' : ℤ) (hn : n' = n + 1) :
    ∀ (i : ℕ) (m : ℤ), m + 2 * i = n' → (K.X m ⟶ S.X₁)
  | 0, _, _ => 0
  | i + 1, m, h => (K.XIsoOfEq (show m = (ComplexShape.up ℤ).prev (n - 2 * i) by simp; omega)).hom ≫
    (ι i).τ₁

/-- `cyclicColumnsDesc` on the column of `u ^ (-i)` in degree `n`. -/
private noncomputable def descComponent₂ (ι : ∀ i, cyclicColumn K n i ⟶ S)
    (i : ℕ) (m : ℤ) (h : m + 2 * i = n) : K.X m ⟶ S.X₂ :=
  (K.XIsoOfEq (show m = n - 2 * i by omega)).hom ≫ (ι i).τ₂

/-- `cyclicColumnsDesc` on the column of `u ^ (-i)` in degree `n - 1`. -/
private noncomputable def descComponent₃ (ι : ∀ i, cyclicColumn K n i ⟶ S)
    (n' : ℤ) (hn : n' + 1 = n) (i : ℕ) (m : ℤ) (h : m + 2 * i = n') : K.X m ⟶ S.X₃ :=
  (K.XIsoOfEq (show m = (ComplexShape.up ℤ).next (n - 2 * (i + 1 : ℕ)) by simp; omega)).hom ≫
    (ι (i + 1)).τ₃

/-- The map out of the cyclic complex around degree `n` given by maps on the columns. -/
private noncomputable def cyclicColumnsDesc (ι : ∀ i, cyclicColumn K n i ⟶ S) :
    ((ofCochainComplex C).obj K).cyclic.sc n ⟶ S where
  τ₁ := columnDesc K _ (descComponent₁ K ι ((ComplexShape.down ℤ).prev n) (by simp))
  τ₂ := columnDesc K n (descComponent₂ K ι)
  τ₃ := columnDesc K _ (descComponent₃ K ι ((ComplexShape.down ℤ).next n) (by simp))
  comm₁₂ := column_hom_ext fun i m h ↦ by
    have hn : (ComplexShape.down ℤ).prev n = n + 1 := by simp
    cases i with
    | zero => simp [descComponent₁]
    | succ i =>
      have h₁ := (ι i).comm₁₂
      dsimp at h₁ ⊢
      rw [columnι_d_succ_assoc K _ _ i m (m + 1) h (by omega)]
      simp [descComponent₁, descComponent₂, h₁]
  comm₂₃ := column_hom_ext fun i m h ↦ by
    have hn : (ComplexShape.down ℤ).next n = n - 1 := by simp
    have h₁ := (ι i).comm₂₃
    cases i with
    | zero =>
      dsimp at h₁ ⊢
      simp [descComponent₂, h₁, cyclicColumnG]
    | succ i =>
      dsimp only [cyclicColumnG] at h₁
      dsimp only [shortComplexFunctor_obj_g]
      rw [columnι_d_succ_assoc K _ _ i m (m + 1) h (by omega)]
      simp [descComponent₂, descComponent₃, h₁]

private lemma cyclicColumnι_desc (ι : ∀ i, cyclicColumn K n i ⟶ S) (i : ℕ) :
    cyclicColumnι K n i ≫ cyclicColumnsDesc K ι = ι i := by
  ext
  · refine (columnι_desc K _ (descComponent₁ K ι _ _) (i + 1) _ (by simp; omega)).trans ?_
    simp [descComponent₁]
  · refine (columnι_desc K n (descComponent₂ K ι) i _ (by omega)).trans ?_
    simp [descComponent₂]
  · cases i with
    | zero => exact (isZero_zero C).eq_of_src _ _
    | succ i =>
      refine (columnι_desc K _ (descComponent₃ K ι _ _) i _ (by simp; omega)).trans ?_
      simp [descComponent₃]

end Desc

private lemma cyclicColumnsDesc_ι_τ₂ {n : ℤ} {S : ShortComplex C}
    (ι : ∀ i, cyclicColumn K n i ⟶ S) (f : S ⟶ ((ofCochainComplex C).obj K).cyclic.sc n)
    (hf : ∀ i, ι i ≫ f = cyclicColumnι K n i) :
    (cyclicColumnsDesc K ι ≫ f).τ₂ = 𝟙 _ :=
  column_hom_ext fun i m h ↦ by
    obtain rfl : m = n - 2 * i := by omega
    refine (columnι_desc_assoc ..).trans ?_
    simpa [descComponent₂] using congrArg ShortComplex.Hom.τ₂ (hf i)

private lemma isIso_homologyMap_desc (n : ℤ) :
    IsIso (ShortComplex.homologyMap (Sigma.desc (cyclicColumnι K n))) := by
  refine ⟨ShortComplex.homologyMap (cyclicColumnsDesc K (Sigma.ι (cyclicColumn K n))), ?_, ?_⟩
  · rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_id]
    congr 1
    exact Sigma.hom_ext _ _ fun i ↦ by simp [cyclicColumnι_desc]
  · rw [← ShortComplex.homologyMap_comp]
    have h : (cyclicColumnsDesc K (Sigma.ι (cyclicColumn K n)) ≫
        Sigma.desc (cyclicColumnι K n)).τ₂ = 𝟙 _ := cyclicColumnsDesc_ι_τ₂ K _ _ (by simp)
    rw [← ShortComplex.homologyMap_id]
    exact ShortComplex.homologyMap_eq_of_τ₂_eq h

/-- The quotient `K_n / d K_{n - 1}` is the homology of the column `i = 0`. -/
private lemma exists_opcycles_iso (n : ℤ) :
    ∃ e : K.opcycles (n - 2 * (0 : ℕ)) ≅ (cyclicColumn K n 0).homology,
      opcyclesToCyclicHomology K n _ (by simp) =
        e.hom ≫ ShortComplex.homologyMap (cyclicColumnι K n 0) := by
  let S := cyclicColumn K n 0
  let t : K.sc (n - 2 * (0 : ℕ)) ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := 0
      comm₂₃ := (Category.id_comp _).trans comp_zero.symm }
  have hg : S.g = 0 := rfl
  have : IsIso S.homologyι := S.isIso_homologyι hg
  have : IsIso S.iCycles := S.isIso_iCycles hg
  have : IsIso (ShortComplex.opcyclesMap t) :=
    ShortComplex.isIso_opcyclesMap_of_isIso_of_epi' t (inferInstanceAs (IsIso (𝟙 _)))
      (inferInstanceAs (Epi (𝟙 _)))
  refine ⟨asIso (ShortComplex.opcyclesMap t) ≪≫ (asIso S.homologyι).symm, ?_⟩
  rw [← cancel_epi (K.pOpcycles _), pOpcycles_opcyclesToCyclicHomology, ← cancel_epi S.iCycles]
  have h₁ : S.iCycles ≫ K.pOpcycles _ ≫ ShortComplex.opcyclesMap t =
      S.homologyπ ≫ S.homologyι := by
    rw [S.homology_π_ι]
    exact _ ≫= ((ShortComplex.p_opcyclesMap t).trans (Category.id_comp _))
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    reassoc_of% h₁, IsIso.hom_inv_id_assoc, ShortComplex.homologyπ_naturality,
    comp_liftCycles_assoc]
  refine congrArg (· ≫ _) ((cancel_mono (((ofCochainComplex C).obj K).cyclic.iCycles n)).1 ?_)
  exact (liftCycles_i ..).trans (ShortComplex.cyclesMap_i (cyclicColumnι K n 0)).symm

variable [HasExactColimitsOfShape (Discrete ℕ) C]

private lemma nonempty_isColimit (n : ℤ) :
    Nonempty (IsColimit (Cofan.mk (((ofCochainComplex C).obj K).cyclic.homology n) fun i ↦
      ShortComplex.homologyMap (cyclicColumnι K n i))) := by
  have h := sigmaComparison_map_desc (ShortComplex.homologyFunctor C) (cyclicColumn K n) _
    (cyclicColumnι K n)
  have := isIso_homologyMap_desc K n
  rw [Cofan.nonempty_isColimit_iff_isIso_sigmaDesc]
  exact h ▸ IsIso.comp_isIso' inferInstance this

private lemma isIso_desc (n : ℤ) :
    IsIso (biprod.desc (opcyclesToCyclicHomology K n n rfl) (Sigma.desc fun i : ℕ ↦
      homologyToCyclicHomology K n i (n - 2 * (i + 1)) (by omega))) := by
  obtain ⟨hc⟩ := nonempty_isColimit K n
  let G (i : ℕ) : C := K.homology (n - 2 * (i + 1 : ℕ))
  let b (i : ℕ) : G i ⟶ ((ofCochainComplex C).obj K).cyclic.homology n :=
    homologyToCyclicHomology K n i _ (by omega)
  -- replace the degrees of the summands by those of the columns
  suffices H : ∀ m (h : m = n) (k : ℕ → ℤ) (hk : ∀ i, k i + 2 * (i + 1 : ℕ) = n),
      IsIso (biprod.desc (opcyclesToCyclicHomology K n m h)
        (Sigma.desc fun i ↦ homologyToCyclicHomology K n i (k i) (hk i))) from H n rfl _ _
  intro m h k hk
  obtain rfl : m = n - 2 * (0 : ℕ) := by simpa using h
  obtain rfl : k = fun i : ℕ ↦ n - 2 * (i + 1 : ℕ) := funext fun i ↦ by have := hk i; omega
  obtain ⟨e, he⟩ := exists_opcycles_iso K n
  let d : ((ofCochainComplex C).obj K).cyclic.homology n ⟶ K.opcycles _ ⊞ ∐ G :=
    Cofan.IsColimit.desc hc fun
      | 0 => e.inv ≫ biprod.inl
      | i + 1 => Sigma.ι G i ≫ biprod.inr
  have h₀ : ShortComplex.homologyMap (cyclicColumnι K n 0) ≫ d = e.inv ≫ biprod.inl :=
    Cofan.IsColimit.fac hc _ 0
  have h₁ (i : ℕ) : b i ≫ d = Sigma.ι G i ≫ biprod.inr := Cofan.IsColimit.fac hc _ (i + 1)
  refine ⟨d, biprod.hom_ext' _ _ ?_ (Sigma.hom_ext _ _ fun i ↦ ?_),
    Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_⟩
  · rw [biprod.inl_desc_assoc, he, Category.assoc, h₀, e.hom_inv_id_assoc, Category.comp_id]
  · rw [biprod.inr_desc_assoc, Sigma.ι_comp_desc_assoc, h₁, Category.comp_id]
  · cases i with
    | zero =>
      -- the maps of the cofan `hc` are those of the columns by definition
      change ShortComplex.homologyMap (cyclicColumnι K n 0) ≫ d ≫ _ =
        ShortComplex.homologyMap (cyclicColumnι K n 0) ≫ 𝟙 _
      rw [reassoc_of% h₀, biprod.inl_desc, he, e.inv_hom_id_assoc, Category.comp_id]
    | succ i =>
      -- the columns `i + 1` of `cyclicColumn` and of `cyclicColumnMap` agree by definition
      change b i ≫ d ≫ _ = b i ≫ 𝟙 _
      rw [reassoc_of% h₁ i, biprod.inr_desc, Sigma.ι_comp_desc, Category.comp_id]

/-- **Cyclic homology of a mixed complex with `b = 0`**:
`HC_n(K, 0, d) ≅ K_n / d K_{n - 1} ⊕ H^{n - 2}(K) ⊕ H^{n - 4}(K) ⊕ ⋯`. The summands are included by
`opcyclesToCyclicHomology` and `homologyToCyclicHomology`. -/
noncomputable def cyclicHomologyIso (n : ℤ) :
    K.opcycles n ⊞ ∐ (fun i : ℕ ↦ K.homology (n - 2 * (i + 1))) ≅
      ((ofCochainComplex C).obj K).cyclic.homology n :=
  have := isIso_desc K n
  asIso (biprod.desc (opcyclesToCyclicHomology K n n rfl)
    (Sigma.desc fun i : ℕ ↦ homologyToCyclicHomology K n i (n - 2 * (i + 1)) (by omega)))

/-- On the first summand, `cyclicHomologyIso` is `opcyclesToCyclicHomology`. -/
@[reassoc (attr := simp)]
lemma inl_cyclicHomologyIso_hom (n : ℤ) :
    biprod.inl ≫ (cyclicHomologyIso K n).hom = opcyclesToCyclicHomology K n n rfl :=
  biprod.inl_desc ..

/-- On the summand `H^{n - 2 (i + 1)}(K)`, `cyclicHomologyIso` is `homologyToCyclicHomology`. -/
@[reassoc (attr := simp)]
lemma ι_inr_cyclicHomologyIso_hom (n : ℤ) (i : ℕ) :
    Sigma.ι (fun i : ℕ ↦ K.homology (n - 2 * (i + 1))) i ≫ biprod.inr ≫
        (cyclicHomologyIso K n).hom =
      homologyToCyclicHomology K n i (n - 2 * (i + 1)) (by omega) := by
  simp [cyclicHomologyIso]

/-- **The map `S` for a mixed complex with `b = 0`**: under the decomposition
`HC_n(K, 0, d) ≅ K_n / d K_{n - 1} ⊕ H^{n - 2}(K) ⊕ H^{n - 4}(K) ⊕ ⋯`, the map
`S : HC_n ⟶ HC_{n - 2}` is the projection away from `K_n / d K_{n - 1}`, followed by the inclusion
of `H^{n - 2}(K)` into the first summand `K_{n - 2} / d K_{n - 3}` of `HC_{n - 2}` and the identity
on the other summands. -/
theorem cyclicHomologyIso_hom_cyclicHomologyS (n : ℤ) :
    (cyclicHomologyIso K n).hom ≫ ((ofCochainComplex C).obj K).cyclicHomologyS n =
      biprod.snd ≫ Sigma.desc fun
        | 0 => K.homologyι _ ≫ opcyclesToCyclicHomology K (n - 2) _ (by simp)
        | i + 1 => homologyToCyclicHomology K (n - 2) i _ (by omega) := by
  refine biprod.hom_ext' _ _ (by simp) (Sigma.hom_ext _ _ fun i ↦ ?_)
  rw [ι_inr_cyclicHomologyIso_hom_assoc, biprod.inr_snd_assoc, Sigma.ι_comp_desc]
  cases i with
  | zero => exact homologyToCyclicHomology_cyclicHomologyS_zero ..
  | succ i => exact homologyToCyclicHomology_cyclicHomologyS_succ ..

end Abelian

end MixedComplex.OfCochainComplex

end TauCeti
