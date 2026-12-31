/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import TauCeti.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Brutal truncations of cochain complexes

For a cochain complex `K` over a category with zero morphisms and a zero object, the brutal
truncation `K.stupidTrunc (ComplexShape.embeddingUpIntLE n)` keeps the terms of `K` in degrees
`≤ n` and replaces the others by zero. The differentials of `K` go up in degree, so this truncation
is a quotient complex of `K`: Mathlib's projection
`K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)` is an isomorphism in every degree `≤ n` and
zero in every degree `> n`. The projection of an extended complex `K.extend e` onto its brutal
truncation is the extension of the identification of `K` with the restriction of `K.extend e`
(`HomologicalComplex.πStupidTrunc_extend`). For any embedding, a term of a brutal truncation
vanishes where the term of the complex does (`HomologicalComplex.isZero_stupidTrunc_X_of_isZero`),
and more generally
any property of objects invariant under isomorphism and true for zero objects passes from a term
of the complex to that of the truncation (`HomologicalComplex.prop_stupidTrunc_X`). For a complex
of complexes, such as a double complex, the truncation keeps the inner complexes exact
(`HomologicalComplex.acyclic_stupidTrunc_X`) and vanishes in each bidegree where the complex of
complexes does (`HomologicalComplex.isZero_stupidTrunc_X_X`). The brutal truncations in degrees
`≥ n` and `≤ n` of a complex vanishing outside `[a, b]` vanish outside `[n, b]` and `[a, n]`
(`CochainComplex.isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero`,
`CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X_of_isZero`).

When `K` vanishes in degrees `> n + 1`, its top term `K.X (n + 1)` placed in degree `n + 1` is a
subcomplex, and the two maps form the short complex `CochainComplex.topShortComplex K n`

```text
K.X (n + 1)[-(n + 1)] ⟶ K ⟶ K.stupidTrunc (embeddingUpIntLE n),
```

which, in the preadditive setting, is split in each degree
(`CochainComplex.topShortComplexSplitting`). Degreewise split short exact sequences of complexes
give distinguished triangles in the homotopy category, so this is the step of an induction on the
length of a bounded complex: it expresses a bounded complex as an extension of a shorter one by a
complex concentrated in a single degree.

For any `n`, the inclusion of the brutal truncation `σ^{≥ n + 1} K` in the degrees `> n` and the
projection onto `σ^{≤ n} K` form the short complex `CochainComplex.stupidTruncShortComplex K n`

```text
σ^{≥ n + 1} K ⟶ K ⟶ σ^{≤ n} K,
```

which is split in each degree (`CochainComplex.stupidTruncShortComplexSplitting`). For a complex of
complexes, a double complex, it splits off the columns `> n`, which is how the total complex of a
double complex is filtered by its columns. The inclusion `σ^{≥ n} K ⟶ K` is an
isomorphism in every degree `≥ n` (`CochainComplex.isIso_ιStupidTrunc_embeddingUpIntGE_f`), so
over any category with homology the inclusion `σ^{≥ n} K ⟶ K` is an epimorphism on cohomology
in degrees `≥ n` (`CochainComplex.epi_homologyMap_ιStupidTruncGE`) and an isomorphism in degrees
`> n` (`CochainComplex.isIso_homologyMap_ιStupidTruncGE`). In the lowest degree `n` of
`σ^{≥ n} K` it is a monomorphism on cohomology exactly when the differential of `K` into `K.X n`
vanishes (`CochainComplex.mono_homologyMap_ιStupidTruncGE_iff`).
Dually the projection
`K ⟶ σ^{≤ n} K` is a quasi-isomorphism in degrees `< n`
(`CochainComplex.quasiIsoAt_πStupidTruncLE`), so the truncation `σ^{≤ n} K` has no
cohomology in degrees `< n` if `K` has none
(`CochainComplex.isGE_stupidTrunc_embeddingUpIntLE`).
For a diagram `G` of cochain complexes, these short complexes form a short complex of diagrams
`CategoryTheory.Functor.stupidTruncShortComplex G n`, whose maps are Mathlib's natural
transformations `ComplexShape.Embedding.ιStupidTruncNatTrans` and
`ComplexShape.Embedding.πStupidTruncNatTrans`.

When `C` has equalizers, the kernel of `K ⟶ σ^{≤ n} K` is the brutal truncation `σ^{≥ n + 1} K`,
the subcomplex of the terms of `K` in degrees `> n`. These subcomplexes exhaust `K`: the
sequence `σ^{≥ 0} K ⟶ σ^{≥ -1} K ⟶ σ^{≥ -2} K ⟶ ⋯` has colimit `K`, because in each degree its
inclusions into `K` are eventually isomorphisms. This writes a complex which is bounded above as a
sequential colimit of bounded complexes.

## Main definitions

* `CochainComplex.ιTop K n`: the inclusion of the top term of a complex vanishing in degrees
  `> n`.
* `CochainComplex.topShortComplex K n` and `CochainComplex.topShortComplexSplitting K n`: the
  degreewise split short complex splitting off the top term.
* `CochainComplex.stupidTruncShortComplex K n` and
  `CochainComplex.stupidTruncShortComplexSplitting K n`: the degreewise split short complex
  `σ^{≥ n + 1} K ⟶ K ⟶ σ^{≤ n} K`.
* `CategoryTheory.Functor.stupidTruncShortComplex G n`: the short complex
  `σ^{≥ n + 1} G ⟶ G ⟶ σ^{≤ n} G` of a diagram `G` of cochain complexes.
* `CochainComplex.stupidTruncGESequence K`: the sequence of brutal truncations `σ^{≥ -m} K`,
  realized as the kernels of the projections `K ⟶ σ^{≤ -m-1} K`, and
  `CochainComplex.stupidTruncGESequenceMap φ`, the morphism of these sequences induced by a
  morphism of complexes `φ`.
* `CochainComplex.isColimitStupidTruncGESequenceCocone K`: `K` is the colimit of this sequence.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C] {ι ι' : Type*}
  {c : ComplexShape ι} {c' : ComplexShape ι'} (K : HomologicalComplex C c') (e : c.Embedding c')
  [e.IsRelIff]

/-- A property of objects which is invariant under isomorphism and holds for zero objects holds
for a term of a brutal truncation as soon as it holds for the corresponding term of the complex:
that term of the truncation is either isomorphic to it or zero. -/
lemma prop_stupidTrunc_X (P : C → Prop) (hP : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)
    (hP₀ : ∀ X : C, IsZero X → P X) {i' : ι'} (h : P (K.X i')) :
    P ((K.stupidTrunc e).X i') := by
  by_cases h' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := h'
    exact hP (K.stupidTruncXIso e hi).symm h
  · exact hP₀ _ (K.isZero_stupidTrunc_X e i' (by simpa using h'))

/-- A term of a brutal truncation vanishes where the corresponding term of the complex does. -/
lemma isZero_stupidTrunc_X_of_isZero {i' : ι'} (h : IsZero (K.X i')) :
    IsZero ((K.stupidTrunc e).X i') :=
  K.prop_stupidTrunc_X e IsZero (fun φ h ↦ h.of_iso φ.symm) (fun _ h ↦ h) h

variable {ι₂ : Type*} {c₂ : ComplexShape ι₂} (L : HomologicalComplex (HomologicalComplex C c₂) c')

/-- A term of a brutal truncation of a complex of complexes, such as a double complex, vanishes
where the corresponding term of the complex of complexes does. -/
lemma isZero_stupidTrunc_X_X {i' : ι'} {j : ι₂} (h : IsZero ((L.X i').X j)) :
    IsZero (((L.stupidTrunc e).X i').X j) :=
  L.prop_stupidTrunc_X e (fun X ↦ IsZero (X.X j))
    (fun φ h ↦ h.of_iso ((eval C c₂ j).mapIso φ.symm))
    (fun _ h ↦ (eval C c₂ j).map_isZero h) h

/-- A brutal truncation of a complex of exact complexes, such as a double complex with exact
columns, is a complex of exact complexes. -/
lemma acyclic_stupidTrunc_X (hL : ∀ i', (L.X i').Acyclic) (i' : ι') :
    ((L.stupidTrunc e).X i').Acyclic :=
  L.prop_stupidTrunc_X e Acyclic (fun φ h n ↦ (h n).of_iso φ) (fun _ h ↦ acyclic_of_isZero _ h)
    (hL i')

end HomologicalComplex

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]

/-- **The brutal truncation of an extended complex.** The projection of `K.extend e` onto its
brutal truncation `((K.extend e).restriction e).extend e` is the extension along `e` of the
identification of `K` with the restriction of `K.extend e`
(`ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso`). -/
theorem πStupidTrunc_extend (K : HomologicalComplex C c) (e : c.Embedding c') [e.IsTruncLE] :
    (K.extend e).πStupidTrunc e =
      extendMap ((e.extendFunctorCompRestrictionFunctorIso C).inv.app K) e := by
  ext i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    simp [πStupidTrunc_f, πStupidTruncf_eq, extendMap_f _ e rfl]
  · exact (isZero_extend_X _ _ _ (not_exists.1 hi)).eq_of_src _ _

end HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ) (n : ℤ)

/-- The inverse of the canonical identification of a retained term of the brutal truncation
factors through restriction and extension along the degree embedding. -/
private lemma stupidTruncXIso_embeddingUpIntLE_inv {i : ℤ} (hi : i ≤ n) :
    (K.stupidTruncXIso (ComplexShape.embeddingUpIntLE n)
      (i := (n - i).natAbs) (i' := i) (by
        simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hi)])).inv =
      (K.restrictionXIso (ComplexShape.embeddingUpIntLE n)
        (i := (n - i).natAbs) (i' := i) (by
          simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hi)])).inv ≫
      ((K.restriction (ComplexShape.embeddingUpIntLE n)).extendXIso
        (ComplexShape.embeddingUpIntLE n) (i := (n - i).natAbs) (i' := i) (by
          simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hi)])).inv := by
  simp only [stupidTruncXIso, restrictionXIso, eqToIso.inv]
  rfl

/-- In a retained degree, the projection is the inverse of the canonical identification with
the original complex. -/
@[simp]
lemma πStupidTruncLE_f {i : ℤ} (hi : i ≤ n) :
    (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)).f i =
      (K.stupidTruncXIso (ComplexShape.embeddingUpIntLE n)
        (i := (n - i).natAbs) (i' := i) (by
          simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hi)])).inv := by
  rw [HomologicalComplex.πStupidTrunc_f, K.πStupidTruncf_eq'
    (ComplexShape.embeddingUpIntLE n) (i := (n - i).natAbs) (i' := i)
    (by simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hi)])]
  exact (K.stupidTruncXIso_embeddingUpIntLE_inv n hi).symm

/-- The brutal truncation in degrees `≤ n` vanishes in degrees `> n`. -/
lemma isZero_stupidTrunc_embeddingUpIntLE_X {i : ℤ} (hi : n < i) :
    IsZero ((K.stupidTrunc (ComplexShape.embeddingUpIntLE n)).X i) :=
  K.isZero_stupidTrunc_X _ i ((ComplexShape.notMem_range_embeddingUpIntLE_iff n i).2 hi)

/-- In a degree above the truncation bound, the projection is zero. -/
@[simp]
lemma πStupidTruncLE_f_of_lt {i : ℤ} (hi : n < i) :
    (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)).f i = 0 :=
  (K.isZero_stupidTrunc_embeddingUpIntLE_X n hi).eq_of_tgt _ _

/-- The brutal truncation in degrees `≥ n` vanishes in degrees `< n`. -/
lemma isZero_stupidTrunc_embeddingUpIntGE_X {i : ℤ} (hi : i < n) :
    IsZero ((K.stupidTrunc (ComplexShape.embeddingUpIntGE n)).X i) :=
  K.isZero_stupidTrunc_X _ i ((ComplexShape.notMem_range_embeddingUpIntGE_iff n i).2 hi)

/-- If `K` vanishes in degrees `> b`, its brutal truncation in degrees `≥ n` vanishes outside
`[n, b]`. -/
lemma isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero (b : ℤ)
    (hK : ∀ p, b < p → IsZero (K.X p)) {i : ℤ} (hi : i < n ∨ b < i) :
    IsZero ((K.stupidTrunc (ComplexShape.embeddingUpIntGE n)).X i) := by
  rcases hi with hi | hi
  · exact K.isZero_stupidTrunc_embeddingUpIntGE_X n hi
  · exact K.isZero_stupidTrunc_X_of_isZero _ (hK i hi)

/-- If `K` vanishes in degrees `< a`, its brutal truncation in degrees `≤ n` vanishes outside
`[a, n]`. -/
lemma isZero_stupidTrunc_embeddingUpIntLE_X_of_isZero (a : ℤ)
    (hK : ∀ p, p < a → IsZero (K.X p)) {i : ℤ} (hi : i < a ∨ n < i) :
    IsZero ((K.stupidTrunc (ComplexShape.embeddingUpIntLE n)).X i) := by
  rcases hi with hi | hi
  · exact K.isZero_stupidTrunc_X_of_isZero _ (hK i hi)
  · exact K.isZero_stupidTrunc_embeddingUpIntLE_X n hi

/-- The inclusion of the brutal truncation in degrees `≥ n + 1` followed by the projection onto
the brutal truncation in degrees `≤ n` is zero. -/
@[reassoc (attr := simp)]
lemma ιStupidTruncGE_comp_πStupidTruncLE :
    K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1)) ≫
      K.πStupidTrunc (ComplexShape.embeddingUpIntLE n) = 0 := by
  ext i
  by_cases hi : i ≤ n
  · exact (K.isZero_stupidTrunc_embeddingUpIntGE_X (n + 1) (by omega)).eq_of_src _ _
  · exact (K.isZero_stupidTrunc_embeddingUpIntLE_X n (by omega)).eq_of_tgt _ _

/-- The short complex `σ^{≥ n + 1} K ⟶ K ⟶ σ^{≤ n} K` formed by the inclusion of the brutal
truncation in degrees `> n` and the projection onto the brutal truncation in degrees `≤ n`. -/
noncomputable abbrev stupidTruncShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk _ _ (K.ιStupidTruncGE_comp_πStupidTruncLE n)

section Top

variable [K.IsStrictlyLE n]

/-- The inclusion of the top term `K.X n`, placed in degree `n`, into a cochain complex `K`
vanishing in degrees `> n`. -/
noncomputable def ιTop : (single C (.up ℤ) n).obj (K.X n) ⟶ K :=
  mkHomFromSingle (𝟙 _) fun k hk ↦
    (K.isZero_of_isStrictlyLE n k (by simp at hk; omega)).eq_of_tgt _ _

/-- The inclusion of the top term is the identity in the top degree. -/
@[simp]
lemma ιTop_f : (K.ιTop n).f n = (singleObjXSelf (.up ℤ) n (K.X n)).hom := by
  simp [ιTop, mkHomFromSingle_f]

/-- Away from the top degree, the inclusion of the top term is zero. -/
@[simp]
lemma ιTop_f_of_ne {i : ℤ} (hi : i ≠ n) : (K.ιTop n).f i = 0 :=
  (isZero_single_obj_X (.up ℤ) _ _ _ hi).eq_of_src _ _

end Top

section TopShortComplex

variable [K.IsStrictlyLE (n + 1)]

/-- The inclusion of the top term followed by the projection onto the brutal truncation below it
is zero. -/
@[reassoc (attr := simp)]
lemma ιTop_comp_πStupidTruncLE :
    K.ιTop (n + 1) ≫ K.πStupidTrunc (ComplexShape.embeddingUpIntLE n) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : i = n + 1
  · subst hi
    exact (K.isZero_stupidTrunc_embeddingUpIntLE_X n (by omega)).eq_of_tgt _ _
  · exact (isZero_single_obj_X (.up ℤ) _ _ _ hi).eq_of_src _ _

/-- The short complex splitting off the top term of a cochain complex `K` vanishing in degrees
`> n + 1`: the top term in degree `n + 1`, then `K`, then the brutal truncation of `K` in degrees
`≤ n`. -/
noncomputable def topShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (K.ιTop (n + 1)) (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))
    (K.ιTop_comp_πStupidTruncLE n)

/-- The short complex splitting off the top term is formed by the inclusion of the top term and
the projection onto the brutal truncation below it. -/
lemma topShortComplex_eq :
    K.topShortComplex n =
      ShortComplex.mk (K.ιTop (n + 1)) (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))
        (K.ιTop_comp_πStupidTruncLE n) := by
  simp [topShortComplex]

/-- The first term of the short complex splitting off the top term is the top term placed in
degree `n + 1`. -/
@[simp]
lemma topShortComplex_X₁ :
    (K.topShortComplex n).X₁ = (single C (.up ℤ) (n + 1)).obj (K.X (n + 1)) := by
  simp [topShortComplex]

/-- The middle term of the short complex splitting off the top term is the complex itself. -/
@[simp]
lemma topShortComplex_X₂ : (K.topShortComplex n).X₂ = K := by
  simp [topShortComplex]

/-- The last term of the short complex splitting off the top term is the brutal truncation in
degrees `≤ n`. -/
@[simp]
lemma topShortComplex_X₃ :
    (K.topShortComplex n).X₃ = K.stupidTrunc (ComplexShape.embeddingUpIntLE n) := by
  simp [topShortComplex]

/-- The first map of the short complex splitting off the top term is the top-term inclusion. -/
@[simp]
lemma topShortComplex_f : HEq (K.topShortComplex n).f (K.ιTop (n + 1)) := by
  dsimp [topShortComplex]
  rfl

/-- The second map of the short complex splitting off the top term is the truncation projection. -/
@[simp]
lemma topShortComplex_g : HEq (K.topShortComplex n).g
    (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)) := by
  dsimp [topShortComplex]
  rfl

end TopShortComplex

section Kernel

variable [HasEqualizers C]

/-- The kernel of `K ⟶ σ^{≤ n} K` vanishes in degrees `≤ n`. -/
lemma isZero_kernel_πStupidTruncLE_X {i : ℤ} (hi : i ≤ n) :
    IsZero ((kernel (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))).X i) :=
  have : IsIso ((eval C (.up ℤ) i).map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))) :=
    K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE n) (i := (n - i).natAbs) (i' := i)
      (by simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hi)])
  KernelFork.IsLimit.isZero_of_mono
    (KernelFork.mapIsLimit _ (kernelIsKernel _) (eval C (.up ℤ) i))

/-- In degrees `≤ n`, the inclusion of the kernel of `K ⟶ σ^{≤ n} K` vanishes. -/
@[simp]
lemma kernel_ι_πStupidTruncLE_f_eq_zero {i : ℤ} (hi : i ≤ n) :
    (kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))).f i = 0 :=
  (K.isZero_kernel_πStupidTruncLE_X n hi).eq_of_src _ _

/-- In degrees `> n`, the kernel of `K ⟶ σ^{≤ n} K` is the term of `K`. -/
lemma isIso_kernel_ι_πStupidTruncLE_f {i : ℤ} (hi : n < i) :
    IsIso ((kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))).f i) :=
  KernelFork.IsLimit.isIso_ι _ (KernelFork.mapIsLimit _ (kernelIsKernel _) (eval C (.up ℤ) i))
    (K.πStupidTruncLE_f_of_lt n hi)

/-- The kernel of `K ⟶ σ^{≤ n} K` is a subcomplex of `K`, so it vanishes wherever `K` does. -/
instance (b : ℤ) [K.IsStrictlyLE b] : CochainComplex.IsStrictlyLE
    (kernel (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))) b :=
  (isStrictlyLE_iff _ _).2 fun i hi ↦ by
    have : Mono ((kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))).f i) :=
      Fork.IsLimit.mono (KernelFork.mapIsLimit _ (kernelIsKernel _) (eval C (.up ℤ) i))
    rw [IsZero.iff_id_eq_zero,
      ← cancel_mono ((kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n))).f i)]
    exact (K.isZero_of_isStrictlyLE b i hi).eq_of_tgt _ _

/-- The sequence `σ^{≥ 0} K ⟶ σ^{≥ -1} K ⟶ ⋯` of brutal truncations of `K`. Its `m`-th term is
the kernel of `K ⟶ σ^{≤ -m-1} K`, the subcomplex of the terms of `K` in degrees `≥ -m`. -/
@[simps obj]
noncomputable abbrev stupidTruncGESequence : ℕ ⥤ CochainComplex C ℤ where
  obj m := kernel (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))
  map {m m'} φ := kernel.lift _ (kernel.ι _) <| by
    ext i
    rw [comp_f, zero_f]
    by_cases hi : i ≤ -(m : ℤ) - 1
    · rw [K.kernel_ι_πStupidTruncLE_f_eq_zero _ hi, zero_comp]
    · have := leOfHom φ
      rw [K.πStupidTruncLE_f_of_lt _ (by omega), comp_zero]
  map_id m := by
    rw [← cancel_mono (kernel.ι _), kernel.lift_ι, Category.id_comp]
  map_comp φ ψ := by
    rw [← cancel_mono (kernel.ι _), kernel.lift_ι, Category.assoc, kernel.lift_ι, kernel.lift_ι]

/-- The transition maps of the sequence of brutal truncations are compatible with the
inclusions into `K`. -/
@[reassoc]
lemma stupidTruncGESequence_map_comp_ι {m m' : ℕ} (φ : m ⟶ m') :
    K.stupidTruncGESequence.map φ ≫
        kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m' : ℤ) - 1))) =
      kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1))) :=
  kernel.lift_ι _ _ _

/-- The inclusions `σ^{≥ -m} K ⟶ K` form a cocone over the sequence of brutal truncations. -/
@[simps pt]
noncomputable abbrev stupidTruncGESequenceCocone : Cocone K.stupidTruncGESequence where
  pt := K
  ι :=
    { app m :=
        kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))
      naturality _ _ φ := (K.stupidTruncGESequence_map_comp_ι φ).trans (Category.comp_id _).symm }

/-- The legs of the cocone of brutal truncations are the inclusions into `K`. -/
@[simp]
lemma stupidTruncGESequenceCocone_ι_app (m : ℕ) :
    K.stupidTruncGESequenceCocone.ι.app m =
      kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1))) := (rfl)

variable {K} in
/-- The morphism of sequences of brutal truncations `σ^{≥ -m} K ⟶ σ^{≥ -m} L` induced by a
morphism `φ : K ⟶ L` of cochain complexes: in degrees `≥ -m` it is `φ`. -/
noncomputable def stupidTruncGESequenceMap {L : CochainComplex C ℤ} (φ : K ⟶ L) :
    K.stupidTruncGESequence ⟶ L.stupidTruncGESequence where
  app m := kernel.map _ _ φ (stupidTruncMap φ _) (πStupidTrunc_naturality φ _)
  naturality m m' f := by
    rw [← cancel_mono (kernel.ι _)]
    simp

variable {K} in
/-- The morphism of sequences of brutal truncations induced by `φ` is compatible with the
inclusions into `K` and `L`. -/
@[reassoc (attr := simp)]
lemma stupidTruncGESequenceMap_app_comp_ι {L : CochainComplex C ℤ} (φ : K ⟶ L) (m : ℕ) :
    (stupidTruncGESequenceMap φ).app m ≫
        kernel.ι (L.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1))) =
      kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1))) ≫ φ :=
  kernel.lift_ι _ _ _

@[simp]
lemma stupidTruncGESequenceMap_id : stupidTruncGESequenceMap (𝟙 K) = 𝟙 _ := by
  ext m : 2
  rw [← cancel_mono (kernel.ι _)]
  simp

variable {K} in
@[simp]
lemma stupidTruncGESequenceMap_comp {L M : CochainComplex C ℤ} (φ : K ⟶ L) (ψ : L ⟶ M) :
    stupidTruncGESequenceMap (φ ≫ ψ) = stupidTruncGESequenceMap φ ≫ stupidTruncGESequenceMap ψ := by
  ext m : 2
  rw [← cancel_mono (kernel.ι _)]
  simp

/-- A cochain complex is the colimit of its brutal truncations `σ^{≥ -m} K`: in degree `i` the
inclusions are isomorphisms as soon as `-m ≤ i`. -/
noncomputable def isColimitStupidTruncGESequenceCocone :
    IsColimit K.stupidTruncGESequenceCocone :=
  isColimitOfEval _ _ fun i ↦ by
    have hι (m : ℕ) (hm : i.natAbs ≤ m) :
        IsIso ((kernel.ι (K.πStupidTrunc
          (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))).f i) :=
      K.isIso_kernel_ι_πStupidTruncLE_f _ (by omega)
    -- from degree `|i|` on, the sequence is constant in degree `i`
    have h : (K.stupidTruncGESequence ⋙ eval C _ i).IsEventuallyConstantFrom i.natAbs :=
      fun m φ ↦ by
        have := hι _ le_rfl
        have := hι m (leOfHom φ)
        have w : (K.stupidTruncGESequence.map φ).f i ≫
            (kernel.ι (K.πStupidTrunc
              (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))).f i =
              (kernel.ι (K.πStupidTrunc
                (ComplexShape.embeddingUpIntLE (-(i.natAbs : ℤ) - 1)))).f i := by
          rw [← comp_f, stupidTruncGESequence_map_comp_ι]
        exact IsIso.of_isIso_fac_right w
    have : IsIso (((eval C _ i).mapCocone K.stupidTruncGESequenceCocone).ι.app i.natAbs) :=
      hι _ le_rfl
    exact h.isColimitOfIsIso _

end Kernel

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] [HasZeroObject C] (K : CochainComplex C ℤ) (n : ℤ)

/-- The short complex `σ^{≥ n + 1} K ⟶ K ⟶ σ^{≤ n} K` is split in each degree: in degrees `> n`
its first map is an isomorphism and its third term vanishes, and in degrees `≤ n` its first term
vanishes and its second map is an isomorphism. -/
noncomputable def stupidTruncShortComplexSplitting (i : ℤ) :
    ((K.stupidTruncShortComplex n).map (eval C _ i)).Splitting := by
  by_cases hi : n < i
  · refine .ofIsIsoOfIsZero _ ?_ (K.isZero_stupidTrunc_embeddingUpIntLE_X n hi)
    exact K.isIso_ιStupidTrunc_f (ComplexShape.embeddingUpIntGE (n + 1)) (i := (i - (n + 1)).toNat)
      (by simp; omega)
  · refine .ofIsZeroOfIsIso _ (K.isZero_stupidTrunc_embeddingUpIntGE_X (n + 1) (by omega)) ?_
    exact K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE n) (i := (n - i).toNat)
      (by simp; omega)

variable [K.IsStrictlyLE (n + 1)]

/-- The short complex splitting off the top term is split in each degree: in degree `n + 1` its
first map is an isomorphism and its third term vanishes, and in every other degree its first term
vanishes and its second map is an isomorphism. -/
noncomputable def topShortComplexSplitting (i : ℤ) :
    ((K.topShortComplex n).map (eval C _ i)).Splitting := by
  by_cases hi : i = n + 1
  · subst hi
    refine .ofIsIsoOfIsZero _ ?_ (K.isZero_stupidTrunc_embeddingUpIntLE_X n (by omega))
    dsimp [topShortComplex]
    rw [ιTop_f]
    infer_instance
  · refine .ofIsZeroOfIsIso _ (isZero_single_obj_X (.up ℤ) _ _ _ hi) ?_
    dsimp [topShortComplex]
    by_cases hin : i ≤ n
    · exact K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE n)
        (i := (n - i).natAbs) (i' := i) (by
          simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hin)])
    · exact isIso_of_source_target_iso_zero _
        (K.isZero_of_isStrictlyLE (n + 1) i (by omega)).isoZero
        (K.isZero_stupidTrunc_embeddingUpIntLE_X n (by omega)).isoZero

end Preadditive

section Homology

variable [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ) (n : ℤ)

/-- The inclusion `σ^{≥ n} K ⟶ K` of the brutal truncation in degrees `≥ n` is an isomorphism in
every degree `≥ n`. -/
lemma isIso_ιStupidTrunc_embeddingUpIntGE_f (i : ℤ) (hi : n ≤ i) :
    IsIso ((K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)).f i) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - n by omega)
  exact K.isIso_ιStupidTrunc_f _ (i := k) (by dsimp; omega)

variable [CategoryWithHomology C]

/-- The inclusion `σ^{≥ n} K ⟶ K` of the brutal truncation in degrees `≥ n` is an isomorphism on
cycles in every degree `≥ n`. -/
lemma isIso_cyclesMap_ιStupidTruncGE (i : ℤ) (hi : n ≤ i) :
    IsIso (cyclesMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)) i) := by
  have := K.isIso_ιStupidTrunc_embeddingUpIntGE_f n i hi
  exact ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
    ((shortComplexFunctor C _ i).map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)))
    (by dsimp; infer_instance) (by dsimp; infer_instance)

variable {n} in
/-- In the lowest degree `n` of the brutal truncation `σ^{≥ n} K`, the map
`H^n(σ^{≥ n} K) ⟶ H^n(K)` is a monomorphism exactly when the differential of `K` into `K.X n`
vanishes. -/
lemma mono_homologyMap_ιStupidTruncGE_iff {m : ℤ} (hm : m + 1 = n) :
    Mono (homologyMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)) n) ↔ K.d m n = 0 := by
  have hprev : (ComplexShape.up ℤ).prev n = m := (ComplexShape.up ℤ).prev_eq' hm
  have := K.isIso_cyclesMap_ιStupidTruncGE n n le_rfl
  have := (K.stupidTrunc (ComplexShape.embeddingUpIntGE n)).isIso_homologyπ m n hprev
    ((K.isZero_stupidTrunc_embeddingUpIntGE_X n (by omega)).eq_of_src _ _)
  -- On cycles the inclusion is an isomorphism, so the condition is on `homologyπ` of `K`.
  rw [← mono_comp_iff_of_isIso ((K.stupidTrunc (ComplexShape.embeddingUpIntGE n)).homologyπ n),
    homologyπ_naturality, mono_comp_iff_of_isIso]
  refine ⟨fun _ ↦ ?_, fun h ↦ have := K.isIso_homologyπ m n hprev h; inferInstance⟩
  have h : K.toCycles m n = 0 := by
    rw [← cancel_mono (K.homologyπ n), K.toCycles_comp_homologyπ, zero_comp]
  rw [← K.toCycles_i, h, zero_comp]

/-- The inclusion of the brutal truncation `σ^{≥ n} K ⟶ K` induces an epimorphism on
cohomology in every degree `≥ n`, since it is an isomorphism on cycles there. -/
lemma epi_homologyMap_ιStupidTruncGE (i : ℤ) (hi : n ≤ i) :
    Epi (homologyMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)) i) := by
  have := K.isIso_cyclesMap_ιStupidTruncGE n i hi
  have h : Epi (cyclesMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)) i) :=
    inferInstance
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap' _ h

/-- The inclusion `σ^{≥ n} K ⟶ K` of the brutal truncation is an isomorphism on
cohomology in every degree `> n`. -/
lemma isIso_homologyMap_ιStupidTruncGE (i : ℤ) (hi : n < i) :
    IsIso (homologyMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)) i) := by
  have := K.isIso_ιStupidTrunc_embeddingUpIntGE_f n (i - 1) (by omega)
  have := K.isIso_ιStupidTrunc_embeddingUpIntGE_f n i (by omega)
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
    ((shortComplexFunctor C _ i).map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE n)))
    (by dsimp; rw [CochainComplex.prev]; infer_instance) (by dsimp; infer_instance)
    (by dsimp; infer_instance)

end Homology

section

variable [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ) (n : ℤ)

/-- The projection `K ⟶ σ^{≤ n} K` onto the brutal truncation in degrees `≤ n` is a
quasi-isomorphism in every degree `< n`: it is an isomorphism in degrees `≤ n`. -/
lemma quasiIsoAt_πStupidTruncLE (i : ℤ) (hi : i < n) [K.HasHomology i]
    [(K.stupidTrunc (ComplexShape.embeddingUpIntLE n)).HasHomology i] :
    QuasiIsoAt (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)) i :=
  quasiIsoAt_of_isIso_f _ i fun j _ hj ↦
    K.isIso_πStupidTrunc_f _ (i := (n - j).toNat) (by simp; lia)

/-- If `K` has no cohomology in degrees `< n`, then neither has its brutal truncation in degrees
`≤ n`. -/
instance isGE_stupidTrunc_embeddingUpIntLE [K.IsGE n] :
    CochainComplex.IsGE (K.stupidTrunc (ComplexShape.embeddingUpIntLE n)) n := by
  refine (CochainComplex.isGE_iff _ _).2 fun i hi ↦ ?_
  let φ := K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)
  have h (j : ℤ) (hj : j ≤ n) : IsIso (φ.f j) :=
    K.isIso_πStupidTrunc_f _ (i := (n - j).toNat) (by simp; lia)
  have := h (i - 1) (by lia)
  have := h i hi.le
  have := h (i + 1) (by lia)
  exact (HomologicalComplex.exactAt_iff_of_isIso_f φ (i - 1) i (i + 1)
    (by rw [CochainComplex.prev]) (by rw [CochainComplex.next])).mp
    ((K.isGE_iff n).1 inferInstance i hi)

end

end CochainComplex

namespace CategoryTheory.Functor

variable {J C : Type*} [Category* J] [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (G : J ⥤ CochainComplex C ℤ) (n : ℤ)

/-- The short complex `σ^{≥ n + 1} G ⟶ G ⟶ σ^{≤ n} G` of brutal truncations of a diagram `G` of
cochain complexes, whose value at each `j` is `CochainComplex.stupidTruncShortComplex (G.obj j) n`
(`CategoryTheory.Functor.stupidTruncShortComplex_map_evaluation`). -/
@[expose, simps]
noncomputable def stupidTruncShortComplex : ShortComplex (J ⥤ CochainComplex C ℤ) where
  X₁ := G ⋙ (ComplexShape.embeddingUpIntGE (n + 1)).stupidTruncFunctor C
  X₂ := G
  X₃ := G ⋙ (ComplexShape.embeddingUpIntLE n).stupidTruncFunctor C
  -- `G ⋙ 𝟭 _` is `G` by definition
  f := G.whiskerLeft ((ComplexShape.embeddingUpIntGE (n + 1)).ιStupidTruncNatTrans C)
  g := G.whiskerLeft ((ComplexShape.embeddingUpIntLE n).πStupidTruncNatTrans C)
  zero := by
    ext j : 2
    exact (G.obj j).ιStupidTruncGE_comp_πStupidTruncLE n

/-- The value of the short complex of brutal truncations of a diagram `G` at `j` is the short
complex of brutal truncations of `G.obj j`. -/
theorem stupidTruncShortComplex_map_evaluation (j : J) :
    (G.stupidTruncShortComplex n).map ((evaluation J _).obj j) =
      (G.obj j).stupidTruncShortComplex n :=
  rfl

end CategoryTheory.Functor

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ) (n : ℤ)

/-- The short complex of complementary brutal truncations is short exact. -/
theorem stupidTruncShortComplex_shortExact : (K.stupidTruncShortComplex n).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun i ↦ (K.stupidTruncShortComplexSplitting n i).shortExact)

end CochainComplex

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c')

/-- Truncating a map that is invertible on the image of the embedding gives an isomorphism. -/
theorem isIso_stupidTruncMap_of_isIso_f [e.IsRelIff] {K L : HomologicalComplex C c'} (φ : K ⟶ L)
    [∀ i, IsIso (φ.f (e.f i))] : IsIso (stupidTruncMap φ e) := by
  have : ∀ i, IsIso ((stupidTruncMap φ e).f i) := by
    intro i'
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      have : IsIso ((stupidTruncMap φ e).f (e.f i) ≫ (L.stupidTruncXIso e rfl).hom) := by
        rw [stupidTruncMap_stupidTruncXIso_hom]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (L.stupidTruncXIso e rfl).hom
    · apply IsZero.isIso
      · exact (K.stupidTrunc e).isZero_X_of_isStrictlySupported e i' (by simpa using hi')
      · exact (L.stupidTrunc e).isZero_X_of_isStrictlySupported e i' (by simpa using hi')
  exact Hom.isIso_of_components _

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c')

/-- The comparison from the truncation of the image to the image of the truncation, using
projection onto the truncation. -/
noncomputable def mapStupidTruncπ [e.IsTruncLE] :
    ((F.mapHomologicalComplex c').obj K).stupidTrunc e ⟶
      (F.mapHomologicalComplex c').obj (K.stupidTrunc e) :=
  stupidTruncMap ((F.mapHomologicalComplex c').map (K.πStupidTrunc e)) e ≫
    inv (((F.mapHomologicalComplex c').obj (K.stupidTrunc e)).πStupidTrunc e)

/-- The comparison from the image of the truncation to the truncation of the image, using
inclusion of the truncation. -/
noncomputable def mapStupidTruncι [e.IsTruncGE] :
    (F.mapHomologicalComplex c').obj (K.stupidTrunc e) ⟶
      ((F.mapHomologicalComplex c').obj K).stupidTrunc e :=
  inv (((F.mapHomologicalComplex c').obj (K.stupidTrunc e)).ιStupidTrunc e) ≫
    stupidTruncMap ((F.mapHomologicalComplex c').map (K.ιStupidTrunc e)) e

end HomologicalComplex

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (K : HomologicalComplex C c')

instance [e.IsTruncLE] : IsIso (mapStupidTruncπ e F K) := by
  have (i : ι) : IsIso (((F.mapHomologicalComplex c').map (K.πStupidTrunc e)).f (e.f i)) := by
    change IsIso (F.map ((K.πStupidTrunc e).f (e.f i)))
    infer_instance
  have : IsIso (stupidTruncMap ((F.mapHomologicalComplex c').map (K.πStupidTrunc e)) e) :=
    isIso_stupidTruncMap_of_isIso_f e _
  dsimp [mapStupidTruncπ]
  infer_instance

instance [e.IsTruncGE] : IsIso (mapStupidTruncι e F K) := by
  have (i : ι) : IsIso (((F.mapHomologicalComplex c').map (K.ιStupidTrunc e)).f (e.f i)) := by
    change IsIso (F.map ((K.ιStupidTrunc e).f (e.f i)))
    infer_instance
  have : IsIso (stupidTruncMap ((F.mapHomologicalComplex c').map (K.ιStupidTrunc e)) e) :=
    isIso_stupidTruncMap_of_isIso_f e _
  dsimp [mapStupidTruncι]
  infer_instance

/-- The projection of the image followed by the comparison is the image of the projection. -/
@[reassoc (attr := simp)]
theorem πStupidTrunc_comp_mapStupidTruncπ [e.IsTruncLE] :
    ((F.mapHomologicalComplex c').obj K).πStupidTrunc e ≫ mapStupidTruncπ e F K =
      (F.mapHomologicalComplex c').map (K.πStupidTrunc e) := by
  simp [mapStupidTruncπ, ← Category.assoc, πStupidTrunc_naturality]

/-- The comparison followed by inclusion into the image is the image of the inclusion. -/
@[reassoc (attr := simp)]
theorem mapStupidTruncι_comp_ιStupidTrunc [e.IsTruncGE] :
    mapStupidTruncι e F K ≫ ((F.mapHomologicalComplex c').obj K).ιStupidTrunc e =
      (F.mapHomologicalComplex c').map (K.ιStupidTrunc e) := by
  simp [mapStupidTruncι, Category.assoc, ιStupidTrunc_naturality]

end HomologicalComplex

namespace CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℤ) (n : ℤ)

/-- The image of the inclusion of the upper brutal truncation followed by the projection of
the image onto the lower brutal truncation is zero. -/
theorem map_ιStupidTruncGE_comp_πStupidTruncLE_eq_zero :
    (F.mapHomologicalComplex _).map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1))) ≫
      ((F.mapHomologicalComplex _).obj K).πStupidTrunc (ComplexShape.embeddingUpIntLE n) = 0 := by
  apply (cancel_mono (HomologicalComplex.mapStupidTruncπ (ComplexShape.embeddingUpIntLE n) F K)).1
  rw [Category.assoc, HomologicalComplex.πStupidTrunc_comp_mapStupidTruncπ,
    ← Functor.map_comp, ιStupidTruncGE_comp_πStupidTruncLE, Functor.map_zero, zero_comp]

end CochainComplex
