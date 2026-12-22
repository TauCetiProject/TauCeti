/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Matrix
public import TauCeti.Algebra.Category.GradedModuleCat.CompositionSeries
public import TauCeti.Algebra.Category.GradedModuleCat.SimpleFamily
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.CategoryTheory.Abelian.Subobject.Coatom

/-!
# Graded Cartan entries count graded composition factors

Let `A` be a graded algebra over a commutative ring `k`, with homogeneous pieces
`𝒜 : ℤ → Submodule k A`. The graded submodules of a graded module `M` are its subobjects in the
abelian category of graded modules, so a graded composition series of `M` is a Mathlib
`CompositionSeries (Subobject M)` running from `⊥` to `⊤`, and its factors are the cokernels of the
inclusions of consecutive terms. A graded module of finite length has such a series
(`TauCeti.GradedModuleCat.exists_compositionSeries_of_isNoetherian_isArtinian`).

Suppose that the classes `[Sᵢ]` of a family of finite graded modules form a `ℤ[q,q⁻¹]`-basis of the
graded Grothendieck group, and that every simple finite graded module is a shift `Sᵢ{d}`. Then the
coefficient of `qᵈ` in the `i`th coordinate of `[M]` is the number of factors of any graded
composition series of `M` that are isomorphic to `Sᵢ{d}`: it is the graded composition multiplicity
`[M : Sᵢ{d}]`. In particular that number does not depend on the series.

The graded Cartan matrix, whose columns are the coordinates of the classes of graded projectives
`Pⱼ`, therefore has the entries

```text
C(q)ᵢⱼ = ∑_d [Pⱼ : Sᵢ{d}] qᵈ
```

whenever the `Pⱼ` have graded composition series. The base ring need not be a field, no splitting
hypothesis is needed, and the `Sᵢ` need not be concentrated in one degree.

## Main results

* `TauCeti.laurentK0_of_eq_sum_cokernel`: the class of a finite graded module is the sum of the
  classes of the successive quotients of a finite chain of finite graded submodules.
* `TauCeti.coeff_repr_laurentK0_of_eq_card`: the coordinates of `[M]` in a basis of classes `[Sᵢ]`
  count composition factors.
* `TauCeti.coeff_gradedCartanMatrix_eq_card` and `TauCeti.gradedCartanMatrix_apply_eq_finsum_card`:
  **the entries of the graded Cartan matrix are graded composition multiplicities**, coefficientwise
  and as Laurent polynomials.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3, for graded modules and their degree shifts.
* Z. Dancso and A. Licata, "Koszul algebras and flow lattices", Section 2.2, for the graded
  Grothendieck group and the convention `[M{d}] = qᵈ [M]`.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe uk uA uI uJ

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-! ### Classes of filtered graded modules -/

/-- The quotient `B' / B` of graded submodules is finitely generated when `B'` is. -/
theorem gradedFiniteModules_cokernel_ofLE {M : GradedModuleCat.{uA} 𝒜} {B B' : Subobject M}
    (h : B ≤ B') (hB' : gradedFiniteModules 𝒜 (B' : GradedModuleCat.{uA} 𝒜)) :
    gradedFiniteModules 𝒜 (cokernel (Subobject.ofLE B B' h)) := by
  have := gradedFiniteModules_iff.1 hB'
  exact gradedFiniteModules_iff.2 <|
    Module.Finite.of_surjective (cokernel.π (Subobject.ofLE B B' h)).hom
      ((GradedModuleCat.epi_iff_surjective _).1 inferInstance)

/-- **The class of a filtered graded module is the sum of the classes of its factors.** For a
chain `⊥ = s 0 ≤ ⋯ ≤ s n = ⊤` of finitely generated graded submodules of `M`, the class of `M` in
the graded Grothendieck group is the sum of the classes of the quotients `s (i + 1) / s i`. -/
theorem laurentK0_of_eq_sum_cokernel (M : (gradedFiniteModules 𝒜).FullSubcategory)
    {n : ℕ} (s : Fin (n + 1) → Subobject M.obj) (hs : Monotone s)
    (hfin : ∀ i, gradedFiniteModules 𝒜 (s i : GradedModuleCat.{uA} 𝒜)) (h₀ : s 0 = ⊥)
    (h₁ : s (Fin.last n) = ⊤) :
    LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) M =
      ∑ i : Fin n, LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
        ⟨cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) (hs i.castSucc_le_succ)),
          gradedFiniteModules_cokernel_ofLE _ (hfin i.succ)⟩ := by
  -- The class `c i` of the term `s i`; the factors have class `c (i + 1) - c i`.
  let c (i : Fin (n + 1)) := LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
    ⟨(s i : GradedModuleCat.{uA} 𝒜), hfin i⟩
  have hstep (i : Fin n) :
      LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
        ⟨cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) (hs i.castSucc_le_succ)),
          gradedFiniteModules_cokernel_ofLE _ (hfin i.succ)⟩ = c i.succ - c i.castSucc := by
    let f := Subobject.ofLE (s i.castSucc) (s i.succ) (hs i.castSucc_le_succ)
    let T : ShortComplex (gradedFiniteModules 𝒜).FullSubcategory :=
      ShortComplex.mk (X₁ := ⟨_, hfin i.castSucc⟩) (X₂ := ⟨_, hfin i.succ⟩)
        (X₃ := ⟨cokernel f, gradedFiniteModules_cokernel_ofLE _ (hfin i.succ)⟩)
        (ObjectProperty.homMk f) (ObjectProperty.homMk (cokernel.π f))
        ((gradedFiniteModules 𝒜).ι.map_injective (by simp))
    have hT : (gradedFiniteModulesExactStructure 𝒜).Conflation T :=
      (gradedFiniteModulesExactStructure_conflation_iff T).2
        { exact := ShortComplex.exact_cokernel f
          mono_f := inferInstanceAs (Mono f)
          epi_g := inferInstanceAs (Epi (cokernel.π f)) }
    exact eq_sub_of_add_eq' (LaurentK0.of_conflation.{uA} _ hT).symm
  have hbot : c 0 = 0 := by
    have hZ : IsZero (⟨(s 0 : GradedModuleCat.{uA} 𝒜), hfin 0⟩ :
        (gradedFiniteModules 𝒜).FullSubcategory) :=
      IsZero.of_full_of_faithful_of_isZero (gradedFiniteModules 𝒜).ι _
        ((isZero_zero _).of_iso ((Subobject.isoOfEq _ _ h₀).trans Subobject.botCoeIsoZero))
    rw [show c 0 = _ from (LaurentK0.ofExactK0_exactK0_of.{uA} _ _).symm,
      ExactK0.of_eq_zero_of_isZero.{uA} hZ, map_zero]
  have htop : c (Fin.last n) = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) M :=
    LaurentK0.of_congr.{uA} _ (ObjectProperty.isoMk _
      ((Subobject.isoOfEq _ _ h₁).trans (asIso (⊤ : Subobject M.obj).arrow)))
  simp_rw [hstep, Fin.sum_univ_succ_sub_castSucc]
  rw [hbot, htop, sub_zero]

/-! ### Counting composition factors -/

variable {I : Type uI}

/-- The coordinates of the class of `F ≅ Sⱼ{d'}` in a basis of classes `[Sᵢ]`: the coefficient of
`qᵈ` at `i` is `1` when `F ≅ Sᵢ{d}` and `0` otherwise. -/
private theorem coeff_repr_of_iso_shiftObj {S : I → (gradedFiniteModules 𝒜).FullSubcategory}
    (b : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hb : ∀ i, b i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (F : (gradedFiniteModules 𝒜).FullSubcategory) {j : I} {d' : ℤ}
    (e : F.obj ≅ (S j).obj.shiftObj d') (i : I) (d : ℤ)
    [Decidable (Nonempty (F.obj ≅ (S i).obj.shiftObj d))] :
    (b.repr (LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) F) i).coeff d =
      if Nonempty (F.obj ≅ (S i).obj.shiftObj d) then 1 else 0 := by
  classical
  have hclass {i : I} {d : ℤ} (e : F.obj ≅ (S i).obj.shiftObj d) :
      LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) F =
        (T d : LaurentPolynomial ℤ) • b i := by
    rw [hb, ← laurentK0_of_shiftObj]
    exact LaurentK0.of_congr.{uA} _ (ObjectProperty.isoMk _ e)
  split_ifs with h
  · obtain ⟨e'⟩ := h
    simp [hclass e']
  · rw [hclass e, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    split_ifs with hij
    · subst hij
      rw [T_apply, ite_eq_right]
      rintro rfl
      exact h ⟨e⟩
    · simp

/-- The factor `B' / B` of a covering pair `B ⋖ B'` of subobjects is simple. -/
private theorem simple_cokernel_ofLE {C : Type*} [Category* C] [Abelian C] {X : C}
    {B B' : Subobject X} (h : B ⋖ B') : Simple (cokernel (Subobject.ofLE B B' h.le)) :=
  -- The order isomorphism `Subobject B' ≃o Set.Iic B'` matches `mk (ofLE B B' _)` with `B`.
  simple_cokernel_of_isCoatom _ <|
    ((Subobject.subobjectOrderIso B').symm.isCoatom_iff ⟨B, h.le⟩).2
      ((covBy_iff_coatom_Iic h.le).1 h)

/-- A simple graded module over a graded algebra is finitely generated, being generated by any
nonzero homogeneous element. -/
private theorem gradedFiniteModules_of_simple [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    (M : GradedModuleCat.{uA} 𝒜) [Simple M] : gradedFiniteModules 𝒜 M := by
  rw [gradedFiniteModules_iff]
  rcases subsingleton_or_nontrivial M with hM | hM
  · infer_instance
  obtain ⟨d, m, hm, hne⟩ := GradedModuleCat.exists_ne_zero_mem_piece M
  exact ⟨{m}, by simpa using GradedModuleCat.span_singleton_eq_top hm hne⟩

/-- The terms of a graded composition series starting at `⊥` are finitely generated. -/
private theorem gradedFiniteModules_compositionSeries [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] {M : GradedModuleCat.{uA} 𝒜} (s : CompositionSeries (Subobject M))
    (h₀ : s.head = ⊥) (i : Fin (s.length + 1)) :
    gradedFiniteModules 𝒜 (s i : GradedModuleCat.{uA} 𝒜) := by
  induction i using Fin.induction with
  | zero =>
    exact (gradedFiniteModules 𝒜).prop_of_isZero
      ((isZero_zero _).of_iso ((Subobject.isoOfEq _ _ h₀).trans Subobject.botCoeIsoZero))
  | succ i ih =>
    have := simple_cokernel_ofLE (s.step i)
    exact isExtensionClosed_gradedFiniteModules.prop_X₂
      (S := ShortComplex.mk _ _ (cokernel.condition (Subobject.ofLE _ _ (s.step i).le)))
      ((ExactStructure.abelian_conflation _).2 { exact := ShortComplex.exact_cokernel _ })
      ih (gradedFiniteModules_of_simple _)

variable [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]

/-- **Coordinates in a simple-class basis count composition factors.** Let `S` be an exhaustive
family of graded simples up to shift whose classes form a basis of the graded Grothendieck group of
finite graded modules. For every graded composition series `s` of `M` from `⊥` to `⊤`, the
coefficient of `qᵈ` in the `i`th coordinate of `[M]` is the number of factors of `s` isomorphic to
`Sᵢ{d}`. -/
theorem coeff_repr_laurentK0_of_eq_card
    {S : I → (gradedFiniteModules 𝒜).FullSubcategory} (hS : IsExhaustiveGradedSimpleFamily S)
    (b : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hb : ∀ i, b i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (M : (gradedFiniteModules 𝒜).FullSubcategory)
    (s : CompositionSeries (Subobject M.obj)) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) (i : I) (d : ℤ) :
    (b.repr (LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) M) i).coeff d =
      Nat.card {l : Fin s.length // Nonempty
        (cokernel (Subobject.ofLE (s l.castSucc) (s l.succ) (s.step l).le) ≅
          (S i).obj.shiftObj d)} := by
  classical
  have hfin := gradedFiniteModules_compositionSeries s h₀
  rw [laurentK0_of_eq_sum_cokernel M s s.strictMono.monotone hfin h₀ h₁, map_sum,
    _root_.sum_apply, AddMonoidAlgebra.coeff_sum, _root_.sum_apply,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  obtain ⟨j, d', ⟨e⟩⟩ := (isExhaustiveGradedSimpleFamily_iff S).1 hS
    ⟨_, gradedFiniteModules_cokernel_ofLE (s.step l).le (hfin l.succ)⟩
    (simple_cokernel_ofLE (s.step l))
  rw [coeff_repr_of_iso_shiftObj b hb _ e, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

variable {J : Type uJ} [Fintype J] [Finite I]

/-- **The entries of the graded Cartan matrix are graded composition multiplicities.** If the `j`th
projective basis vector is the class of a graded projective `P`, then the coefficient of `qᵈ` in the
`(i, j)` entry is `[P : Sᵢ{d}]`, the number of factors isomorphic to `Sᵢ{d}` in any graded
composition series of `P` from `⊥` to `⊤`. -/
theorem coeff_gradedCartanMatrix_eq_card
    {S : I → (gradedFiniteModules 𝒜).FullSubcategory} (hS : IsExhaustiveGradedSimpleFamily S)
    (bP : Module.Basis J (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (bM : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hbM : ∀ i, bM i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (j : J) (P : (gradedFiniteProjectiveModules 𝒜).FullSubcategory)
    (hj : bP j = LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) P)
    (s : CompositionSeries (Subobject P.obj)) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) (i : I) (d : ℤ) :
    (gradedCartanMatrix 𝒜 bP bM i j).coeff d =
      Nat.card {l : Fin s.length // Nonempty
        (cokernel (Subobject.ofLE (s l.castSucc) (s l.succ) (s.step l).le) ≅
          (S i).obj.shiftObj d)} := by
  rw [gradedCartanMatrix_apply_of 𝒜 bP bM i j P.obj P.property hj]
  exact coeff_repr_laurentK0_of_eq_card hS bM hbM
    ⟨P.obj, gradedFiniteProjectiveModules_le_finiteModules _ P.property⟩ s h₀ h₁ i d

/-- **The graded Cartan matrix as a matrix of Laurent polynomials**: its `(i, j)` entry is the
graded multiplicity `∑_d [P : Sᵢ{d}] qᵈ`, where `[P : Sᵢ{d}]` is the number of factors isomorphic to
`Sᵢ{d}` in any graded composition series of `P` from `⊥` to `⊤`. Only finitely many terms are
nonzero. -/
theorem gradedCartanMatrix_apply_eq_finsum_card
    {S : I → (gradedFiniteModules 𝒜).FullSubcategory} (hS : IsExhaustiveGradedSimpleFamily S)
    (bP : Module.Basis J (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (bM : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hbM : ∀ i, bM i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (j : J) (P : (gradedFiniteProjectiveModules 𝒜).FullSubcategory)
    (hj : bP j = LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) P)
    (s : CompositionSeries (Subobject P.obj)) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) (i : I) :
    gradedCartanMatrix 𝒜 bP bM i j =
      ∑ᶠ d : ℤ, Nat.card {l : Fin s.length // Nonempty
        (cokernel (Subobject.ofLE (s l.castSucc) (s l.succ) (s.step l).le) ≅
          (S i).obj.shiftObj d)} • (T d : LaurentPolynomial ℤ) := by
  have h := coeff_gradedCartanMatrix_eq_card hS bP bM hbM j P hj s h₀ h₁ i
  generalize gradedCartanMatrix 𝒜 bP bM i j = f at h ⊢
  rw [finsum_eq_sum_of_support_subset (s := f.coeff.support) _
    fun d hd ↦ ?_]
  · ext d
    simp [← h, AddMonoidAlgebra.coeff_sum]
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, h]
    exact fun h0 ↦ hd (by simp [Nat.cast_eq_zero.1 h0])

end TauCeti
