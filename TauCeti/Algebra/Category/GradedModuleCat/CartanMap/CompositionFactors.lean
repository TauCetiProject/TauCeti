/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Matrix
public import TauCeti.Algebra.Category.GradedModuleCat.SimpleFamily
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Class

/-!
# Graded Cartan entries count graded composition factors

Let `A` be a graded algebra over a commutative ring `k`, with homogeneous pieces
`𝒜 : ℤ → Submodule k A`. The graded submodules of a graded module `M` are its subobjects in the
abelian category of graded modules, so a graded composition series of `M` is a Mathlib
`CompositionSeries (Subobject M)` running from `⊥` to `⊤`, and its factors are the cokernels of the
inclusions of consecutive terms. The number of factors of a series `s` that are isomorphic to a
graded module `S` is `CategoryTheory.Subobject.compositionMultiplicity s S`. A graded module `M`
that is a Noetherian and Artinian object has such a series
(`CategoryTheory.exists_compositionSeries_of_isNoetherianObject_isArtinianObject`), and all of them
give the same number, the multiplicity `[M : S]`, which is
`CategoryTheory.jordanHolderMultiplicity M S`.

Suppose that the classes `[Sᵢ]` of a family of finite graded modules form a `ℤ[q,q⁻¹]`-basis of the
graded Grothendieck group, and that every simple finite graded module is a shift `Sᵢ{d}`. Then the
coefficient of `qᵈ` in the `i`th coordinate of `[M]` is the number of factors of any graded
composition series of `M` that are isomorphic to `Sᵢ{d}`: it is the graded composition multiplicity
`[M : Sᵢ{d}]`.

The graded Cartan matrix, whose columns are the coordinates of the classes of graded projectives
`Pⱼ`, therefore has the entries

```text
C(q)ᵢⱼ = ∑_d [Pⱼ : Sᵢ{d}] qᵈ
```

whenever the `Pⱼ` are Noetherian and Artinian objects. The base ring need not be a field, no
splitting hypothesis is needed, and the `Sᵢ` need not be concentrated in one degree.

## Main results

* `TauCeti.laurentK0_of_eq_sum_cokernel`: the class of a finite graded module is the sum of the
  classes of the successive quotients of a finite chain of finite graded submodules.
* `TauCeti.coeff_repr_laurentK0_of_eq_compositionMultiplicity` and
  `TauCeti.coeff_repr_laurentK0_of_eq_jordanHolderMultiplicity`: the coordinates of `[M]` in a basis
  of classes `[Sᵢ]` count the factors of any graded composition series of `M`, and are the
  multiplicities `[M : Sᵢ{d}]`.
* `TauCeti.coeff_gradedCartanMatrix_eq_jordanHolderMultiplicity` and
  `TauCeti.gradedCartanMatrix_apply_eq_finsum_jordanHolderMultiplicity`:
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
          (gradedFiniteModules 𝒜).prop_of_epi (cokernel.π _) (hfin i.succ)⟩ := by
  -- The chain is a finite flag of `M`, whose pieces are the cokernels.
  let D : Fin (n + 1) ⥤ MonoOver M :=
    { obj i :=
        have : Mono (ObjectProperty.homMk (s i).arrow : ⟨_, hfin i⟩ ⟶ M) :=
          (gradedFiniteModules 𝒜).ι.mono_of_mono_map (inferInstanceAs (Mono (s i).arrow))
        MonoOver.mk (ObjectProperty.homMk (s i).arrow : ⟨_, hfin i⟩ ⟶ M)
      map f := MonoOver.homMk (ObjectProperty.homMk (Subobject.ofLE _ _ (hs (leOfHom f))))
        ((gradedFiniteModules 𝒜).ι.map_injective (Subobject.ofLE_arrow _)) }
  have hD (i : Fin n) : (⟨D⟩ : Filtration M (Fin (n + 1))).flagStep i =
      ObjectProperty.homMk (Subobject.ofLE (s i.castSucc) (s i.succ) (hs i.castSucc_le_succ)) :=
    Filtration.flagStep_mk D i
  let F : ExactStructure.FiniteFlag (gradedFiniteModulesExactStructure 𝒜).toExactStructure ⊤ M n :=
    { filtration := ⟨D⟩
      bottom := IsZero.of_full_of_faithful_of_isZero (gradedFiniteModules 𝒜).ι _
        ((isZero_zero _).of_iso ((Subobject.isoOfEq _ _ h₀).trans Subobject.botCoeIsoZero))
      top :=
        have : IsIso (s (Fin.last n)).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 h₁
        let e : (⟨_, hfin (Fin.last n)⟩ : (gradedFiniteModules 𝒜).FullSubcategory) ≅ M :=
          ObjectProperty.isoMk _ (asIso (s (Fin.last n)).arrow)
        e.isIso_hom
      piece i := ⟨cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) (hs i.castSucc_le_succ)),
        (gradedFiniteModules 𝒜).prop_of_epi (cokernel.π _) (hfin i.succ)⟩
      π i := ObjectProperty.homMk (cokernel.π _)
      zero i := by
        rw [hD]
        exact ObjectProperty.hom_ext _ (cokernel.condition _)
      conflation i := by
        let f := Subobject.ofLE (s i.castSucc) (s i.succ) (hs i.castSucc_le_succ)
        simp_rw [hD]
        exact (gradedFiniteModulesExactStructure_conflation_iff _).2
          { exact := ShortComplex.exact_cokernel f
            mono_f := inferInstanceAs (Mono f)
            epi_g := inferInstanceAs (Epi (cokernel.π f)) }
      factor _ := trivial }
  exact F.obj_eq_sum_piece ⟨LaurentK0.of.{uA} _, fun _ ↦ LaurentK0.of_conflation.{uA} _⟩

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
theorem coeff_repr_laurentK0_of_eq_compositionMultiplicity
    {S : I → (gradedFiniteModules 𝒜).FullSubcategory} (hS : IsExhaustiveGradedSimpleFamily S)
    (b : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hb : ∀ i, b i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (M : (gradedFiniteModules 𝒜).FullSubcategory)
    (s : CompositionSeries (Subobject M.obj)) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) (i : I) (d : ℤ) :
    (b.repr (LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) M) i).coeff d =
      Subobject.compositionMultiplicity s ((S i).obj.shiftObj d) := by
  classical
  have hfin := gradedFiniteModules_compositionSeries s h₀
  rw [laurentK0_of_eq_sum_cokernel M s s.strictMono.monotone hfin h₀ h₁, map_sum,
    _root_.sum_apply, AddMonoidAlgebra.coeff_sum, _root_.sum_apply,
    Subobject.compositionMultiplicity_eq_sum_ite, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  obtain ⟨j, d', ⟨e⟩⟩ := (isExhaustiveGradedSimpleFamily_iff S).1 hS
    ⟨_, (gradedFiniteModules 𝒜).prop_of_epi (cokernel.π _) (hfin l.succ)⟩
    (Subobject.simple_cokernel_step s l)
  simp_rw [Subobject.isCompositionFactorAt_iff]
  rw [coeff_repr_of_iso_shiftObj b hb _ e, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **Coordinates in a simple-class basis are graded multiplicities.** For a finite graded module
`M` that is a Noetherian and Artinian object, the coefficient of `qᵈ` in the `i`th coordinate of
`[M]` is the Jordan–Hölder multiplicity `[M : Sᵢ{d}]`. -/
theorem coeff_repr_laurentK0_of_eq_jordanHolderMultiplicity
    {S : I → (gradedFiniteModules 𝒜).FullSubcategory} (hS : IsExhaustiveGradedSimpleFamily S)
    (b : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hb : ∀ i, b i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (M : (gradedFiniteModules 𝒜).FullSubcategory) [IsNoetherianObject M.obj]
    [IsArtinianObject M.obj] (i : I) (d : ℤ) :
    (b.repr (LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) M) i).coeff d =
      CategoryTheory.jordanHolderMultiplicity M.obj ((S i).obj.shiftObj d) := by
  obtain ⟨s, h₀, h₁⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject M.obj
  rw [coeff_repr_laurentK0_of_eq_compositionMultiplicity hS b hb M s h₀ h₁,
    Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity s h₀ h₁]

variable {J : Type uJ} [Fintype J] [Finite I]

/-- **The entries of the graded Cartan matrix are graded composition multiplicities.** If the `j`th
projective basis vector is the class of a graded projective `P` that is a Noetherian and Artinian
object, then the coefficient of `qᵈ` in the `(i, j)` entry is the Jordan–Hölder multiplicity
`[P : Sᵢ{d}]`. -/
theorem coeff_gradedCartanMatrix_eq_jordanHolderMultiplicity
    {S : I → (gradedFiniteModules 𝒜).FullSubcategory} (hS : IsExhaustiveGradedSimpleFamily S)
    (bP : Module.Basis J (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (bM : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hbM : ∀ i, bM i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (j : J) (P : (gradedFiniteProjectiveModules 𝒜).FullSubcategory)
    [IsNoetherianObject P.obj] [IsArtinianObject P.obj]
    (hj : bP j = LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) P)
    (i : I) (d : ℤ) :
    (gradedCartanMatrix 𝒜 bP bM i j).coeff d =
      CategoryTheory.jordanHolderMultiplicity P.obj ((S i).obj.shiftObj d) := by
  rw [gradedCartanMatrix_apply_of 𝒜 bP bM i j P.obj P.property hj]
  exact coeff_repr_laurentK0_of_eq_jordanHolderMultiplicity hS bM hbM
    ⟨P.obj, gradedFiniteProjectiveModules_le_finiteModules _ P.property⟩ i d

/-- **The graded Cartan matrix as a matrix of Laurent polynomials**: its `(i, j)` entry is the
graded multiplicity `∑_d [P : Sᵢ{d}] qᵈ`. Only finitely many terms are nonzero. -/
theorem gradedCartanMatrix_apply_eq_finsum_jordanHolderMultiplicity
    {S : I → (gradedFiniteModules 𝒜).FullSubcategory} (hS : IsExhaustiveGradedSimpleFamily S)
    (bP : Module.Basis J (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (bM : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)))
    (hbM : ∀ i, bM i = LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) (S i))
    (j : J) (P : (gradedFiniteProjectiveModules 𝒜).FullSubcategory)
    [IsNoetherianObject P.obj] [IsArtinianObject P.obj]
    (hj : bP j = LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) P) (i : I) :
    gradedCartanMatrix 𝒜 bP bM i j =
      ∑ᶠ d : ℤ, CategoryTheory.jordanHolderMultiplicity P.obj ((S i).obj.shiftObj d) •
        (T d : LaurentPolynomial ℤ) := by
  have h := coeff_gradedCartanMatrix_eq_jordanHolderMultiplicity hS bP bM hbM j P hj i
  generalize gradedCartanMatrix 𝒜 bP bM i j = f at h ⊢
  rw [finsum_eq_sum_of_support_subset (s := f.coeff.support) _
    fun d hd ↦ ?_]
  · ext d
    simp [← h, AddMonoidAlgebra.coeff_sum]
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, h]
    exact fun h0 ↦ hd (by simp [Nat.cast_eq_zero.1 h0])

end TauCeti
