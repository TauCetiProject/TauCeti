/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Frobenius–Perron dimensions under the right adjoint of a surjective tensor functor

Let `F : C ⥤ D` be a strong monoidal functor between fusion categories with right adjoint `G`.
Suppose that `F` is surjective: every object of `D` is a subquotient of some `F.obj X`. Since
epimorphisms in `D` split, this is equivalent to faithfulness of `G`, which is the form in which
the hypothesis is used here. Then `G` multiplies Frobenius–Perron dimensions by the constant
`FPdim (G 𝟙) = FPdim C / FPdim D`.

The proof picks a simple object `M` of `D` minimizing `FPdim (G M) / FPdim M`, with minimum `r`.
The defect `FPdim (G Y) - r * FPdim Y` is additive and nonnegative, and it vanishes on every
`F.obj X ⊗ M` by the projection formula `X ⊗ G M ≅ G (F.obj X ⊗ M)`. Every object is a quotient
of an object of this form, so the defect is identically zero.

Surjectivity cannot be omitted: for the inclusion of vector spaces into vector spaces graded by a
nontrivial finite group, the right adjoint takes the unit to the unit and the other simple objects
to zero.

## Main results

* `CategoryTheory.Adjunction.faithful_rightAdjoint_of_subquotient`: the right adjoint of a
  surjective functor is faithful.
* `CategoryTheory.Adjunction.frobeniusPerronDim_rightAdjoint_obj`:
  `FPdim (G Y) = FPdim (G 𝟙) * FPdim Y`.
* `CategoryTheory.Adjunction.simpleMultiplicities_rightAdjoint_obj`: Frobenius reciprocity for
  multiplicities of simple objects.
* `CategoryTheory.Adjunction.sum_frobeniusPerronDim_mul_simpleMultiplicities_obj`: `F` takes the
  regular element of `C` to `FPdim C / FPdim D` times that of `D`, in coordinates.
* `CategoryTheory.Adjunction.frobeniusPerronDim_rightAdjoint_obj_eq_div_mul`:
  `FPdim (G Y) = FPdim C / FPdim D * FPdim Y`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 1.8.3, Theorem 6.2.1 and Lemma 6.2.4.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti

universe wC wD wK

namespace CategoryTheory.Adjunction

/-- If every object of `D` is a subquotient of an object in the image of `F`, and monomorphisms in
`D` split, then a right adjoint of `F` is faithful. -/
theorem faithful_rightAdjoint_of_subquotient {C D : Type*} [Category* C] [Category* D]
    [SplitMonoCategory D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hF : ∀ Y : D, ∃ (X : C) (A : D) (i : A ⟶ F.obj X) (p : A ⟶ Y), Mono i ∧ Epi p) :
    G.Faithful := by
  have (Y : D) : Epi (adj.counit.app Y) := by
    obtain ⟨X, A, i, p, _, _⟩ := hF Y
    have := isSplitMono_of_mono i
    have h : F.map (adj.homEquiv X Y (retraction i ≫ p)) ≫ adj.counit.app Y = retraction i ≫ p := by
      simp [adj.homEquiv_unit]
    have : Epi (F.map (adj.homEquiv X Y (retraction i ≫ p)) ≫ adj.counit.app Y) := by
      rw [h]
      infer_instance
    exact epi_of_epi (F.map (adj.homEquiv X Y (retraction i ≫ p))) _
  exact adj.faithful_R_of_epi_counit_app

/-- **Frobenius reciprocity** for multiplicities: if `F ⊣ G` with `F` linear, the multiplicity of
a simple object `X` in `G.obj Y` is that of `Y` in `F.obj X`, for `Y` simple. -/
theorem simpleMultiplicities_rightAdjoint_obj (k : Type wK) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [IsFiniteSemisimpleCategory C] [IsFiniteSemisimpleCategory D]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Linear k] (X : C) (Y : D) [Simple X] [Simple Y] :
    simpleMultiplicities (G.obj Y) (SimpleClasses.classOf X) =
      simpleMultiplicities (F.obj X) (SimpleClasses.classOf Y) := by
  have := adj.isRightAdjoint
  have := adj.left_adjoint_additive
  have := adj.right_adjoint_linear k
  rw [← finrank_hom_simple_eq_simpleMultiplicities k,
    ← finrank_homTo_simple_eq_simpleMultiplicities k, (adj.homLinearEquiv k X Y).finrank_eq]

/-- If `F ⊣ G` with `G` faithful and `M` is a simple object of a rigid abelian category `D` with
simple unit, then every object of `D` is a quotient of some `F X ⊗ M`. -/
private theorem exists_epi_obj_tensorObj {C D : Type*} [Category* C] [Category* D] [Abelian D]
    [MonoidalCategory D] [MonoidalPreadditive D] [RigidCategory D] [Simple (𝟙_ D)]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Faithful] (M : D) [Simple M] (Z : D) :
    ∃ (X : C) (p : F.obj X ⊗ M ⟶ Z), Epi p := by
  have : Epi (ε_ M Mᘁ) := epi_of_ne_zero_to_simple (evaluation_ne_zero (Simple.not_isZero M))
  have : Epi (adj.counit.app (Z ⊗ Mᘁ) ▷ M) := (tensorRight M).map_epi _
  have : Epi (Z ◁ ε_ M Mᘁ) := (tensorLeft Z).map_epi _
  exact ⟨G.obj (Z ⊗ Mᘁ), adj.counit.app (Z ⊗ Mᘁ) ▷ M ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ M Mᘁ ≫ (ρ_ Z).hom,
    inferInstance⟩

section Dimension

variable (k : Type wK) [Field k] [IsAlgClosed k]
  {C D : Type*} [Category* C] [Category* D] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{wC} C] [Finite (SimpleClasses C)] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- The projection formula `X ⊗ G Y ≅ G (F X ⊗ Y)`, on Frobenius–Perron dimensions. -/
private theorem frobeniusPerronDim_rightAdjoint_obj_tensorObj (X : C) (Y : D) :
    frobeniusPerronDim k (G.obj (F.obj X ⊗ Y)) =
      frobeniusPerronDim k X * frobeniusPerronDim k (G.obj Y) := by
  let := F.mapExactPairing X Xᘁ
  let e := (((tensorLeftAdjunction X Xᘁ).comp adj).ofNatIsoLeft
    (Functor.Monoidal.commTensorLeft F Xᘁ).symm).rightAdjointUniq
      (adj.comp (tensorLeftAdjunction (F.obj X) (F.obj Xᘁ)))
  rw [← frobeniusPerronDim_tensorObj]
  exact (frobeniusPerronDim_eq_of_iso k (e.app Y)).symm

variable [Abelian D] [MonoidalPreadditive D] [RigidCategory D] [Linear k D]
  [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Finite (SimpleClasses D)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The right adjoint `G` of a surjective tensor functor between fusion categories multiplies
Frobenius–Perron dimensions by `FPdim (G 𝟙)`. Surjectivity enters as faithfulness of `G`; see
`CategoryTheory.Adjunction.faithful_rightAdjoint_of_subquotient`. -/
theorem frobeniusPerronDim_rightAdjoint_obj [G.Faithful] (Y : D) :
    frobeniusPerronDim k (G.obj Y) =
      frobeniusPerronDim k (G.obj (𝟙_ D)) * frobeniusPerronDim k Y := by
  have := adj.isRightAdjoint
  have := adj.left_adjoint_additive
  have : Nonempty (SimpleClasses D) := ⟨SimpleClasses.classOf (𝟙_ D)⟩
  -- Choose a simple object `M` for which the ratio `r` of dimensions is least.
  obtain ⟨M, hM⟩ := Finite.exists_min fun S : SimpleClasses D ↦
    frobeniusPerronDim k (G.obj S.repr) / frobeniusPerronDim k S.repr
  set r := frobeniusPerronDim k (G.obj M.repr) / frobeniusPerronDim k M.repr with hr
  have bound (Z : D) : r * frobeniusPerronDim k Z ≤ frobeniusPerronDim k (G.obj Z) := by
    obtain ⟨ι, _, f, _, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Z
    rw [frobeniusPerronDim_eq_of_iso k (G.mapIso e ≪≫ G.mapBiproduct f),
      frobeniusPerronDim_eq_of_iso k e, frobeniusPerronDim_biproduct,
      frobeniusPerronDim_biproduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := (le_div_iff₀ (frobeniusPerronDim_pos_of_simple k _)).mp
      (hM (SimpleClasses.classOf (f i)))
    rwa [frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso (f i)),
      frobeniusPerronDim_eq_of_iso k (G.mapIso (SimpleClasses.classOfReprIso (f i)))] at h
  suffices key : ∀ Z : D, frobeniusPerronDim k (G.obj Z) = r * frobeniusPerronDim k Z by
    rw [key Y, key (𝟙_ D), frobeniusPerronDim_tensorUnit, mul_one]
  intro Z
  -- `Z` is a quotient of `B = F X ⊗ M`, on which the bound is an equality.
  obtain ⟨X, p, hp⟩ := exists_epi_obj_tensorObj adj M.repr Z
  let B := F.obj X ⊗ M.repr
  have hB : frobeniusPerronDim k (G.obj B) = r * frobeniusPerronDim k B := by
    rw [frobeniusPerronDim_rightAdjoint_obj_tensorObj k adj, frobeniusPerronDim_tensorObj,
      F.frobeniusPerronDim_obj (k := k), hr, mul_left_comm,
      div_mul_cancel₀ _ (frobeniusPerronDim_pos_of_simple k M.repr).ne']
  have := isSplitMono_of_mono (kernel.ι p)
  let e : B ≅ kernel p ⊞ Z := (ShortComplex.Splitting.ofExactOfRetraction
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p))
    (ShortComplex.kernelSequence_exact p) (retraction (kernel.ι p)) (by simp)
    hp).isoBinaryBiproduct
  have hG := preservesBinaryBiproducts_of_preservesBiproducts G
  rw [frobeniusPerronDim_eq_of_iso k (G.mapIso e ≪≫ G.mapBiprod _ _),
    frobeniusPerronDim_eq_of_iso k e, frobeniusPerronDim_biprod, frobeniusPerronDim_biprod,
    mul_add] at hB
  linarith [bound Z, bound (kernel p)]

end Dimension

section GlobalDim

variable (k : Type wK) [Field k] [IsAlgClosed k]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{wC} C] [Fintype (SimpleClasses C)]
  [Linear k D] [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
  {F : C ⥤ D} [F.Linear k] {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- The coefficient at `T` of the image under `F` of the regular element of `C` is
`FPdim (G T)`. -/
private theorem sum_frobeniusPerronDim_mul_simpleMultiplicities (T : SimpleClasses D) :
    ∑ S : SimpleClasses C,
        frobeniusPerronDim k S.repr * (simpleMultiplicities (F.obj S.repr) T : ℝ) =
      frobeniusPerronDim k (G.obj T.repr) := by
  rw [frobeniusPerronDim_eq_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h := simpleMultiplicities_rightAdjoint_obj k adj S.repr T.repr
  rw [SimpleClasses.classOf_repr, SimpleClasses.classOf_repr] at h
  rw [h, mul_comm]

variable [MonoidalCategory D] [MonoidalPreadditive D] [RigidCategory D] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Fintype (SimpleClasses D)] [F.Monoidal] [G.Faithful]

/-- For a surjective linear tensor functor `F : C ⥤ D` between fusion categories with right
adjoint `G`, `FPdim (G 𝟙) * FPdim D = FPdim C`. -/
theorem frobeniusPerronDim_rightAdjoint_tensorUnit_mul :
    frobeniusPerronDim k (G.obj (𝟙_ D)) * frobeniusPerronGlobalDim k D =
      frobeniusPerronGlobalDim k C := by
  have := adj.isRightAdjoint
  have := adj.left_adjoint_additive
  have hF (S : SimpleClasses C) : ∑ T : SimpleClasses D,
      (simpleMultiplicities (F.obj S.repr) T : ℝ) * frobeniusPerronDim k T.repr =
        frobeniusPerronDim k S.repr := by
    rw [← frobeniusPerronDim_eq_sum, F.frobeniusPerronDim_obj]
  simp_rw [frobeniusPerronGlobalDim_def, sq, Finset.mul_sum, ← mul_assoc,
    ← frobeniusPerronDim_rightAdjoint_obj k adj,
    ← sum_frobeniusPerronDim_mul_simpleMultiplicities k adj, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hF]

/-- **EGNO, Lemma 6.2.4** for fusion categories: the right adjoint `G` of a surjective linear
tensor functor `C ⥤ D` satisfies `FPdim (G Y) = FPdim C / FPdim D * FPdim Y`. -/
theorem frobeniusPerronDim_rightAdjoint_obj_eq_div_mul (Y : D) :
    frobeniusPerronDim k (G.obj Y) =
      frobeniusPerronGlobalDim k C / frobeniusPerronGlobalDim k D * frobeniusPerronDim k Y := by
  rw [frobeniusPerronDim_rightAdjoint_obj k adj,
    ← frobeniusPerronDim_rightAdjoint_tensorUnit_mul k adj, mul_div_cancel_right₀]
  exact (zero_lt_one.trans_le (one_le_frobeniusPerronGlobalDim k)).ne'

/-- **EGNO, Theorem 6.2.1** for fusion categories, in coordinates: a surjective linear tensor
functor `F : C ⥤ D` with a right adjoint takes the regular element `∑ S, FPdim S • [S]` of `C` to
`FPdim C / FPdim D` times the regular element of `D`. -/
theorem sum_frobeniusPerronDim_mul_simpleMultiplicities_obj (T : SimpleClasses D) :
    ∑ S : SimpleClasses C,
        frobeniusPerronDim k S.repr * (simpleMultiplicities (F.obj S.repr) T : ℝ) =
      frobeniusPerronGlobalDim k C / frobeniusPerronGlobalDim k D *
        frobeniusPerronDim k T.repr := by
  rw [sum_frobeniusPerronDim_mul_simpleMultiplicities k adj,
    frobeniusPerronDim_rightAdjoint_obj_eq_div_mul k adj]

end GlobalDim

end CategoryTheory.Adjunction
