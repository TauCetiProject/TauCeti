/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.Algebra.Homology.LinearHomComplex.ExactPairing
public import TauCeti.Algebra.Homology.LinearHomComplex.Functional
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.CategoryTheory.Monoidal.Rigid.Sewing

/-!
# Right evaluation, the identity functional and sewing of functionals

Let `A` and `B` be cochain complexes of modules over a commutative ring `R`, with dual complexes
`A∨ = Hom(A, R[0])` and `B∨`. An operation from `A` to `B` is recorded as a functional on the
input-first external kernel `A ⊗ B∨`, and a chain map `F : A ⊗ B∨ ⟶ R[0]` is read as a chain map
`A ⟶ B` (`TauCeti.linearHomComplexTensorDualHomEquiv`), with the sign
`φ (T a) = (-1)^p F (a ⊗ φ)` for `a` in `Aᵖ`. This file identifies the functionals of chain maps
and the composition of operators in terms of the symmetric monoidal structure of complexes.

**Right evaluation.** The evaluation `A∨ ⊗ A ⟶ R[0]`, `φ ⊗ a ↦ φ(a)`
(`TauCeti.linearHomComplexEvaluation`), has no sign. The **right evaluation**
`A ⊗ A∨ ⟶ R[0]` (`TauCeti.linearHomComplexRightEvaluation`) is the Koszul interchange of the two
factors followed by the evaluation. On `a ⊗ φ` with `a` in `Aᵖ` it is `(-1)^p φ(a)`
(`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`): the Koszul sign of
interchanging degrees `p` and `-p` is `(-1)^(p (-p)) = (-1)^p`. So on a line spanned by `e` in
degree `p`, with dual basis `e*`, the right evaluation has coefficient `(-1)^p` on `e ⊗ e*`, while
the evaluation has coefficient `1` on `e* ⊗ e`; the two differ exactly in odd degree.
The chain-compatible bidual map `j : A ⟶ A∨∨` (`CochainComplex.bidualHom`) carries the same
sign `(-1)^p` in degree `p`, so the right evaluation of `A` is `j` followed by the evaluation
`A∨∨ ⊗ A∨ ⟶ R[0]` of the dual (`TauCeti.bidualHom_whiskerRight_comp_linearHomComplexEvaluation`).

**The functional of an operator.** The functional of a chain map `T : A ⟶ B` is the right
evaluation of `B` after `T` on the first factor
(`TauCeti.linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp`). In particular
the **identity functional**, the functional on `A ⊗ A∨` whose operator is the identity of `A`, is
the right evaluation (`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexRightEvaluation`),
with coefficient `(-1)^|a|` on `a ⊗ a*`, and not the evaluation.

**Sewing.** When `B` has a coevaluation `R[0] ⟶ B ⊗ B∨`
(`TauCeti.linearHomComplexCoevaluation`), for instance when `B` is a finite complex of finitely
generated projective modules, the right evaluation is the evaluation of the exact pairing
`(B∨, B)` obtained from `(B, B∨)` by the braiding
(`CategoryTheory.BraidedCategory.exactPairing_swap`,
`TauCeti.exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation`). Its coevaluation
`R[0] ⟶ B∨ ⊗ B` is the coevaluation of `B` followed by the interchange
(`TauCeti.exactPairing_swap_coevaluation_eq_linearHomComplexCoevaluation_comp`), so on a line
spanned by `e` in degree `p` it is `1 ↦ (-1)^p e* ⊗ e`, with the dual factor first
(`TauCeti.linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply`). The **sewing** of
functionals `F` on `A ⊗ B∨` and `G` on `B ⊗ C∨` (`TauCeti.linearHomComplexSewing`) inserts this
coevaluation between `A` and `C∨`,

`A ⊗ C∨ ⟶ A ⊗ (B∨ ⊗ B) ⊗ C∨ ≅ (A ⊗ B∨) ⊗ (B ⊗ C∨) ⟶ R[0]`.

This is the sewing `TauCeti.ExactPairing.sewing` along the braided pairing `(B∨, B)`, so it is
associative with the right evaluations as units, by the snake identities and the interchange law
alone. Sewing the functional of a chain map `T : A ⟶ B` with `G` is `T` followed by `G`
(`TauCeti.linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation`), so the
operator of a sewing is the composite of the operators of `F` and `G`
(`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewing`). This is how counts of
moduli spaces are composed when broken configurations are glued along an intermediate end: the
functional of the composite operation is the sewing of the functionals of its pieces.

**Sewing into an input.** An operation with two inputs `X` and `W` and output `B`, such as the
pair-of-pants product, is recorded as a functional `F` on the external kernel `(X ⊗ W) ⊗ B∨`, and
read as a chain map `X ⊗ W ⟶ B` by the same identification. Sewing at its output is the sewing
above with `A = X ⊗ W`. Sewing a functional `G` on `A ⊗ X∨` into its first input
(`TauCeti.linearHomComplexSewingFst`) inserts the coevaluation `R[0] ⟶ X∨ ⊗ X` between `A` and
`W ⊗ B∨`; sewing into the second input of a functional on `(W ⊗ X) ⊗ B∨`
(`TauCeti.linearHomComplexSewingSnd`) inserts it after `A`, in the place of the second input. These
are `TauCeti.ExactPairing.sewingFst` and
`TauCeti.ExactPairing.sewingSnd` along the braided pairing `(X∨, X)`. The operator of the sewing is
the operator of `G` on that input followed by the operator of `F`
(`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst`,
`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd`): gluing a Floer cylinder
or the output of a second product into an input of a pair of pants composes the operators. The
identity functional is a unit for both, and sewing at different ends commutes
(`TauCeti.linearHomComplexSewingFst_linearHomComplexSewing`,
`TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing`,
`TauCeti.linearHomComplexSewingFst_linearHomComplexSewingSnd`). Sewing a sewn functional into an
input is sewing its pieces into that input in turn
(`TauCeti.linearHomComplexSewingFst_linearHomComplexSewing_left`,
`TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing_left`).

## Main definitions

* `TauCeti.linearHomComplexRightEvaluation`: the right evaluation `A ⊗ A∨ ⟶ R[0]`.
* `TauCeti.linearHomComplexSewing`: the sewing of functionals on `A ⊗ B∨` and `B ⊗ C∨` into a
  functional on `A ⊗ C∨`.
* `TauCeti.linearHomComplexSewingFst` and `TauCeti.linearHomComplexSewingSnd`: the sewing of a
  functional on `A ⊗ X∨` into the first or second input of a functional on `(X ⊗ W) ⊗ B∨` or
  `(W ⊗ X) ⊗ B∨`.

## Main results

* `TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`: the value `(-1)^p φ(a)`
  of the right evaluation.
* `TauCeti.bidualHom_whiskerRight_comp_linearHomComplexEvaluation`: the bidual map followed by the
  evaluation of the dual is the right evaluation.
* `TauCeti.linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply`: the value
  `∑ (-1)^p e* ⊗ e` of the coevaluation of the braided pairing `(B∨, B)` on bases.
* `TauCeti.linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp`: the functional of
  a chain map.
* `TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexRightEvaluation`: the identity
  functional is the right evaluation.
* `TauCeti.linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation`: sewing the
  functional of a chain map composes with it.
* `TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewing`: the operator of a sewing is
  the composite of the operators.
* `TauCeti.linearHomComplexSewing_assoc`,
  `TauCeti.linearHomComplexSewing_linearHomComplexRightEvaluation_left` and
  `TauCeti.linearHomComplexSewing_linearHomComplexRightEvaluation_right`: sewing is associative,
  with the right evaluations as units.
* `TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst` and
  `TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd`: the operator of a sewing
  into an input is the operator of the sewn functional on that input followed by the operator of
  the functional sewn into.
* `TauCeti.linearHomComplexSewingFst_linearHomComplexSewing`,
  `TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing` and
  `TauCeti.linearHomComplexSewingFst_linearHomComplexSewingSnd`: sewing at different ends commutes.
* `TauCeti.linearHomComplexSewingFst_linearHomComplexSewing_left` and
  `TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing_left`: sewing a sewn functional into an
  input is sewing its pieces into that input in turn.

## References

* C. A. Weibel, *An introduction to homological algebra*, Section 2.7, on the Hom and tensor
  complexes and their sign conventions.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and the snake identities.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable {R : Type v} [CommRing R]

section RightEvaluation

variable (R) in
/-- The **right evaluation** `A ⊗ A∨ ⟶ R[0]` of a cochain complex of `R`-modules and its dual
complex: the Koszul interchange of the two factors followed by the evaluation `A∨ ⊗ A ⟶ R[0]`.
It sends `a ⊗ φ` to `(-1)^p φ(a)` for `a` in `Aᵖ`
(`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`). -/
noncomputable def linearHomComplexRightEvaluation (A : CochainComplex (ModuleCat.{v} R) ℤ) :
    A ⊗ linearDual R A ⟶ 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) :=
  (β_ A (linearDual R A)).hom ≫ linearHomComplexEvaluation R A

/-- The right evaluation is the interchange of the factors followed by the evaluation. -/
lemma linearHomComplexRightEvaluation_def (A : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexRightEvaluation R A =
      (β_ A (linearDual R A)).hom ≫ linearHomComplexEvaluation R A :=
  (rfl)

/-- **The value of the right evaluation.** On `a ⊗ φ`, for `a` in `Aᵖ` and a form `φ` on `Aᵖ`, of
degree `-p`, the right evaluation is `(-1)^p φ(a)`: the evaluation has no sign, and the Koszul sign
of interchanging the factors is `(-1)^(p (-p)) = (-1)^p`. -/
@[simp]
theorem singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply
    (A : CochainComplex (ModuleCat.{v} R) ℤ) {p : ℤ} (a : A.X p) (φ : (linearDual R A).X (-p)) :
    (dsimp% only [linearHomComplex_X]
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        (((linearHomComplexRightEvaluation R A).f 0).hom
          ((HomologicalComplex.ιTensorObj A (linearDual R A) p (-p) 0
            (add_neg_cancel p)).hom (a ⊗ₜ φ)))) =
      p.negOnePow • linearDualXEquiv A (add_neg_cancel p) φ a := by
  rw [linearHomComplexRightEvaluation_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, braiding_eq_tensorBraiding,
    HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul, Units.smul_def, map_zsmul, map_zsmul,
    singleObjXSelf_hom_linearHomComplexEvaluation_f_apply]
  -- The Koszul sign `σ p (-p) = (-1)^(p (-p))` simplifies to `(-1)^p`.
  simp [Units.smul_def]

/-- The value of the right evaluation on `a ⊗ φ`, for `a` of degree `p` and `φ` of degree `q` with
`p + q = 0`: the form of `TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply` for
an arbitrary splitting of the degree `0`. -/
lemma singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply_of_add_eq_zero
    (A : CochainComplex (ModuleCat.{v} R) ℤ) {p q : ℤ} (h : p + q = 0)
    (a : A.X p) (φ : (linearDual R A).X q) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        (((linearHomComplexRightEvaluation R A).f 0).hom
          ((HomologicalComplex.ιTensorObj A (linearDual R A) p q 0 h).hom (a ⊗ₜ φ))) =
      p.negOnePow • linearDualXEquiv A h φ a := by
  obtain rfl : q = -p := by omega
  exact singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply A a φ

/-- **The bidual map identifies the evaluation of the dual with the right evaluation.** The
chain-compatible bidual map `j : K ⟶ K∨∨` followed by the evaluation `K∨∨ ⊗ K∨ ⟶ R[0]` is the
right evaluation `K ⊗ K∨ ⟶ R[0]`: on `x ⊗ φ` with `x` of degree `p`, both are `(-1)^p φ(x)`. -/
@[reassoc]
theorem bidualHom_whiskerRight_comp_linearHomComplexEvaluation
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    bidualHom K ▷ linearDual R K ≫ linearHomComplexEvaluation R (linearDual R K) =
      linearHomComplexRightEvaluation R K := by
  ext j : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => ?_
  replace hpq : p + q = j := hpq
  -- Both sides lie in the degree-`j` term of `R[0]`, which vanishes unless `j = 0`.
  by_cases hj : j = 0
  swap
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
  subst hj
  refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom).1 ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun x φ => ?_
  have hw := HomologicalComplex.whiskerRight_f_ιTensorObj_tmul (bidualHom K) (linearDual R K)
    p q 0 hpq x φ
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.comp_f]
  rw [← HomologicalComplex.ιTensorObj, hw,
    singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero,
    linearDualXEquiv_bidualHom_f_apply,
    singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply_of_add_eq_zero]

end RightEvaluation

section Functional

variable {A B : CochainComplex (ModuleCat.{v} R) ℤ} [∀ p, Module.IsReflexive R (B.X p)]

/-- **The functional of an operator.** The functional on `A ⊗ B∨` of a chain map `T : A ⟶ B` is
`T` on the first factor followed by the right evaluation of `B`. -/
theorem linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp (T : A ⟶ B) :
    (linearHomComplexTensorDualHomEquiv R A B).symm T =
      T ▷ linearDual R B ≫ linearHomComplexRightEvaluation R B := by
  ext j : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  replace hpq : p + q = j := hpq
  -- Both sides lie in the degree-`j` term of `R[0]`, which vanishes unless `j = 0`.
  by_cases hj : j = 0
  swap
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
  subst hj
  obtain rfl : q = -p := by omega
  refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom).1 ?_
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a φ
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  have h := singleObjXSelf_hom_linearHomComplexTensorDualHomEquiv_symm_f_apply T a φ
  have h' := singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply B ((T.f p).hom a) φ
  have hw := HomologicalComplex.whiskerRight_f_ιTensorObj_tmul T (linearDual R B) p (-p) 0
    (add_neg_cancel p) a φ
  refine h.trans ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact h'.symm.trans (congrArg (fun x => (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (𝟙_ (ModuleCat.{v} R))).hom.hom (((linearHomComplexRightEvaluation R B).f 0).hom x)) hw.symm)

/-- The operator of the functional `T ▷ B∨ ≫ ε'`, for the right evaluation `ε'` of `B`, is `T`. -/
theorem linearHomComplexTensorDualHomEquiv_whiskerRight_comp_linearHomComplexRightEvaluation
    (T : A ⟶ B) :
    linearHomComplexTensorDualHomEquiv R A B
        (T ▷ linearDual R B ≫ linearHomComplexRightEvaluation R B) = T := by
  rw [← linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    Equiv.apply_symm_apply]

/-- **Naturality in the source.** Precomposing a functional `F` on `A ⊗ B∨` with `f ▷ B∨`, for a
chain map `f : A' ⟶ A`, precomposes its operator with `f`. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_whiskerRight_comp
    {A' : CochainComplex (ModuleCat.{v} R) ℤ} (f : A' ⟶ A) (F : A ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R A' B (f ▷ linearDual R B ≫ F) =
      f ≫ linearHomComplexTensorDualHomEquiv R A B F := by
  obtain ⟨S, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A B).symm.surjective F
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    ← Category.assoc, ← comp_whiskerRight,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp_linearHomComplexRightEvaluation]

/-- **The identity functional is the right evaluation.** The functional on `A ⊗ A∨` whose operator
is the identity of `A` is the right evaluation `a ⊗ φ ↦ (-1)^p φ(a)`, not the evaluation. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexRightEvaluation
    [∀ p, Module.IsReflexive R (A.X p)] :
    linearHomComplexTensorDualHomEquiv R A A (linearHomComplexRightEvaluation R A) = 𝟙 A := by
  simpa using
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp_linearHomComplexRightEvaluation (𝟙 A)

end Functional

section Sewing

variable {A B C : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R B B)]

/-- The **sewing** of a functional `F` on `A ⊗ B∨` and a functional `G` on `B ⊗ C∨`: the functional
on `A ⊗ C∨` that inserts the coevaluation `R[0] ⟶ B∨ ⊗ B` of the braided pairing `(B∨, B)`, the
coevaluation of `B` followed by the interchange, between `A` and `C∨`, and applies `F ⊗ G`:
`A ⊗ C∨ ⟶ A ⊗ (B∨ ⊗ B) ⊗ C∨ ≅ (A ⊗ B∨) ⊗ (B ⊗ C∨) ⟶ R[0]`. This is `TauCeti.ExactPairing.sewing`
along that pairing. Its operator is the composite of the operators of `F` and `G`
(`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewing`). -/
noncomputable def linearHomComplexSewing (F : A ⊗ linearDual R B ⟶ 𝟙_ _)
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) : A ⊗ linearDual R C ⟶ 𝟙_ _ :=
  @ExactPairing.sewing _ _ _ A (linearDual R B) B (linearDual R C)
    (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) F G

/-- The evaluation of the braided exact pairing `(B∨, B)`, obtained from `(B, B∨)` by
`CategoryTheory.BraidedCategory.exactPairing_swap`, is the right evaluation of `B`. -/
lemma exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation :
    @ExactPairing.evaluation _ _ _ (linearDual R B) B
        (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) =
      linearHomComplexRightEvaluation R B :=
  (rfl)

/-- The coevaluation of the braided exact pairing `(B∨, B)`, obtained from `(B, B∨)` by
`CategoryTheory.BraidedCategory.exactPairing_swap`, is the coevaluation of `B` followed by the
interchange of the factors. -/
lemma exactPairing_swap_coevaluation_eq_linearHomComplexCoevaluation_comp :
    @ExactPairing.coevaluation _ _ _ (linearDual R B) B
        (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) =
      linearHomComplexCoevaluation R B ≫ (β_ (linearDual R B) B).inv :=
  (rfl)

/-- **The coevaluation of the braided pairing on bases.** Let `B` have a finite basis `b p` of each
term `Bᵖ`, and vanish outside the finite set of degrees `S`. Then the coevaluation `R[0] ⟶ B∨ ⊗ B`
of the braided pairing `(B∨, B)`, the coevaluation of `B` followed by the interchange, sends `1` to
`∑ₚ ∑ᵢ (-1)^p (b p i)* ⊗ b p i`, summed over `p ∈ S`, where `(b p i)*` is the dual basis vector
`(b p).coord i`. The sign `(-1)^p` is the Koszul sign of interchanging degrees `p` and `-p`, the
same as that of the right evaluation
(`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`). -/
theorem linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply {ι : ℤ → Type*}
    [∀ p, Fintype (ι p)] (b : ∀ p, Module.Basis (ι p) R (B.X p)) (S : Finset ℤ)
    (hS : ∀ p ∉ S, IsZero (B.X p)) :
    ((linearHomComplexCoevaluation R B ≫ (β_ (linearDual R B) B).inv).f 0).hom
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv (1 : R)) =
      ∑ p ∈ S, ∑ i, p.negOnePow • (HomologicalComplex.ιTensorObj (linearDual R B) B (-p) p 0
        (neg_add_cancel p)).hom
          ((linearDualXEquiv B (add_neg_cancel p)).symm ((b p).coord i) ⊗ₜ b p i) := by
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    linearHomComplexCoevaluation_f_zero_apply b S hS, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- The Koszul sign of interchanging degrees `p` and `-p` is `(-1)^(p (-p)) = (-1)^p`.
  rw [braiding_eq_tensorBraiding, HomologicalComplex.tensorBraiding_inv_f_ιTensorObj_tmul]
  simp

/-- The sewing of functionals on `A ⊗ B∨` and `B ⊗ C∨` is the sewing along the braided exact
pairing `(B∨, B)`. -/
lemma linearHomComplexSewing_def (F : A ⊗ linearDual R B ⟶ 𝟙_ _)
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewing F G =
      @ExactPairing.sewing _ _ _ A (linearDual R B) B (linearDual R C)
        (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) F G :=
  (rfl)

/-- **Sewing with the functional of an operator on the left.** Sewing the functional
`T ▷ B∨ ≫ ε'` of a chain map `T : A ⟶ B`, for the right evaluation `ε'` of `B`, with a functional
`G` on `B ⊗ C∨` is `T ▷ C∨ ≫ G`. -/
@[simp]
theorem linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation (T : A ⟶ B)
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewing (T ▷ linearDual R B ≫ linearHomComplexRightEvaluation R B) G =
      T ▷ linearDual R C ≫ G := by
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  rw [linearHomComplexSewing_def, ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewing_whiskerRight_comp_evaluation]

/-- **The operator of a sewing is the composite of the operators.** Sewing a functional on
`A ⊗ B∨` with a functional on `B ⊗ C∨` along the braided coevaluation of `B` gives the functional
on `A ⊗ C∨` of the composite of their operators. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexSewing
    [∀ p, Module.IsReflexive R (B.X p)] [∀ p, Module.IsReflexive R (C.X p)]
    (F : A ⊗ linearDual R B ⟶ 𝟙_ _) (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R A C (linearHomComplexSewing F G) =
      linearHomComplexTensorDualHomEquiv R A B F ≫ linearHomComplexTensorDualHomEquiv R B C G := by
  obtain ⟨T, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A B).symm.surjective F
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp]

/-- **Sewing with the identity functional on the left.** Sewing the right evaluation of `B`, the
identity functional on `B ⊗ B∨`, with a functional `G` on `B ⊗ C∨` gives `G`. -/
@[simp]
theorem linearHomComplexSewing_linearHomComplexRightEvaluation_left
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewing (linearHomComplexRightEvaluation R B) G = G := by
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  rw [linearHomComplexSewing_def, ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewing_evaluation_left]

/-- **Sewing with the identity functional on the right.** Sewing a functional `F` on `A ⊗ B∨` with
the right evaluation of `B`, the identity functional on `B ⊗ B∨`, gives `F`. -/
@[simp]
theorem linearHomComplexSewing_linearHomComplexRightEvaluation_right
    (F : A ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewing F (linearHomComplexRightEvaluation R B) = F := by
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  rw [linearHomComplexSewing_def, ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewing_evaluation_right]

/-- **Sewing is associative.** For functionals on `A ⊗ B∨`, `B ⊗ C∨` and `C ⊗ D∨`, sewing along
`B` and then along `C` gives the same functional on `A ⊗ D∨` as sewing along `C` and then along
`B`. -/
theorem linearHomComplexSewing_assoc {D : CochainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (linearHomComplexDualTensor R C C)]
    (F : A ⊗ linearDual R B ⟶ 𝟙_ _) (G : B ⊗ linearDual R C ⟶ 𝟙_ _)
    (H : C ⊗ linearDual R D ⟶ 𝟙_ _) :
    linearHomComplexSewing (linearHomComplexSewing F G) H =
      linearHomComplexSewing F (linearHomComplexSewing G H) :=
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  let := @exactPairing_swap _ _ _ _ C (linearDual R C) (exactPairingLinearHomComplex C)
  ExactPairing.sewing_assoc F G H

end Sewing

section InputSewing

variable {A W X B : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X X)]

/-- **Sewing into the first input.** For a functional `F` on `(X ⊗ W) ⊗ B∨`, the functional of an
operation with inputs `X` and `W` and output `B`, and a functional `G` on `A ⊗ X∨`, the functional
on `(A ⊗ W) ⊗ B∨` that inserts the coevaluation `R[0] ⟶ X∨ ⊗ X` of the braided pairing `(X∨, X)`
between `A` and `W ⊗ B∨` and applies `G ⊗ F`. This is `TauCeti.ExactPairing.sewingFst` along
that pairing. Its operator is the operator of `G` on the first factor followed by the operator of
`F` (`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst`). -/
noncomputable def linearHomComplexSewingFst (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) : (A ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _ :=
  @ExactPairing.sewingFst _ _ _ A (linearDual R X) X (linearDual R B)
    (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F

/-- Sewing into the first input of a functional on `(X ⊗ W) ⊗ B∨` is the sewing into the first
input along the braided exact pairing `(X∨, X)`. -/
lemma linearHomComplexSewingFst_def (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst G F =
      @ExactPairing.sewingFst _ _ _ A (linearDual R X) X (linearDual R B)
        (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F :=
  (rfl)

/-- **Sewing the functional of an operator into the first input.** Sewing the functional
`T ▷ X∨ ≫ ε'` of a chain map `T : A ⟶ X`, for the right evaluation `ε'` of `X`, into the first
input of a functional `F` on `(X ⊗ W) ⊗ B∨` is `(T ▷ W) ▷ B∨ ≫ F`. -/
@[simp]
theorem linearHomComplexSewingFst_whiskerRight_comp_linearHomComplexRightEvaluation (T : A ⟶ X)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst (T ▷ linearDual R X ≫ linearHomComplexRightEvaluation R X) F =
      (T ▷ W) ▷ linearDual R B ≫ F := by
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  rw [linearHomComplexSewingFst_def,
    ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewingFst_whiskerRight_comp_evaluation]

/-- **Sewing the identity functional into the first input.** Sewing the right evaluation of `X`,
the identity functional on `X ⊗ X∨`, into the first input of a functional `F` gives `F`. -/
@[simp]
theorem linearHomComplexSewingFst_linearHomComplexRightEvaluation
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst (linearHomComplexRightEvaluation R X) F = F := by
  simpa using linearHomComplexSewingFst_whiskerRight_comp_linearHomComplexRightEvaluation (𝟙 X) F

/-- **The operator of a sewing into the first input.** Sewing a functional `G` on `A ⊗ X∨` into the
first input of a functional `F` on `(X ⊗ W) ⊗ B∨` gives the functional on `(A ⊗ W) ⊗ B∨` of the
operator of `G` on the first factor followed by the operator of `F`. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst
    [∀ p, Module.IsReflexive R (X.X p)] [∀ p, Module.IsReflexive R (B.X p)]
    (G : A ⊗ linearDual R X ⟶ 𝟙_ _) (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R (A ⊗ W) B (linearHomComplexSewingFst G F) =
      linearHomComplexTensorDualHomEquiv R A X G ▷ W ≫
        linearHomComplexTensorDualHomEquiv R (X ⊗ W) B F := by
  obtain ⟨T, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A X).symm.surjective G
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    linearHomComplexSewingFst_whiskerRight_comp_linearHomComplexRightEvaluation,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp]

/-- **Sewing into the second input.** For a functional `F` on `(W ⊗ X) ⊗ B∨`, the functional of an
operation with inputs `W` and `X` and output `B`, and a functional `G` on `A ⊗ X∨`, the functional
on `(W ⊗ A) ⊗ B∨` that inserts the coevaluation `R[0] ⟶ X∨ ⊗ X` of the braided pairing
`(X∨, X)` after `A`, in the place of the second input, applies `G` on `A ⊗ X∨` and then `F`.
This is `TauCeti.ExactPairing.sewingSnd` along that pairing. Its operator is
the operator of `G` on the second factor followed by the operator of `F`
(`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd`). -/
noncomputable def linearHomComplexSewingSnd (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) : (W ⊗ A) ⊗ linearDual R B ⟶ 𝟙_ _ :=
  @ExactPairing.sewingSnd _ _ _ A (linearDual R X) X (linearDual R B)
    (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F

/-- Sewing into the second input of a functional on `(W ⊗ X) ⊗ B∨` is the sewing into the second
input along the braided exact pairing `(X∨, X)`. -/
lemma linearHomComplexSewingSnd_def (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd G F =
      @ExactPairing.sewingSnd _ _ _ A (linearDual R X) X (linearDual R B)
        (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F :=
  (rfl)

/-- **Sewing the functional of an operator into the second input.** Sewing the functional
`T ▷ X∨ ≫ ε'` of a chain map `T : A ⟶ X`, for the right evaluation `ε'` of `X`, into the second
input of a functional `F` on `(W ⊗ X) ⊗ B∨` is `(W ◁ T) ▷ B∨ ≫ F`. -/
@[simp]
theorem linearHomComplexSewingSnd_whiskerRight_comp_linearHomComplexRightEvaluation (T : A ⟶ X)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd (T ▷ linearDual R X ≫ linearHomComplexRightEvaluation R X) F =
      (W ◁ T) ▷ linearDual R B ≫ F := by
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  rw [linearHomComplexSewingSnd_def,
    ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewingSnd_whiskerRight_comp_evaluation]

/-- **Sewing the identity functional into the second input.** Sewing the right evaluation of `X`,
the identity functional on `X ⊗ X∨`, into the second input of a functional `F` gives `F`. -/
@[simp]
theorem linearHomComplexSewingSnd_linearHomComplexRightEvaluation
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd (linearHomComplexRightEvaluation R X) F = F := by
  simpa using linearHomComplexSewingSnd_whiskerRight_comp_linearHomComplexRightEvaluation (𝟙 X) F

/-- **The operator of a sewing into the second input.** Sewing a functional `G` on `A ⊗ X∨` into
the second input of a functional `F` on `(W ⊗ X) ⊗ B∨` gives the functional on `(W ⊗ A) ⊗ B∨` of
the operator of `G` on the second factor followed by the operator of `F`. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd
    [∀ p, Module.IsReflexive R (X.X p)] [∀ p, Module.IsReflexive R (B.X p)]
    (G : A ⊗ linearDual R X ⟶ 𝟙_ _) (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R (W ⊗ A) B (linearHomComplexSewingSnd G F) =
      W ◁ linearHomComplexTensorDualHomEquiv R A X G ≫
        linearHomComplexTensorDualHomEquiv R (W ⊗ X) B F := by
  obtain ⟨T, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A X).symm.surjective G
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    linearHomComplexSewingSnd_whiskerRight_comp_linearHomComplexRightEvaluation,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp]

/-- **Sewing into the first input commutes with sewing at the output.** For functionals `G` on
`A ⊗ X∨`, `F` on `(X ⊗ W) ⊗ B∨` and `H` on `B ⊗ C∨`, sewing `G` into the first input of `F` and
then `H` at its output gives the same functional on `(A ⊗ W) ⊗ C∨` as sewing `H` at the output of
`F` first. -/
theorem linearHomComplexSewingFst_linearHomComplexSewing {C : CochainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (linearHomComplexDualTensor R B B)] (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) (H : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewingFst G (linearHomComplexSewing F H) =
      linearHomComplexSewing (linearHomComplexSewingFst G F) H :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  ExactPairing.sewingFst_sewing G F H

/-- **Sewing into the second input commutes with sewing at the output.** For functionals `G` on
`A ⊗ X∨`, `F` on `(W ⊗ X) ⊗ B∨` and `H` on `B ⊗ C∨`, sewing `G` into the second input of `F` and
then `H` at its output gives the same functional on `(W ⊗ A) ⊗ C∨` as sewing `H` at the output of
`F` first. -/
theorem linearHomComplexSewingSnd_linearHomComplexSewing {C : CochainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (linearHomComplexDualTensor R B B)] (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) (H : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd G (linearHomComplexSewing F H) =
      linearHomComplexSewing (linearHomComplexSewingSnd G F) H :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  ExactPairing.sewingSnd_sewing G F H

/-- **Sewing a sewn functional into the first input.** For functionals `G'` on `A ⊗ X'∨`, `G` on
`X' ⊗ X∨` and `F` on `(X ⊗ W) ⊗ B∨`, sewing the sewing of `G'` and `G` into the first input of `F`
gives the same functional on `(A ⊗ W) ⊗ B∨` as sewing `G` into the first input of `F` and then `G'`
into the first input of the result. -/
theorem linearHomComplexSewingFst_linearHomComplexSewing_left
    {X' : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X' X')]
    (G' : A ⊗ linearDual R X' ⟶ 𝟙_ _) (G : X' ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst (linearHomComplexSewing G' G) F =
      linearHomComplexSewingFst G' (linearHomComplexSewingFst G F) :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ X' (linearDual R X') (exactPairingLinearHomComplex X')
  ExactPairing.sewingFst_sewing_left G' G F

/-- **Sewing a sewn functional into the second input.** For functionals `G'` on `A ⊗ X'∨`, `G` on
`X' ⊗ X∨` and `F` on `(W ⊗ X) ⊗ B∨`, sewing the sewing of `G'` and `G` into the second input of `F`
gives the same functional on `(W ⊗ A) ⊗ B∨` as sewing `G` into the second input of `F` and then
`G'` into the second input of the result. -/
theorem linearHomComplexSewingSnd_linearHomComplexSewing_left
    {X' : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X' X')]
    (G' : A ⊗ linearDual R X' ⟶ 𝟙_ _) (G : X' ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd (linearHomComplexSewing G' G) F =
      linearHomComplexSewingSnd G' (linearHomComplexSewingSnd G F) :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ X' (linearDual R X') (exactPairingLinearHomComplex X')
  ExactPairing.sewingSnd_sewing_left G' G F

/-- **Sewing into the two inputs commutes.** For functionals `F` on `(X ⊗ X') ⊗ B∨`, `G` on
`A ⊗ X∨` and `G'` on `A' ⊗ X'∨`, sewing `G` into the first input and `G'` into the second input of
`F`, in either order, gives the same functional on `(A ⊗ A') ⊗ B∨`. -/
theorem linearHomComplexSewingFst_linearHomComplexSewingSnd
    {A' X' : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X' X')]
    (G : A ⊗ linearDual R X ⟶ 𝟙_ _) (G' : A' ⊗ linearDual R X' ⟶ 𝟙_ _)
    (F : (X ⊗ X') ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst G (linearHomComplexSewingSnd G' F) =
      linearHomComplexSewingSnd G' (linearHomComplexSewingFst G F) :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ X' (linearDual R X') (exactPairingLinearHomComplex X')
  ExactPairing.sewingFst_sewingSnd G G' F

end InputSewing

end TauCeti
