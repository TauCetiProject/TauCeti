/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.Basic
import Mathlib.Order.SuccPred.Nat
import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The periodic cyclic complex of a mixed complex

For a mixed complex `(M, b, B)` and a formal variable `u` of homological degree `-2`, the
periodic cyclic complex is `CP(M) = (M((u)), b + u B)`, Laurent series with a finite lower bound
on the `u`-exponents: its term in degree `n` is `colim_{r → ∞} ∏_{i ≥ -r} M_{n + 2 i}`. Its
homology is the periodic cyclic homology `HP_n(M)`.

We build it as the colimit, in chain complexes, of the stages `u ^ (-r) CC⁻(M)`
(`TauCeti.MixedComplex.periodicCyclicStage M r`), whose term in degree `n` is
`∏_{i ≥ 0} M_{n - 2 r + 2 i}`, the coefficient of `u ^ (i - r)` lying in `M_{n - 2 r + 2 i}`.
This is the negative cyclic complex `CC⁻(M)` reindexed by `n ↦ n - 2 r`. The stage `r` includes
into the stage `r + 1` (`TauCeti.MixedComplex.periodicCyclicStageInclusion`) by renumbering the
coefficients, the coefficient of `u ^ (-(r + 1))` being zero. A morphism of mixed complexes acts
on each stage compatibly with these inclusions, which makes `CP` a functor.

The colimit, rather than the product over all `i ∈ ℤ`, is what bounds the `u`-exponents from
below: for the mixed complex with `M_n = k` in every degree and `b = B = 0`, the family with every
coefficient `1` in `∏_{i ∈ ℤ} k` is not a Laurent series.

## Main definitions

* `TauCeti.MixedComplex.periodicCyclicStage M r`: the stage `u ^ (-r) CC⁻(M)`.
* `TauCeti.MixedComplex.periodicCyclicStageπ M r n i`: the coefficient of `u ^ (i - r)` on the
  stage `r` in degree `n`.
* `TauCeti.MixedComplex.periodicCyclicStageLift M c`: the morphism into a term of a stage with
  the coefficients `c`.
* `TauCeti.MixedComplex.periodicCyclicStageInclusion M r`: the inclusion of the stage `r` into the
  stage `r + 1`.
* `TauCeti.MixedComplex.periodicCyclicStageιZero M r`,
  `TauCeti.MixedComplex.periodicCyclicStageTail M r`: the inclusion of the lowest coefficient of a
  stage, and the morphism forgetting it.
* `TauCeti.MixedComplex.periodicCyclicStageZeroIso M`: the stage `0` is `CC⁻(M)`.
* `TauCeti.MixedComplex.periodicCyclic`: the periodic cyclic complex `CP(M)`, the colimit of the
  stages, in a preadditive category with products and colimits indexed by `ℕ`.
* `TauCeti.MixedComplex.toPeriodicCyclic M r`: the map from the stage `r` to `CP(M)`.
* `TauCeti.MixedComplex.negativeCyclicToPeriodicCyclic`: the canonical map `CC⁻(M) ⟶ CP(M)`.
* `TauCeti.MixedComplex.periodicCyclicDesc`: the chain map out of `CP(M)` given by compatible
  chain maps out of the stages.
* `TauCeti.MixedComplex.periodicCyclicXDesc`: the morphism out of a term of `CP(M)` given by
  compatible morphisms out of the terms of the stages.
* `TauCeti.MixedComplex.periodicCyclicXIso M n`: the term of `CP(M)` in degree `n` is the colimit
  of the terms of the stages in degree `n`.
* `TauCeti.MixedComplex.periodicCyclicMap`, `TauCeti.MixedComplex.periodicCyclicFunctor`:
  functoriality.

## Main results

* `TauCeti.MixedComplex.periodicCyclicStageInclusion_f_π_zero`,
  `TauCeti.MixedComplex.periodicCyclicStageInclusion_f_π_succ`: the coefficients of the stage
  inclusions.
* `TauCeti.MixedComplex.isIso_periodicCyclicStageInclusion_f`: in degree `n` the inclusion of the
  stage `r` is an isomorphism when `M_{n - 2 (r + 1)}` is zero.
* `TauCeti.MixedComplex.periodicCyclicStageInclusion_comp_toPeriodicCyclic`: the maps to `CP(M)` are
  compatible with the stage inclusions.
* `TauCeti.MixedComplex.isIso_toPeriodicCyclic_f_of_isZero`: if `M` vanishes in negative degrees,
  the stage `r` already computes `CP(M)` in every degree `n ≤ 2 r + 1`.
* `TauCeti.MixedComplex.periodicCyclic_d_eq_zero`: the differential vanishes if `b = B = 0`.
* `TauCeti.MixedComplex.toPeriodicCyclic_comp_periodicCyclicMap`: `CP(f)` restricts to `f` on
  each stage.
* `TauCeti.MixedComplex.negativeCyclicToPeriodicCyclic_naturality`: the canonical map
  `CC⁻(M) ⟶ CP(M)` is natural in `M`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]
  (M : MixedComplex C)

/-- The stage `u ^ (-r) CC⁻(M)` of the periodic cyclic complex: its term in degree `n` is
`∏_{i ≥ 0} M_{n - 2 r + 2 i}`, the coefficient of `u ^ (i - r)` lying in `M_{n - 2 r + 2 i}`,
with the differential `b + u B` of `CC⁻(M)` from degree `n - 2 r`. -/
noncomputable def periodicCyclicStage (r : ℕ) : ChainComplex C ℤ where
  X n := M.negativeCyclic.X (n - 2 * r)
  d n m := M.negativeCyclic.d (n - 2 * r) (m - 2 * r)
  shape n m h := M.negativeCyclic.shape _ _ (by simp only [ComplexShape.down_Rel] at h ⊢; omega)
  d_comp_d' _ _ _ _ _ := M.negativeCyclic.d_comp_d _ _ _

/-- The term of the stage `r` in degree `n` is `∏_{i ≥ 0} M_{n - 2 r + 2 i}`. -/
lemma periodicCyclicStage_X (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStage r).X n = ∏ᶜ fun i : ℕ ↦ M.complex.X (n - 2 * r + 2 * i) :=
  (rfl)

/-- The differential of the stage `r` is that of `CC⁻(M)`, reindexed by `n ↦ n - 2 r`. -/
lemma periodicCyclicStage_d (r : ℕ) (n m : ℤ) :
    (M.periodicCyclicStage r).d n m = M.negativeCyclic.d (n - 2 * r) (m - 2 * r) :=
  (rfl)

/-- The coefficient of `u ^ (i - r)` on the stage `r` in degree `n`, the projection
`(u ^ (-r) CC⁻(M))_n ⟶ M_{n - 2 r + 2 i}`. -/
noncomputable def periodicCyclicStageπ (r : ℕ) (n : ℤ) (i : ℕ) :
    (M.periodicCyclicStage r).X n ⟶ M.complex.X (n - 2 * r + 2 * i) :=
  Pi.π (fun i : ℕ ↦ M.complex.X (n - 2 * r + 2 * i)) i

/-- The coefficients on the stage `r` are those of `CC⁻(M)`, reindexed by `n ↦ n - 2 r`. -/
lemma periodicCyclicStageπ_eq (r : ℕ) (n : ℤ) (i : ℕ) :
    M.periodicCyclicStageπ r n i = M.negativeCyclicπ (n - 2 * r) i :=
  (rfl)

/-- The morphism into the term of the stage `r` in degree `n` with the given coefficients. -/
noncomputable def periodicCyclicStageLift {r : ℕ} {n : ℤ} {Z : C}
    (c : ∀ i : ℕ, Z ⟶ M.complex.X (n - 2 * r + 2 * i)) : Z ⟶ (M.periodicCyclicStage r).X n :=
  Pi.lift c

/-- The coefficients of `periodicCyclicStageLift` are the given ones. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageLift_π {r : ℕ} {n : ℤ} {Z : C}
    (c : ∀ i : ℕ, Z ⟶ M.complex.X (n - 2 * r + 2 * i)) (i : ℕ) :
    M.periodicCyclicStageLift c ≫ M.periodicCyclicStageπ r n i = c i :=
  Pi.lift_comp_π c i

/-- Two morphisms into a term of the stage `r` with the same coefficients are equal. -/
@[ext]
lemma periodicCyclicStage_hom_ext {r : ℕ} {n : ℤ} {Z : C}
    {f g : Z ⟶ (M.periodicCyclicStage r).X n}
    (h : ∀ i, f ≫ M.periodicCyclicStageπ r n i = g ≫ M.periodicCyclicStageπ r n i) : f = g :=
  Pi.hom_ext _ _ h

/-- The `u ^ (-r)`-coefficient of the differential of the stage `r` is `b`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStage_d_π_zero (r : ℕ) (n m : ℤ) :
    (M.periodicCyclicStage r).d n m ≫ M.periodicCyclicStageπ r m 0 =
      M.periodicCyclicStageπ r n 0 ≫ M.complex.d _ _ :=
  M.negativeCyclic_d_π_zero _ _

/-- The `u ^ (i + 1 - r)`-coefficient of the differential of the stage `r` is
`b x_{i + 1} + B x_i`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStage_d_π_succ (r : ℕ) (n m : ℤ) (i : ℕ) :
    (M.periodicCyclicStage r).d n m ≫ M.periodicCyclicStageπ r m (i + 1) =
      M.periodicCyclicStageπ r n (i + 1) ≫ M.complex.d _ _ +
        M.periodicCyclicStageπ r n i ≫ M.B _ _ :=
  M.negativeCyclic_d_π_succ _ _ i

/-- The inclusion `u ^ (-r) CC⁻(M) ⟶ u ^ (-(r + 1)) CC⁻(M)` of the stage `r` into the stage
`r + 1`: it renumbers the coefficients, the new coefficient of `u ^ (-(r + 1))` being zero and
that of `u ^ (j + 1 - (r + 1)) = u ^ (j - r)` being the coefficient `j` of the stage `r`. -/
noncomputable def periodicCyclicStageInclusion (r : ℕ) :
    M.periodicCyclicStage r ⟶ M.periodicCyclicStage (r + 1) where
  f n := M.periodicCyclicStageLift fun
    | 0 => 0
    | j + 1 => M.periodicCyclicStageπ r n j ≫ (M.complex.XIsoOfEq (by omega)).hom
  comm' n m _ := by
    ext (_ | _ | j) <;> simp

/-- The `u ^ (-(r + 1))`-coefficient of the inclusion of the stage `r` is zero. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_f_π_zero (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStageInclusion r).f n ≫ M.periodicCyclicStageπ (r + 1) n 0 = 0 :=
  M.periodicCyclicStageLift_π _ 0

/-- The coefficient `j + 1` of the inclusion of the stage `r` is the coefficient `j` of the
stage `r`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_f_π_succ (r : ℕ) (n : ℤ) (j : ℕ) :
    (M.periodicCyclicStageInclusion r).f n ≫ M.periodicCyclicStageπ (r + 1) n (j + 1) =
      M.periodicCyclicStageπ r n j ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.periodicCyclicStageLift_π _ (j + 1)

/-- The inclusion `M_{n - 2 r} ⟶ (u ^ (-r) CC⁻(M))_n` of the lowest coefficient of the stage `r`,
that of `u ^ (-r)`: the other coefficients are zero. -/
noncomputable def periodicCyclicStageιZero (r : ℕ) (n : ℤ) :
    M.complex.X (n - 2 * r) ⟶ (M.periodicCyclicStage r).X n :=
  M.negativeCyclicιZero (n - 2 * r)

/-- The `u ^ (-r)`-coefficient of `periodicCyclicStageιZero` is the identity. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageιZero_π_zero (r : ℕ) (n : ℤ) :
    M.periodicCyclicStageιZero r n ≫ M.periodicCyclicStageπ r n 0 =
      (M.complex.XIsoOfEq (by simp)).hom := by
  rw [periodicCyclicStageπ_eq]
  exact M.negativeCyclicιZero_π_zero _

/-- The coefficients of `periodicCyclicStageιZero` other than the lowest one vanish. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageιZero_π_succ (r : ℕ) (n : ℤ) (i : ℕ) :
    M.periodicCyclicStageιZero r n ≫ M.periodicCyclicStageπ r n (i + 1) = 0 := by
  rw [periodicCyclicStageπ_eq]
  exact M.negativeCyclicιZero_π_succ _ i

/-- The boundary of an element `x` in the lowest coefficient `u ^ (-(r + 1))` of the stage `r + 1`
is `b x` in the same coefficient plus `B x` in the coefficient of `u ^ (-r)`, the lowest one of the
stage `r`. -/
@[reassoc]
lemma periodicCyclicStageιZero_d (r : ℕ) (n m : ℤ) :
    M.periodicCyclicStageιZero (r + 1) n ≫ (M.periodicCyclicStage (r + 1)).d n m =
      M.complex.d _ _ ≫ M.periodicCyclicStageιZero (r + 1) m +
        M.B _ _ ≫ M.periodicCyclicStageιZero r m ≫ (M.periodicCyclicStageInclusion r).f m := by
  ext (_ | _ | i) <;> simp

/-- The morphism `(u ^ (-(r + 1)) CC⁻(M))_n ⟶ (u ^ (-r) CC⁻(M))_n` forgetting the coefficient of
`u ^ (-(r + 1))`. It does not commute with the differentials,
see `TauCeti.MixedComplex.periodicCyclicStage_d_tail`. -/
noncomputable def periodicCyclicStageTail (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStage (r + 1)).X n ⟶ (M.periodicCyclicStage r).X n :=
  M.periodicCyclicStageLift fun j ↦
    M.periodicCyclicStageπ (r + 1) n (j + 1) ≫ (M.complex.XIsoOfEq (by omega)).hom

/-- The coefficient `j` of `periodicCyclicStageTail` is the coefficient `j + 1`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageTail_π (r : ℕ) (n : ℤ) (j : ℕ) :
    M.periodicCyclicStageTail r n ≫ M.periodicCyclicStageπ r n j =
      M.periodicCyclicStageπ (r + 1) n (j + 1) ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.periodicCyclicStageLift_π _ j

/-- Forgetting the lowest coefficient is a retraction of the stage inclusion. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_f_tail (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStageInclusion r).f n ≫ M.periodicCyclicStageTail r n = 𝟙 _ := by
  ext j
  simp

/-- Forgetting the lowest coefficient kills the inclusion of that coefficient. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageιZero_tail (r : ℕ) (n : ℤ) :
    M.periodicCyclicStageιZero (r + 1) n ≫ M.periodicCyclicStageTail r n = 0 := by
  ext j
  simp

/-- An element of the stage `r + 1` is the sum of its part in the stage `r` and its lowest
coefficient. -/
lemma periodicCyclicStageTail_inclusion_add_π_ιZero (r : ℕ) (n : ℤ) :
    M.periodicCyclicStageTail r n ≫ (M.periodicCyclicStageInclusion r).f n +
      M.periodicCyclicStageπ (r + 1) n 0 ≫ (M.complex.XIsoOfEq (by simp)).hom ≫
        M.periodicCyclicStageιZero (r + 1) n = 𝟙 _ := by
  ext (_ | j) <;> simp

/-- Forgetting the lowest coefficient `x` commutes with the differentials up to `B x` in the
coefficient of `u ^ (-r)`. -/
@[reassoc]
lemma periodicCyclicStage_d_tail (r : ℕ) (n m : ℤ) :
    (M.periodicCyclicStage (r + 1)).d n m ≫ M.periodicCyclicStageTail r m =
      M.periodicCyclicStageTail r n ≫ (M.periodicCyclicStage r).d n m +
        M.periodicCyclicStageπ (r + 1) n 0 ≫ M.B _ _ ≫ M.periodicCyclicStageιZero r m := by
  ext (_ | j) <;> simp

/-- In degree `n`, the inclusion of the stage `r` into the stage `r + 1` is an isomorphism when
`M_{n - 2 (r + 1)}`, which holds the new coefficient of `u ^ (-(r + 1))`, is zero: its inverse
forgets that coefficient. -/
lemma isIso_periodicCyclicStageInclusion_f {r : ℕ} {n : ℤ}
    (h : IsZero (M.complex.X (n - 2 * (r + 1)))) :
    IsIso ((M.periodicCyclicStageInclusion r).f n) :=
  ⟨M.periodicCyclicStageTail r n, M.periodicCyclicStageInclusion_f_tail r n, by
    have h₀ : M.periodicCyclicStageπ (r + 1) n 0 = 0 :=
      (h.of_iso (M.complex.XIsoOfEq (by simp))).eq_of_tgt _ _
    simpa [h₀] using M.periodicCyclicStageTail_inclusion_add_π_ιZero r n⟩

/-- The stage `0` is the negative cyclic complex `CC⁻(M)`: it is `CC⁻(M)` reindexed by
`n ↦ n - 2 * 0`, and the isomorphism is the transport along `n - 2 * 0 = n`. -/
noncomputable def periodicCyclicStageZeroIso : M.periodicCyclicStage 0 ≅ M.negativeCyclic :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ M.negativeCyclic.XIsoOfEq (by simp))
    fun _ _ _ ↦ (M.negativeCyclic.XIsoOfEq_hom_comp_d _ _).trans
      (M.negativeCyclic.d_comp_XIsoOfEq_hom _ _).symm

/-- In degree `n`, the identification of the stage `0` with `CC⁻(M)` is the transport along
`n - 2 * 0 = n`. -/
lemma periodicCyclicStageZeroIso_hom_f (n : ℤ) :
    M.periodicCyclicStageZeroIso.hom.f n = (M.negativeCyclic.XIsoOfEq (by simp)).hom :=
  (rfl)

/-- In degree `n`, the identification of `CC⁻(M)` with the stage `0` is the transport along
`n = n - 2 * 0`. -/
lemma periodicCyclicStageZeroIso_inv_f (n : ℤ) :
    M.periodicCyclicStageZeroIso.inv.f n = (M.negativeCyclic.XIsoOfEq (by simp)).hom :=
  (rfl)

/-- The identification of the stage `0` with `CC⁻(M)` is the identity on coefficients. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageZeroIso_hom_f_π (n : ℤ) (i : ℕ) :
    M.periodicCyclicStageZeroIso.hom.f n ≫ M.negativeCyclicπ n i =
      M.periodicCyclicStageπ 0 n i ≫
        (M.complex.XIsoOfEq (by simp : n - 2 * ((0 : ℕ) : ℤ) + 2 * i = n + 2 * i)).hom := by
  rw [periodicCyclicStageZeroIso_hom_f, periodicCyclicStageπ_eq]
  exact M.XIsoOfEq_hom_negativeCyclicπ _ i

/-- The identification of `CC⁻(M)` with the stage `0` is the identity on coefficients. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageZeroIso_inv_f_π (n : ℤ) (i : ℕ) :
    M.periodicCyclicStageZeroIso.inv.f n ≫ M.periodicCyclicStageπ 0 n i =
      M.negativeCyclicπ n i ≫
        (M.complex.XIsoOfEq (by simp : n + 2 * i = n - 2 * ((0 : ℕ) : ℤ) + 2 * i)).hom := by
  rw [periodicCyclicStageZeroIso_inv_f, periodicCyclicStageπ_eq]
  exact M.XIsoOfEq_hom_negativeCyclicπ _ i

/-- The sequence of stages `CC⁻(M) ⟶ u ^ (-1) CC⁻(M) ⟶ u ^ (-2) CC⁻(M) ⟶ ⋯`. -/
noncomputable def periodicCyclicDiagram : ℕ ⥤ ChainComplex C ℤ :=
  Functor.ofSequence M.periodicCyclicStageInclusion

/-- The term `r` of the sequence of stages is the stage `r`. -/
lemma periodicCyclicDiagram_obj (r : ℕ) :
    M.periodicCyclicDiagram.obj r = M.periodicCyclicStage r :=
  (rfl)

/-- The map from the term `r` to the term `r + 1` of the sequence of stages is the stage
inclusion. -/
@[simp]
lemma periodicCyclicDiagram_map_succ (r : ℕ) :
    M.periodicCyclicDiagram.map (homOfLE (Nat.le_add_right r 1)) =
      M.periodicCyclicStageInclusion r :=
  Functor.ofSequence_map_homOfLE_succ _ r

section StageMap

variable {M} {N P : MixedComplex C}

/-- The chain map between the stages `r` induced by a morphism of mixed complexes: the map
`CC⁻(f)` reindexed by `n ↦ n - 2 r`. -/
noncomputable def periodicCyclicStageMap (f : M ⟶ N) (r : ℕ) :
    M.periodicCyclicStage r ⟶ N.periodicCyclicStage r where
  f n := (negativeCyclicMap f).f (n - 2 * r)
  comm' _ _ _ := (negativeCyclicMap f).comm _ _

/-- In degree `n`, the map induced on the stages `r` is `CC⁻(f)` in degree `n - 2 r`. -/
lemma periodicCyclicStageMap_f (f : M ⟶ N) (r : ℕ) (n : ℤ) :
    (periodicCyclicStageMap f r).f n = (negativeCyclicMap f).f (n - 2 * r) :=
  (rfl)

/-- The coefficients of the map induced on the stages by a morphism of mixed complexes. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageMap_f_π (f : M ⟶ N) (r : ℕ) (n : ℤ) (i : ℕ) :
    (periodicCyclicStageMap f r).f n ≫ N.periodicCyclicStageπ r n i =
      M.periodicCyclicStageπ r n i ≫ f.hom.f (n - 2 * r + 2 * i) :=
  negativeCyclicMap_f_π f _ i

/-- The identity of a mixed complex induces the identity of each stage. -/
@[simp]
lemma periodicCyclicStageMap_id (r : ℕ) :
    periodicCyclicStageMap (𝟙 M) r = 𝟙 (M.periodicCyclicStage r) := by
  ext n : 1
  ext i
  simp

/-- A composite of morphisms of mixed complexes induces the composite on each stage. -/
@[simp, reassoc]
lemma periodicCyclicStageMap_comp (f : M ⟶ N) (g : N ⟶ P) (r : ℕ) :
    periodicCyclicStageMap (f ≫ g) r = periodicCyclicStageMap f r ≫ periodicCyclicStageMap g r := by
  ext n : 1
  ext i
  simp

/-- The maps induced on the stages commute with the stage inclusions. -/
@[reassoc]
lemma periodicCyclicStageInclusion_comp_periodicCyclicStageMap (f : M ⟶ N) (r : ℕ) :
    M.periodicCyclicStageInclusion r ≫ periodicCyclicStageMap f (r + 1) =
      periodicCyclicStageMap f r ≫ N.periodicCyclicStageInclusion r := by
  ext n : 1
  ext (_ | j) <;>
    simp [HomologicalComplex.XIsoOfEq_hom_naturality]

/-- Forgetting the lowest coefficient is natural in the mixed complex. -/
@[reassoc]
lemma periodicCyclicStageMap_f_tail (f : M ⟶ N) (r : ℕ) (n : ℤ) :
    (periodicCyclicStageMap f (r + 1)).f n ≫ N.periodicCyclicStageTail r n =
      M.periodicCyclicStageTail r n ≫ (periodicCyclicStageMap f r).f n := by
  ext j
  simp [HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The identification of the stage `0` with `CC⁻` is natural in the mixed complex. -/
@[reassoc]
lemma periodicCyclicStageZeroIso_hom_naturality (f : M ⟶ N) :
    periodicCyclicStageMap f 0 ≫ N.periodicCyclicStageZeroIso.hom =
      M.periodicCyclicStageZeroIso.hom ≫ negativeCyclicMap f := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, periodicCyclicStageZeroIso_hom_f,
    periodicCyclicStageZeroIso_hom_f, periodicCyclicStageMap_f]
  exact HomologicalComplex.XIsoOfEq_hom_naturality (negativeCyclicMap f) (by simp)

/-- The identification of `CC⁻` with the stage `0` is natural in the mixed complex. -/
@[reassoc]
lemma periodicCyclicStageZeroIso_inv_naturality (f : M ⟶ N) :
    negativeCyclicMap f ≫ N.periodicCyclicStageZeroIso.inv =
      M.periodicCyclicStageZeroIso.inv ≫ periodicCyclicStageMap f 0 := by
  rw [Iso.comp_inv_eq, Category.assoc, periodicCyclicStageZeroIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- The natural transformation between the sequences of stages induced by a morphism of mixed
complexes. -/
noncomputable def periodicCyclicDiagramMap (f : M ⟶ N) :
    M.periodicCyclicDiagram ⟶ N.periodicCyclicDiagram :=
  NatTrans.ofSequence (periodicCyclicStageMap f) fun r ↦ by
    simp only [periodicCyclicDiagram_map_succ]
    exact periodicCyclicStageInclusion_comp_periodicCyclicStageMap f r

/-- The component at `r` of the map of sequences of stages is the map induced on the stage `r`. -/
@[simp]
lemma periodicCyclicDiagramMap_app (f : M ⟶ N) (r : ℕ) :
    (periodicCyclicDiagramMap f).app r = periodicCyclicStageMap f r :=
  NatTrans.ofSequence_app _ _ _

end StageMap

variable [HasColimitsOfShape ℕ C]

/-- The **periodic cyclic complex** `CP(M) = (M((u)), b + u B)` of a mixed complex, with `u` of
degree `-2`: the colimit of the stages `u ^ (-r) CC⁻(M)`, so that in degree `n` it is
`colim_{r → ∞} ∏_{i ≥ -r} M_{n + 2 i}` (Loday and Quillen, Definition, p. 568). -/
noncomputable def periodicCyclic : ChainComplex C ℤ :=
  colimit M.periodicCyclicDiagram

/-- The map from the stage `u ^ (-r) CC⁻(M)` to `CP(M)`. -/
noncomputable def toPeriodicCyclic (r : ℕ) : M.periodicCyclicStage r ⟶ M.periodicCyclic :=
  colimit.ι M.periodicCyclicDiagram r

/-- The maps from the stages to `CP(M)` are compatible with the stage inclusions. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_comp_toPeriodicCyclic (r : ℕ) :
    M.periodicCyclicStageInclusion r ≫ M.toPeriodicCyclic (r + 1) = M.toPeriodicCyclic r := by
  rw [toPeriodicCyclic, toPeriodicCyclic,
    ← colimit.w M.periodicCyclicDiagram (homOfLE (Nat.le_add_right r 1))]
  congr 1
  exact (M.periodicCyclicDiagram_map_succ r).symm

/-- The canonical map `CC⁻(M) ⟶ CP(M)`, the inclusion `M⟦u⟧ ⟶ M((u))` of power series in Laurent
series. -/
noncomputable def negativeCyclicToPeriodicCyclic : M.negativeCyclic ⟶ M.periodicCyclic :=
  M.periodicCyclicStageZeroIso.inv ≫ M.toPeriodicCyclic 0

/-- The canonical map `CC⁻(M) ⟶ CP(M)` is the identification of `CC⁻(M)` with the stage `0`,
followed by the map from that stage to `CP(M)`. -/
lemma negativeCyclicToPeriodicCyclic_def :
    M.negativeCyclicToPeriodicCyclic =
      M.periodicCyclicStageZeroIso.inv ≫ M.toPeriodicCyclic 0 := by
  rw [negativeCyclicToPeriodicCyclic]

/-- The canonical map sends the `u ^ 0`-coefficient of `CC⁻(M)` to that of the stage `0`. -/
@[reassoc (attr := simp)]
lemma negativeCyclicιZero_negativeCyclicToPeriodicCyclic_f (n : ℤ) :
    M.negativeCyclicιZero n ≫ M.negativeCyclicToPeriodicCyclic.f n =
      (M.complex.XIsoOfEq (by simp)).hom ≫ M.periodicCyclicStageιZero 0 n ≫
        (M.toPeriodicCyclic 0).f n := by
  have h : M.negativeCyclicιZero n ≫ M.periodicCyclicStageZeroIso.inv.f n =
      (M.complex.XIsoOfEq (by simp)).hom ≫ M.periodicCyclicStageιZero 0 n := by
    ext (_ | i) <;> simp
  rw [negativeCyclicToPeriodicCyclic_def, HomologicalComplex.comp_f, reassoc_of% h]

/-- On the stage `0`, which is `CC⁻(M)`, the canonical map is the map to `CP(M)`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageZeroIso_hom_negativeCyclicToPeriodicCyclic :
    M.periodicCyclicStageZeroIso.hom ≫ M.negativeCyclicToPeriodicCyclic =
      M.toPeriodicCyclic 0 := by
  rw [negativeCyclicToPeriodicCyclic_def, Iso.hom_inv_id_assoc]

/-- Two chain maps out of `CP(M)` agreeing on every stage are equal. -/
@[ext]
lemma periodicCyclic_hom_ext {K : ChainComplex C ℤ} {f g : M.periodicCyclic ⟶ K}
    (h : ∀ r, M.toPeriodicCyclic r ≫ f = M.toPeriodicCyclic r ≫ g) : f = g :=
  colimit.hom_ext h

/-- The chain map out of `CP(M)` given by chain maps out of the stages compatible with the stage
inclusions. -/
noncomputable def periodicCyclicDesc {K : ChainComplex C ℤ}
    (g : ∀ r, M.periodicCyclicStage r ⟶ K)
    (hg : ∀ r, M.periodicCyclicStageInclusion r ≫ g (r + 1) = g r) : M.periodicCyclic ⟶ K :=
  colimit.desc M.periodicCyclicDiagram
    { pt := K
      ι := NatTrans.ofSequence g fun r ↦ by
        rw [periodicCyclicDiagram_map_succ]
        exact (hg r).trans (Category.comp_id _).symm }

/-- The chain map out of `CP(M)` built from chain maps out of the stages restricts to them. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_periodicCyclicDesc {K : ChainComplex C ℤ}
    (g : ∀ r, M.periodicCyclicStage r ⟶ K)
    (hg : ∀ r, M.periodicCyclicStageInclusion r ≫ g (r + 1) = g r) (r : ℕ) :
    M.toPeriodicCyclic r ≫ M.periodicCyclicDesc g hg = g r :=
  colimit.ι_desc _ r

/-- The term of `CP(M)` in degree `n` is the colimit of the terms `∏_{i ≥ 0} M_{n - 2 r + 2 i}` of
the stages in degree `n`. -/
noncomputable def periodicCyclicXIso (n : ℤ) :
    M.periodicCyclic.X n ≅ colimit (M.periodicCyclicDiagram ⋙ HomologicalComplex.eval C _ n) :=
  preservesColimitIso (HomologicalComplex.eval C _ n) M.periodicCyclicDiagram

/-- Under `periodicCyclicXIso`, the map from the stage `r` to `CP(M)` in degree `n` is the
colimit inclusion of the term of the stage `r` in degree `n`. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_f_periodicCyclicXIso_hom (r : ℕ) (n : ℤ) :
    (M.toPeriodicCyclic r).f n ≫ (M.periodicCyclicXIso n).hom =
      colimit.ι (M.periodicCyclicDiagram ⋙ HomologicalComplex.eval C _ n) r :=
  ι_preservesColimitIso_hom (HomologicalComplex.eval C _ n) M.periodicCyclicDiagram r

/-- Two morphisms out of `CP(M)_n` agreeing on every stage are equal. -/
@[ext]
lemma periodicCyclicX_hom_ext {n : ℤ} {Z : C} {f g : M.periodicCyclic.X n ⟶ Z}
    (h : ∀ r, (M.toPeriodicCyclic r).f n ≫ f = (M.toPeriodicCyclic r).f n ≫ g) : f = g :=
  (isColimitOfPreserves (HomologicalComplex.eval C _ n)
    (colimit.isColimit M.periodicCyclicDiagram)).hom_ext h

/-- If `b = B = 0`, the differential of `CP(M)` vanishes. -/
lemma periodicCyclic_d_eq_zero (hb : ∀ i j, M.complex.d i j = 0) (hB : ∀ i j, M.B i j = 0)
    (n m : ℤ) : M.periodicCyclic.d n m = 0 :=
  M.periodicCyclicX_hom_ext fun r ↦ by
    have h : (M.periodicCyclicStage r).d n m = 0 :=
      (M.periodicCyclicStage_d r n m).trans (M.negativeCyclic_d_eq_zero hb hB _ _)
    rw [HomologicalComplex.Hom.comm, h, zero_comp, comp_zero]

/-- The morphism out of `CP(M)_n` given by morphisms out of the terms of the stages in degree `n`
compatible with the stage inclusions. -/
noncomputable def periodicCyclicXDesc {n : ℤ} {Z : C}
    (g : ∀ r, (M.periodicCyclicStage r).X n ⟶ Z)
    (hg : ∀ r, (M.periodicCyclicStageInclusion r).f n ≫ g (r + 1) = g r) :
    M.periodicCyclic.X n ⟶ Z :=
  (isColimitOfPreserves (HomologicalComplex.eval C _ n)
    (colimit.isColimit M.periodicCyclicDiagram)).desc
    { pt := Z
      ι := NatTrans.ofSequence g fun r ↦ by
        rw [Functor.comp_map, periodicCyclicDiagram_map_succ]
        exact (hg r).trans (Category.comp_id _).symm }

/-- The morphism out of `CP(M)_n` built from morphisms out of the terms of the stages restricts to
them. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_f_periodicCyclicXDesc {n : ℤ} {Z : C}
    (g : ∀ r, (M.periodicCyclicStage r).X n ⟶ Z)
    (hg : ∀ r, (M.periodicCyclicStageInclusion r).f n ≫ g (r + 1) = g r) (r : ℕ) :
    (M.toPeriodicCyclic r).f n ≫ M.periodicCyclicXDesc g hg = g r :=
  (isColimitOfPreserves (HomologicalComplex.eval C _ n)
    (colimit.isColimit M.periodicCyclicDiagram)).fac _ r

/-- If `M` vanishes in negative degrees, the map from the stage `u ^ (-r) CC⁻(M)` to `CP(M)` is an
isomorphism in every degree `n ≤ 2 r + 1`: from the stage `r` on, the stage inclusions are
isomorphisms in degree `n`, since the new coefficients lie in negative degrees. -/
lemma isIso_toPeriodicCyclic_f_of_isZero {r : ℕ} {n : ℤ} (hM : ∀ i < 0, IsZero (M.complex.X i))
    (hn : n ≤ 2 * r + 1) : IsIso ((M.toPeriodicCyclic r).f n) := by
  have hF : (M.periodicCyclicDiagram ⋙ HomologicalComplex.eval C _ n).IsEventuallyConstantFrom r :=
    Functor.isEventuallyConstantFrom_of_isIso_map_succ fun s hs ↦ by
      -- On `ℕ`, `Order.succ s` is `s + 1` by definition.
      have e : M.periodicCyclicDiagram.map (homOfLE (Order.le_succ s)) =
          M.periodicCyclicStageInclusion s :=
        M.periodicCyclicDiagram_map_succ s
      have := M.isIso_periodicCyclicStageInclusion_f (r := s) (n := n) (hM _ (by omega))
      rw [Functor.comp_map, HomologicalComplex.eval_map, e]
      exact this
  have : IsIso ((M.toPeriodicCyclic r).f n ≫ (M.periodicCyclicXIso n).hom) := by
    rw [toPeriodicCyclic_f_periodicCyclicXIso_hom]
    exact hF.isIso_ι_of_isColimit (colimit.isColimit _)
  exact IsIso.of_isIso_comp_right _ (M.periodicCyclicXIso n).hom

variable {M} {N P : MixedComplex C}

section Functoriality

/-- The chain map `CP(M) ⟶ CP(N)` induced by a morphism of mixed complexes, acting on each
stage. -/
noncomputable def periodicCyclicMap (f : M ⟶ N) : M.periodicCyclic ⟶ N.periodicCyclic :=
  colim.map (periodicCyclicDiagramMap f)

/-- `CP(f)` restricts to the map induced by `f` on each stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_comp_periodicCyclicMap (f : M ⟶ N) (r : ℕ) :
    M.toPeriodicCyclic r ≫ periodicCyclicMap f =
      periodicCyclicStageMap f r ≫ N.toPeriodicCyclic r :=
  colimit.ι_map (periodicCyclicDiagramMap f) r

/-- The identity of a mixed complex induces the identity of `CP`. -/
@[simp]
lemma periodicCyclicMap_id : periodicCyclicMap (𝟙 M) = 𝟙 M.periodicCyclic := by
  ext r : 1
  simp

/-- `CP` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma periodicCyclicMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    periodicCyclicMap (f ≫ g) = periodicCyclicMap f ≫ periodicCyclicMap g := by
  ext r : 1
  simp

/-- The canonical map `CC⁻(M) ⟶ CP(M)` is natural in `M`. -/
@[reassoc]
lemma negativeCyclicToPeriodicCyclic_naturality (f : M ⟶ N) :
    negativeCyclicMap f ≫ N.negativeCyclicToPeriodicCyclic =
      M.negativeCyclicToPeriodicCyclic ≫ periodicCyclicMap f := by
  simp [negativeCyclicToPeriodicCyclic_def, periodicCyclicStageZeroIso_inv_naturality_assoc]

/-- The canonical map `HC⁻_n(M) ⟶ HP_n(M)` is natural in `M`. -/
@[reassoc]
theorem homologyMap_negativeCyclicToPeriodicCyclic_naturality [CategoryWithHomology C]
    (f : M ⟶ N) (n : ℤ) :
    HomologicalComplex.homologyMap (negativeCyclicMap f) n ≫
        HomologicalComplex.homologyMap N.negativeCyclicToPeriodicCyclic n =
      HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n ≫
        HomologicalComplex.homologyMap (periodicCyclicMap f) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    negativeCyclicToPeriodicCyclic_naturality]

variable (C) in
/-- The periodic cyclic complex as a functor from mixed complexes to chain complexes. -/
@[simps]
noncomputable def periodicCyclicFunctor : MixedComplex C ⥤ ChainComplex C ℤ where
  obj M := M.periodicCyclic
  map f := periodicCyclicMap f

end Functoriality

end MixedComplex

end TauCeti
