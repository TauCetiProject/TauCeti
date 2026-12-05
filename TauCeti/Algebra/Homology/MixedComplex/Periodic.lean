/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic

/-!
# The periodic cyclic complex of a mixed complex

For a mixed complex `(M, b, B)` and a formal variable `u` of homological degree `-2`, the
periodic cyclic complex is `CP(M) = (M((u)), b + u B)`, Laurent series with a finite lower bound
on the `u`-exponents: its term in degree `n` is `colim_{r → ∞} ∏_{i ≥ -r} M_{n + 2 i}`. Its
homology is the periodic cyclic homology `HP_n(M)`.

We build it as the colimit, in chain complexes, of the stages `u ^ (-r) CC⁻(M)`
(`TauCeti.MixedComplex.periodicStage M r`), whose term in degree `n` is
`∏_{i ≥ 0} M_{n - 2 r + 2 i}`, the coefficient of `u ^ (i - r)` lying in `M_{n - 2 r + 2 i}`.
This is the negative cyclic complex `CC⁻(M)` reindexed by `n ↦ n - 2 r`. The stage `r` includes
into the stage `r + 1` (`TauCeti.MixedComplex.periodicStageMap`) by renumbering the coefficients,
the coefficient of `u ^ (-(r + 1))` being zero. A morphism of mixed complexes acts on each stage
compatibly with these inclusions, which makes `CP` a functor.

The colimit, rather than the product over all `i ∈ ℤ`, is what bounds the `u`-exponents from
below: for the mixed complex with `M_n = k` in every degree and `b = B = 0`, the family with every
coefficient `1` in `∏_{i ∈ ℤ} k` is not a Laurent series.

## Main definitions

* `TauCeti.MixedComplex.periodicStage M r`: the stage `u ^ (-r) CC⁻(M)`.
* `TauCeti.MixedComplex.periodicStageπ M r n i`: the coefficient of `u ^ (i - r)` on the stage
  `r` in degree `n`.
* `TauCeti.MixedComplex.periodicStageMap M r`: the inclusion of the stage `r` into the stage
  `r + 1`.
* `TauCeti.MixedComplex.periodic`: the periodic cyclic complex `CP(M)`, the colimit of the
  stages, in a preadditive category with products and colimits indexed by `ℕ`.
* `TauCeti.MixedComplex.toPeriodic M r`: the map from the stage `r` to `CP(M)`.
* `TauCeti.MixedComplex.periodicMap`, `TauCeti.MixedComplex.periodicFunctor`: functoriality.

## Main results

* `TauCeti.MixedComplex.periodicStageMap_f_π_zero`,
  `TauCeti.MixedComplex.periodicStageMap_f_π_succ`: the coefficients of the stage inclusions.
* `TauCeti.MixedComplex.periodicStageMap_comp_toPeriodic`: the maps to `CP(M)` are compatible
  with the stage inclusions.
* `TauCeti.MixedComplex.toPeriodic_comp_periodicMap`: `CP(f)` restricts to `f` on each stage.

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

variable {C : Type u} [Category.{v} C] [Preadditive C]

section

variable (M : MixedComplex C)

/-- Transporting along an equality of indices commutes with `B`, on the source. -/
@[reassoc (attr := simp)]
lemma XIsoOfEq_hom_comp_B {i j : ℤ} (h : i = j) (k : ℤ) :
    (M.complex.XIsoOfEq h).hom ≫ M.B j k = M.B i k := by
  subst h
  simp

/-- Transporting along an equality of indices commutes with `B`, on the target. -/
@[reassoc (attr := simp)]
lemma B_comp_XIsoOfEq_hom (i : ℤ) {j k : ℤ} (h : j = k) :
    M.B i j ≫ (M.complex.XIsoOfEq h).hom = M.B i k := by
  subst h
  simp

end

variable [HasProductsOfShape ℕ C] (M : MixedComplex C)

/-- The stage `u ^ (-r) CC⁻(M)` of the periodic cyclic complex: its term in degree `n` is
`∏_{i ≥ 0} M_{n - 2 r + 2 i}`, the coefficient of `u ^ (i - r)` lying in `M_{n - 2 r + 2 i}`,
with the differential `b + u B` of `CC⁻(M)` from degree `n - 2 r`. -/
noncomputable def periodicStage (r : ℕ) : ChainComplex C ℤ where
  X n := M.negativeCyclic.X (n - 2 * r)
  d n m := M.negativeCyclic.d (n - 2 * r) (m - 2 * r)
  shape n m h := M.negativeCyclic.shape _ _ (by simp only [ComplexShape.down_Rel] at h ⊢; omega)
  d_comp_d' _ _ _ _ _ := M.negativeCyclic.d_comp_d _ _ _

/-- The term of the stage `r` in degree `n` is `∏_{i ≥ 0} M_{n - 2 r + 2 i}`. -/
lemma periodicStage_X (r : ℕ) (n : ℤ) :
    (M.periodicStage r).X n = ∏ᶜ fun i : ℕ ↦ M.complex.X (n - 2 * r + 2 * i) :=
  (rfl)

/-- The differential of the stage `r` is that of `CC⁻(M)`, reindexed by `n ↦ n - 2 r`. -/
lemma periodicStage_d (r : ℕ) (n m : ℤ) :
    (M.periodicStage r).d n m = M.negativeCyclic.d (n - 2 * r) (m - 2 * r) :=
  (rfl)

/-- The coefficient of `u ^ (i - r)` on the stage `r` in degree `n`, the projection
`(u ^ (-r) CC⁻(M))_n ⟶ M_{n - 2 r + 2 i}`. -/
noncomputable def periodicStageπ (r : ℕ) (n : ℤ) (i : ℕ) :
    (M.periodicStage r).X n ⟶ M.complex.X (n - 2 * r + 2 * i) :=
  Pi.π (fun i : ℕ ↦ M.complex.X (n - 2 * r + 2 * i)) i

/-- Two morphisms into a term of the stage `r` with the same coefficients are equal. -/
@[ext]
lemma periodicStage_hom_ext {r : ℕ} {n : ℤ} {Z : C} {f g : Z ⟶ (M.periodicStage r).X n}
    (h : ∀ i, f ≫ M.periodicStageπ r n i = g ≫ M.periodicStageπ r n i) : f = g :=
  Pi.hom_ext _ _ h

/-- The `u ^ (-r)`-coefficient of the differential of the stage `r` is `b`. -/
@[reassoc (attr := simp)]
lemma periodicStage_d_π_zero (r : ℕ) (n m : ℤ) :
    (M.periodicStage r).d n m ≫ M.periodicStageπ r m 0 =
      M.periodicStageπ r n 0 ≫ M.complex.d _ _ :=
  M.negativeCyclic_d_π_zero _ _

/-- The `u ^ (i + 1 - r)`-coefficient of the differential of the stage `r` is
`b x_{i + 1} + B x_i`. -/
@[reassoc (attr := simp)]
lemma periodicStage_d_π_succ (r : ℕ) (n m : ℤ) (i : ℕ) :
    (M.periodicStage r).d n m ≫ M.periodicStageπ r m (i + 1) =
      M.periodicStageπ r n (i + 1) ≫ M.complex.d _ _ + M.periodicStageπ r n i ≫ M.B _ _ :=
  M.negativeCyclic_d_π_succ _ _ i

/-- The coefficient of the inclusion of the stage `r` into the stage `r + 1`, in degree `n`: the
coefficient of `u ^ (-(r + 1))` is zero, and that of `u ^ (j + 1 - (r + 1)) = u ^ (j - r)` is the
coefficient `j` of the stage `r`. -/
noncomputable def periodicStageMapCoeff (r : ℕ) (n : ℤ) :
    (j : ℕ) → ((M.periodicStage r).X n ⟶ M.complex.X (n - 2 * (r + 1 : ℕ) + 2 * j))
  | 0 => 0
  | j + 1 => M.periodicStageπ r n j ≫ (M.complex.XIsoOfEq (by omega)).hom

/-- The inclusion `u ^ (-r) CC⁻(M) ⟶ u ^ (-(r + 1)) CC⁻(M)` of the stage `r` into the stage
`r + 1`, in degree `n`. -/
noncomputable def periodicStageMapF (r : ℕ) (n : ℤ) :
    (M.periodicStage r).X n ⟶ (M.periodicStage (r + 1)).X n :=
  Pi.lift (M.periodicStageMapCoeff r n)

@[reassoc (attr := simp)]
private lemma periodicStageMapF_π_zero (r : ℕ) (n : ℤ) :
    M.periodicStageMapF r n ≫ M.periodicStageπ (r + 1) n 0 = 0 :=
  Pi.lift_comp_π _ _

@[reassoc (attr := simp)]
private lemma periodicStageMapF_π_succ (r : ℕ) (n : ℤ) (j : ℕ) :
    M.periodicStageMapF r n ≫ M.periodicStageπ (r + 1) n (j + 1) =
      M.periodicStageπ r n j ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  Pi.lift_comp_π _ _

/-- The inclusion `u ^ (-r) CC⁻(M) ⟶ u ^ (-(r + 1)) CC⁻(M)` of the stage `r` into the stage
`r + 1`: it renumbers the coefficients, the new coefficient of `u ^ (-(r + 1))` being zero. -/
noncomputable def periodicStageMap (r : ℕ) : M.periodicStage r ⟶ M.periodicStage (r + 1) where
  f n := M.periodicStageMapF r n
  comm' n m _ := by
    ext (_ | _ | j) <;>
      simp

/-- The `u ^ (-(r + 1))`-coefficient of the inclusion of the stage `r` is zero. -/
@[reassoc (attr := simp)]
lemma periodicStageMap_f_π_zero (r : ℕ) (n : ℤ) :
    (M.periodicStageMap r).f n ≫ M.periodicStageπ (r + 1) n 0 = 0 :=
  M.periodicStageMapF_π_zero r n

/-- The coefficient `j + 1` of the inclusion of the stage `r` is the coefficient `j` of the
stage `r`. -/
@[reassoc (attr := simp)]
lemma periodicStageMap_f_π_succ (r : ℕ) (n : ℤ) (j : ℕ) :
    (M.periodicStageMap r).f n ≫ M.periodicStageπ (r + 1) n (j + 1) =
      M.periodicStageπ r n j ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.periodicStageMapF_π_succ r n j

/-- The sequence of stages `CC⁻(M) ⟶ u ^ (-1) CC⁻(M) ⟶ u ^ (-2) CC⁻(M) ⟶ ⋯`. -/
noncomputable def periodicDiagram : ℕ ⥤ ChainComplex C ℤ :=
  Functor.ofSequence M.periodicStageMap

section StageHom

variable {M} {N : MixedComplex C}

/-- The chain map between the stages `r` induced by a morphism of mixed complexes: the map
`CC⁻(f)` reindexed by `n ↦ n - 2 r`. -/
noncomputable def periodicStageHom (f : M ⟶ N) (r : ℕ) : M.periodicStage r ⟶ N.periodicStage r where
  f n := (negativeCyclicMap f).f (n - 2 * r)
  comm' _ _ _ := (negativeCyclicMap f).comm _ _

/-- The coefficients of the map induced on the stages by a morphism of mixed complexes. -/
@[reassoc (attr := simp)]
lemma periodicStageHom_f_π (f : M ⟶ N) (r : ℕ) (n : ℤ) (i : ℕ) :
    (periodicStageHom f r).f n ≫ N.periodicStageπ r n i =
      M.periodicStageπ r n i ≫ f.hom.f (n - 2 * r + 2 * i) :=
  negativeCyclicMap_f_π f _ i

/-- The maps induced on the stages commute with the stage inclusions. -/
@[reassoc]
lemma periodicStageMap_comp_periodicStageHom (f : M ⟶ N) (r : ℕ) :
    M.periodicStageMap r ≫ periodicStageHom f (r + 1) =
      periodicStageHom f r ≫ N.periodicStageMap r := by
  ext n : 1
  ext (_ | j) <;>
    simp [HomologicalComplex.XIsoOfEq_hom_naturality]

end StageHom

variable [HasColimitsOfShape ℕ C]

/-- The **periodic cyclic complex** `CP(M) = (M((u)), b + u B)` of a mixed complex, with `u` of
degree `-2`: the colimit of the stages `u ^ (-r) CC⁻(M)`, so that in degree `n` it is
`colim_{r → ∞} ∏_{i ≥ -r} M_{n + 2 i}` (Loday and Quillen, Definition, p. 568). -/
noncomputable def periodic : ChainComplex C ℤ :=
  colimit M.periodicDiagram

/-- The map from the stage `u ^ (-r) CC⁻(M)` to `CP(M)`. -/
noncomputable def toPeriodic (r : ℕ) : M.periodicStage r ⟶ M.periodic :=
  colimit.ι M.periodicDiagram r

/-- The maps from the stages to `CP(M)` are compatible with the stage inclusions. -/
@[reassoc (attr := simp)]
lemma periodicStageMap_comp_toPeriodic (r : ℕ) :
    M.periodicStageMap r ≫ M.toPeriodic (r + 1) = M.toPeriodic r := by
  rw [toPeriodic, toPeriodic, ← colimit.w M.periodicDiagram (homOfLE (Nat.le_add_right r 1))]
  congr 1
  exact (Functor.ofSequence_map_homOfLE_succ _ r).symm

/-- Two chain maps out of `CP(M)` agreeing on every stage are equal. -/
@[ext]
lemma periodic_hom_ext {K : ChainComplex C ℤ} {f g : M.periodic ⟶ K}
    (h : ∀ r, M.toPeriodic r ≫ f = M.toPeriodic r ≫ g) : f = g :=
  colimit.hom_ext h

variable {M} {N P : MixedComplex C}

section Functoriality

/-- The natural transformation between the sequences of stages induced by a morphism of mixed
complexes. -/
noncomputable def periodicDiagramMap (f : M ⟶ N) : M.periodicDiagram ⟶ N.periodicDiagram :=
  NatTrans.ofSequence (periodicStageHom f) fun r ↦ by
    simp only [periodicDiagram, Functor.ofSequence_map_homOfLE_succ]
    exact periodicStageMap_comp_periodicStageHom f r

/-- The chain map `CP(M) ⟶ CP(N)` induced by a morphism of mixed complexes, acting on each
stage. -/
noncomputable def periodicMap (f : M ⟶ N) : M.periodic ⟶ N.periodic :=
  colim.map (periodicDiagramMap f)

/-- `CP(f)` restricts to the map induced by `f` on each stage. -/
@[reassoc (attr := simp)]
lemma toPeriodic_comp_periodicMap (f : M ⟶ N) (r : ℕ) :
    M.toPeriodic r ≫ periodicMap f = periodicStageHom f r ≫ N.toPeriodic r :=
  colimit.ι_map (periodicDiagramMap f) r

/-- The identity of a mixed complex induces the identity of `CP`. -/
@[simp]
lemma periodicMap_id : periodicMap (𝟙 M) = 𝟙 M.periodic := by
  ext r : 1
  rw [toPeriodic_comp_periodicMap, Category.comp_id]
  convert Category.id_comp (M.toPeriodic r)
  ext n : 1
  simp only [periodicStageHom, negativeCyclicMap_id, HomologicalComplex.id_f]
  rfl

/-- `CP` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma periodicMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    periodicMap (f ≫ g) = periodicMap f ≫ periodicMap g := by
  ext r : 1
  rw [toPeriodic_comp_periodicMap, toPeriodic_comp_periodicMap_assoc,
    toPeriodic_comp_periodicMap, ← Category.assoc]
  congr 1
  ext n : 1
  simp only [periodicStageHom, negativeCyclicMap_comp, HomologicalComplex.comp_f]
  rfl

variable (C) in
/-- The periodic cyclic complex as a functor from mixed complexes to chain complexes. -/
@[simps]
noncomputable def periodicFunctor : MixedComplex C ⥤ ChainComplex C ℤ where
  obj M := M.periodic
  map f := periodicMap f

end Functoriality

end MixedComplex

end TauCeti
