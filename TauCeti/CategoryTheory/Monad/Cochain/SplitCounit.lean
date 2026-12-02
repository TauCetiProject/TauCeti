/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.Op
public import TauCeti.AlgebraicTopology.ExtraCodegeneracy
public import TauCeti.CategoryTheory.Monad.Cochain.Basic
public import TauCeti.CategoryTheory.Monad.SimplicialResolution.SplitCounit
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Comonad cohomology of objects whose counit splits

Let `G` be a comonad on a `k`-linear category `C`, and let `X` be an object whose counit
`G X ⟶ X` has a section, that is, an object which is projective relative to `G`. Then the
comonad cochain complex `C_G(X, Y)`, with `Hom(G^(n+1) X, Y)` in degree `n`, is exact in positive
degrees and its degree zero cohomology is `Hom(X, Y)`, for every coefficient object `Y`.

More precisely, a section of the counit makes the augmentation `Hom(X, Y) ⟶ C_G(X, Y)`,
precomposition with the counit, a homotopy equivalence (`Comonad.cochainComplexHomotopyEquiv`).
It is obtained by applying `Hom(-, Y)` to the extra degeneracy
`Comonad.opResolutionExtraDegeneracy` of the reversed resolution of `X`, which inserts the section
as the innermost layer, and contracting the resulting complex with
`CosimplicialObject.Augmented.ExtraCodegeneracy.homotopyEquivOfOpFunctor`. Only the existence of
a section matters for the cohomology, so the remaining statements assume
`IsSplitEpi (G.ε.app X)`.

In particular this holds for every free object `G W`, whose counit is split by the
comultiplication (`Comonad.isSplitEpi_ε_app_obj`).

## Main declarations

* `CategoryTheory.Comonad.cochainComplexHomotopyEquiv`: a section of the counit at `X` makes the
  augmentation `Hom(X, Y) ⟶ C_G(X, Y)` a homotopy equivalence;
* `CategoryTheory.Comonad.quasiIso_cochainComplexAugmentation`: if the counit at `X` splits, the
  augmentation is a quasi-isomorphism;
* `CategoryTheory.Comonad.exactAt_cochainComplex` and
  `CategoryTheory.Comonad.isZero_cochainComplex_homology`: the comonad cohomology `H^n(X, Y)`
  vanishes for `n ≠ 0`;
* `CategoryTheory.Comonad.cochainComplexHomologyZeroIso`: `H^0(X, Y) ≅ Hom(X, Y)`, induced by
  precomposition with the counit.

## References

* M. Barr and J. Beck, *Homology and standard constructions*, in *Seminar on Triples and
  Categorical Homology Theory*, Lecture Notes in Math. 80, Springer, 1969, §§1, 4.
* A. M. Gainutdinov, J. Haferkamp and C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Lemma 2.5 and Proposition 2.12.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicTopology Limits

universe w v u

namespace CategoryTheory.Comonad

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (G : Comonad C) (k : Type w) [Ring k] [Linear k C]

section SplitEpi

variable {G} {X : C}

/-- A section `a` of the counit `G X ⟶ X` makes the augmentation of the comonad cochain complex,
from `Hom(X, Y)` placed in degree zero, a homotopy equivalence. -/
def cochainComplexHomotopyEquiv (a : SplitEpi (G.ε.app X)) (Y : C) :
    HomotopyEquiv ((CochainComplex.single₀ (ModuleCat k)).obj (ModuleCat.of k (X ⟶ Y)))
      (((G.cochainComplex k).obj (op X)).obj Y) :=
  -- Apply `Hom(-, Y)` to the extra degeneracy of the reversed resolution, and move the reversal
  -- past `Hom(-, Y)`: this is an extra codegeneracy of the reversed augmented cochains.
  ((((opResolutionExtraDegeneracy a).rightOp.ofIso
    (G.augmentedSimplicialResolution.obj X).opFunctorObjRightOpIso).map
      ((linearYoneda k C).obj Y)).ofIso
    (CosimplicialObject.Augmented.whiskeringObjObjOpFunctorObjIso _ _)).homotopyEquivOfOpFunctor

/-- The homotopy equivalence of a section of the counit is the augmentation, precomposition with
the counit. -/
@[simp]
lemma cochainComplexHomotopyEquiv_hom (a : SplitEpi (G.ε.app X)) (Y : C) :
    (cochainComplexHomotopyEquiv k a Y).hom = G.cochainComplexAugmentation k X Y := by
  apply HomologicalComplex.from_single_hom_ext
  rw [cochainComplexAugmentation_f_zero, cochainAugmentation_def, cochainComplexHomotopyEquiv,
    CosimplicialObject.Augmented.ExtraCodegeneracy.homotopyEquivOfOpFunctor_hom]
  exact AlternatingCofaceMapComplex.ε_app_f_zero
    (((G.cochainCosimplicialAugmented k).obj (op X)).obj Y)

end SplitEpi

omit [Preadditive C] in
/-- At a free object `G W`, the counit is split by the comultiplication. -/
instance isSplitEpi_ε_app_obj (W : C) : IsSplitEpi (G.ε.app (G.obj W)) :=
  IsSplitEpi.mk' ⟨G.δ.app W, G.left_counit W⟩

section IsSplitEpi

variable (X Y : C) [IsSplitEpi (G.ε.app X)]

/-- If the counit `G X ⟶ X` has a section, the augmentation of the comonad cochain complex,
from `Hom(X, Y)` placed in degree zero, is a quasi-isomorphism. -/
instance quasiIso_cochainComplexAugmentation :
    QuasiIso (G.cochainComplexAugmentation k X Y) := by
  rw [← cochainComplexHomotopyEquiv_hom k (IsSplitEpi.exists_splitEpi (f := G.ε.app X)).some Y]
  infer_instance

/-- If the counit `G X ⟶ X` has a section, the comonad cochain complex of `X` with coefficients
in `Y` is exact in every nonzero degree. -/
theorem exactAt_cochainComplex (n : ℕ) (hn : n ≠ 0) :
    (((G.cochainComplex k).obj (op X)).obj Y).ExactAt n :=
  (exactAt_iff_of_quasiIsoAt (G.cochainComplexAugmentation k X Y) n).1
    (HomologicalComplex.exactAt_single_obj _ _ _ _ hn)

/-- If the counit `G X ⟶ X` has a section, the comonad cohomology of `X` with coefficients in `Y`
vanishes in every nonzero degree. -/
theorem isZero_cochainComplex_homology (n : ℕ) (hn : n ≠ 0) :
    IsZero ((((G.cochainComplex k).obj (op X)).obj Y).homology n) :=
  (G.exactAt_cochainComplex k X Y n hn).isZero_homology

/-- If the counit `G X ⟶ X` has a section, the degree zero comonad cohomology of `X` with
coefficients in `Y` is `Hom(X, Y)`, through the augmentation, precomposition with the counit. -/
def cochainComplexHomologyZeroIso :
    ModuleCat.of k (X ⟶ Y) ≅ (((G.cochainComplex k).obj (op X)).obj Y).homology 0 :=
  (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm ≪≫
    asIso (HomologicalComplex.homologyMap (G.cochainComplexAugmentation k X Y) 0)

/-- The identification `Hom(X, Y) ≅ H^0(X, Y)` sends `f` to the class of the degree zero cocycle
`G.ε.app X ≫ f`. -/
lemma cochainComplexHomologyZeroIso_hom :
    (G.cochainComplexHomologyZeroIso k X Y).hom =
      (((G.cochainComplex k).obj (op X)).obj Y).liftCycles (G.cochainAugmentation k X Y) 1
          (by simp) (G.cochainAugmentation_comp_d k X Y) ≫
        (((G.cochainComplex k).obj (op X)).obj Y).homologyπ 0 := by
  rw [cochainComplexHomologyZeroIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    ← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ _)]
  simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]

end IsSplitEpi

end CategoryTheory.Comonad
