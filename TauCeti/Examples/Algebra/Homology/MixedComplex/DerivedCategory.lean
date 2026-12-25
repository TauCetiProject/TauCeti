/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.DerivedCategory.Totalization
public import TauCeti.Examples.Algebra.Homology.MixedComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Double
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.HomologySequence

/-!
# Examples in the derived category of mixed complexes

Let `k` be a nonzero ring. These examples show what the derived category of mixed
complexes (`TauCeti.MixedComplex.DerivedCategory`) remembers.

* The mixed complex `(k, 0, 0)` is the trivial mixed complex on `k`.
* Let `M` be `k` in degrees `0` and `1` with `b = 0` and `B : M₀ ⟶ M₁` the identity. Then
  `HC⁻_1(M) = k` and `HC⁻_0(M) = 0`. Replacing `B` by `0` does not change the `b`-complex, but
  gives `HC⁻_0 ≠ 0`. So `M` and its underlying `b`-complex with `B = 0` are not isomorphic in the
  derived category: an object is not determined by its `b`-homology.
* Let `M` be `k` in degrees `0` and `1` with `b` the identity and `B = 0`. Then `M` becomes zero in
  the derived category, although it is not zero as a mixed complex: the localization functor `Q`
  inverts the morphism `0 ⟶ M`. Regarded as complexes of mixed complexes concentrated in degree
  zero, `0 ⟶ M` is not a quasi-isomorphism, since the homology of the target in degree zero is `M`.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open CategoryTheory Limits TauCeti.MixedComplex TauCeti.MixedComplex.DerivedCategory

namespace TauCeti.Examples.MixedComplex

variable (k : Type) [Ring k]

/-- In the derived category, `(k, 0, 0)` is the trivial mixed complex on the complex `k`
concentrated in degree `0`. -/
noncomputable example
    [(HomologicalComplex.quasiIso (ModuleCat.{0} k) (ComplexShape.down ℤ)).HasLocalization]
    [(quasiIso (ModuleCat.{0} k)).HasLocalization] :
    (Q _).obj (unitMixedComplex k) ≅ (trivialFunctor (ModuleCat.{0} k)).obj
      (HomologicalComplexUpToQuasiIso.Q.obj
        ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (ModuleCat.of k k))) :=
  (Q _).mapIso (eqToIso (unitMixedComplex_eq k)) ≪≫ ((trivialFunctorFactors _).app _).symm

section B

/-- `k` in degrees `0` and `1`, with `b = 0` and `B : M₀ ⟶ M₁` the identity, as a mixed complex. -/
noncomputable def connesMixedComplex : TauCeti.MixedComplex (ModuleCat.{0} k) where
  complex := twoTermComplex k 0
  B := twoTermBFamily k 0
  shape_B := twoTermBFamily_shape k 0
  B_B := twoTermBFamily_comp_twoTermBFamily k 0
  d_B_add_B_d i := by simp

lemma connesMixedComplex_complex : (connesMixedComplex k).complex = twoTermComplex k 0 := (rfl)

/-- The operator `B` of `connesMixedComplex` is the identity `M₀ ⟶ M₁`, up to the identification
`connesMixedComplex_complex` of the terms. -/
lemma connesMixedComplex_B (i j : ℤ) :
    (connesMixedComplex k).B i j = eqToHom (by rw [connesMixedComplex_complex]) ≫
      twoTermBFamily k 0 i j ≫ eqToHom (by rw [connesMixedComplex_complex]) :=
  -- The complex of `connesMixedComplex k` is `twoTermComplex k 0` by definition, so both `eqToHom`s
  -- are identities by definition.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

@[simp]
lemma connesMixedComplex_d (i j : ℤ) : (connesMixedComplex k).complex.d i j = 0 := by
  rw [connesMixedComplex_complex, HomologicalComplex.double_zero_d]

lemma isZero_connesMixedComplex_X {i : ℤ} (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    IsZero ((connesMixedComplex k).complex.X i) := by
  rw [connesMixedComplex_complex]
  exact isZero_twoTermComplex_X k 0 h₀ h₁

/-- `HC⁻_0` of `k` in degrees `0` and `1`, with `b = 0` and `B` the identity, vanishes: a cycle of
degree `0` is `x u ^ 0` with `B x = 0`. -/
theorem isZero_negativeCyclic_homology_zero_connesMixedComplex :
    IsZero ((connesMixedComplex k).negativeCyclic.homology 0) := by
  let M := connesMixedComplex k
  have h : M.negativeCyclic.iCycles 0 = 0 := by
    refine M.negativeCyclic_hom_ext fun i ↦ ?_
    rcases i with _ | i
    · -- The `u ^ 1`-coefficient of the boundary of `∑ xᵢ u ^ i` is `B x₀`, as `b = 0`.
      have h := M.negativeCyclic.iCycles_d 0 (-1) =≫ M.negativeCyclicπ (-1) (0 + 1)
      have : IsIso (M.B (0 + 2 * ((0 : ℕ) : ℤ)) (-1 + 2 * ((0 + 1 : ℕ) : ℤ))) := by
        have := isIso_twoTermBFamily k 0 (i := 0 + 2 * ((0 : ℕ) : ℤ))
          (j := -1 + 2 * ((0 + 1 : ℕ) : ℤ)) (by simp) (by simp)
        rw [connesMixedComplex_B]
        infer_instance
      rw [Category.assoc, negativeCyclic_d_π_succ, connesMixedComplex_d, comp_zero,
        zero_add (M.negativeCyclicπ 0 0 ≫ _), zero_comp] at h
      rw [zero_comp]
      exact zero_of_comp_mono _ ((Category.assoc _ _ _).trans h)
    · exact (isZero_connesMixedComplex_X k (by omega) (by omega)).eq_of_tgt _ _
  exact (IsZero.of_mono_eq_zero _ h).of_epi (M.negativeCyclic.homologyπ 0)

lemma isZero_negativeCyclic_homology_connesMixedComplex {n : ℤ} (hn : 2 ≤ n) :
    IsZero ((connesMixedComplex k).negativeCyclic.homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ ((connesMixedComplex k).isZero_negativeCyclic_X
    fun _ ↦ isZero_connesMixedComplex_X k (by omega) (by omega))

/-- `HC⁻_1` of `k` in degrees `0` and `1`, with `b = 0` and `B` the identity, is `k`. -/
theorem nonempty_negativeCyclic_homology_one_connesMixedComplex_iso :
    Nonempty ((connesMixedComplex k).negativeCyclic.homology 1 ≅ ModuleCat.of k k) := by
  let M := connesMixedComplex k
  -- The exact sequences below are those for `n = 3` and `n = 2`, at `HC⁻_{3 - 2}` and `HH_{2 - 1}`;
  -- both degrees reduce to `1` by evaluation of integer literals.
  have : Mono (HomologicalComplex.homologyMap M.fromNegativeCyclic 1) :=
    (M.exact_negativeCyclicHomologyU_homologyMap_fromNegativeCyclic 3).mono_g
      ((isZero_negativeCyclic_homology_connesMixedComplex k (by simp)).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap M.fromNegativeCyclic 1) :=
    (M.exact_homologyMap_fromNegativeCyclic_negativeCyclicHomologyB 2).epi_f
      ((isZero_negativeCyclic_homology_connesMixedComplex k le_rfl).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (HomologicalComplex.homologyMap M.fromNegativeCyclic 1)
  exact ⟨asIso (HomologicalComplex.homologyMap M.fromNegativeCyclic 1) ≪≫
    (M.complex.XIsoHomologyOfDEqZero 1 (connesMixedComplex_d k _ _)
      (connesMixedComplex_d k _ _)).symm ≪≫ eqToIso (by rw [connesMixedComplex_complex]) ≪≫
        HomologicalComplex.doubleXIso₀ _ _⟩

/-- If `B` is replaced by `0`, then `HC⁻_0` is not zero any more. -/
theorem not_isZero_negativeCyclic_homology_zero_ofComplex [Nontrivial k] :
    ¬ IsZero (((ofComplex _).obj (twoTermComplex k 0)).negativeCyclic.homology 0) := by
  intro h
  let M := (ofComplex _).obj (twoTermComplex k 0)
  have hM : IsZero (M.complex.homology 0) := by
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id,
      ← M.toNegativeCyclicOfBEqZero_fromNegativeCyclic (ofComplex_obj_B _),
      HomologicalComplex.homologyMap_comp, h.eq_of_tgt (HomologicalComplex.homologyMap _ 0) 0,
      zero_comp]
  exact not_isZero_twoTermComplex_X_zero k 0 (hM.of_iso (M.complex.XIsoHomologyOfDEqZero 0
    (HomologicalComplex.double_zero_d (by simp) _ _)
      (HomologicalComplex.double_zero_d (by simp) _ _)))

/-- The two mixed complexes have the same underlying `b`-complex. -/
example : (connesMixedComplex k).complex = ((ofComplex _).obj (twoTermComplex k 0)).complex :=
  connesMixedComplex_complex k

/-- They are not isomorphic in the derived category of mixed complexes, since their negative cyclic
homology differs: an object of the derived category is not determined by its `b`-homology. -/
theorem not_nonempty_Q_obj_connesMixedComplex_iso [Nontrivial k]
    [(quasiIso (ModuleCat.{0} k)).HasLocalization] :
    ¬ Nonempty ((Q _).obj (connesMixedComplex k) ≅
      (Q _).obj ((ofComplex _).obj (twoTermComplex k 0))) := by
  rintro ⟨e⟩
  let F := homologyFunctorOfFactors (negativeCyclicLocalizerMorphism k) 0
  exact not_isZero_negativeCyclic_homology_zero_ofComplex k
    ((isZero_negativeCyclic_homology_zero_connesMixedComplex k).of_iso
      ((F.app _).symm ≪≫ (negativeCyclicHomologyFunctor k 0).mapIso e.symm ≪≫ F.app _))

end B

section Acyclic

/-- `k` in degrees `0` and `1`, with `b : M₁ ⟶ M₀` the identity and `B = 0`, as a mixed complex. -/
noncomputable abbrev acyclicMixedComplex : TauCeti.MixedComplex (ModuleCat.{0} k) :=
  (ofComplex _).obj (twoTermComplex k (𝟙 _))

/-- This mixed complex becomes zero in the derived category. -/
theorem isZero_Q_obj_acyclicMixedComplex [(quasiIso (ModuleCat.{0} k)).HasLocalization] :
    IsZero ((Q _).obj (acyclicMixedComplex k)) := by
  rw [isZero_Q_obj_iff, ofComplex_obj_complex]
  exact HomologicalComplex.acyclic_double_of_isIso _ _ (by simp)

/-- It is not zero as a mixed complex. -/
theorem not_isZero_acyclicMixedComplex [Nontrivial k] : ¬ IsZero (acyclicMixedComplex k) := by
  intro h
  have h₀ := (HomologicalComplex.eval _ _ 0).map_isZero
    ((TauCeti.MixedComplex.forget _).map_isZero h)
  rw [TauCeti.MixedComplex.forget_obj, ofComplex_obj_complex, HomologicalComplex.eval_obj] at h₀
  exact not_isZero_twoTermComplex_X_zero k (𝟙 _) h₀

/-- As a complex of mixed complexes concentrated in degree `0`, it has nonzero homology in degree
`0`, so it does not become zero when the morphisms inducing isomorphisms on the homology of such
complexes are inverted. -/
theorem not_isZero_homology_single_acyclicMixedComplex [Nontrivial k] :
    ¬ IsZero (((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
      (acyclicMixedComplex k)).homology 0) := fun h ↦
  not_isZero_acyclicMixedComplex k
    (h.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0 _).symm)

end Acyclic

end TauCeti.Examples.MixedComplex
