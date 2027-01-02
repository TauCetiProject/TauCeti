/-
Copyright (c) 2026 The Tau Ceti contributors and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Basic.Real.Basic

/-!
# Cover ranks and conditional exact-character calculations

A linear adjunction and a rigid pairing compare cover Hom ranks. Given explicit
composition expansions, module realizations and character laws, the resulting
conditional identities evaluate additive homomorphisms on abelian K₀.

This module does not construct the nonsemisimple Frobenius–Perron character,
the finite Deligne product, or the center-forgetful comparison of EGNO (7.53).
Those prerequisite results are needed for the original canonical-algebra
Frobenius–Perron dimension theorem; the conditional identities below do not assert it.
The characteristic-two finite representation witness discharges its actual data
separately.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, Tensor Categories, AMS 2015,
  Definition 7.9.12, Remark 7.9.13 and Proposition 7.16.5, printed pages 149–150
  and 167–168. The tensor-reversed factor reverses tensor order, not arrows.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory
open scoped ModuleCat.Algebra

namespace TauCeti.CanonicalAlgebraDimension

section RepresentingRank

variable {k C D : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Category D] [Preadditive D] [Linear k D]
  {T : D ⥤ C} {R : C ⥤ D}

/-- The actual representing object at the unit has the Hom rank to the paired dual.
In the canonical application E is an exterior projective cover and the pure isomorphism
comes from the Deligne extension. The extension need not be strong monoidal. -/
theorem coverRank_eq_dual (adj : T ⊣ R) [T.Additive] [T.Linear k] (P Q Qd : C)
    [ExactPairing Q Qd] (E : D) (onPure : T.obj E ≅ P ⊗ Q) :
    Module.finrank k (E ⟶ R.obj (𝟙_ C)) = Module.finrank k (P ⟶ Qd) := by
  let _ : R.Linear k := adj.right_adjoint_linear k
  exact (((adj.homLinearEquiv k E (𝟙_ C)).symm.trans
    (Linear.homCongr k onPure (Iso.refl _))).trans
    ((TauCeti.tensorRightHomLinearEquiv k P Q Qd (𝟙_ C)).trans
      (Linear.homCongr k (Iso.refl P) (λ_ Qd)))).finrank_eq

end RepresentingRank

section CoverMultiplicity

variable {k B BD C D : Type*} [Field k] [IsAlgClosed k]
  [Ring B] [Algebra k B] [Ring BD] [Algebra k BD]
  [Category C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Category D] [Abelian D] [Linear k D]
  (F : C ⥤ ModuleCat B) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
  (G : D ⥤ ModuleCat BD) [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
  {T : D ⥤ C} {R : C ⥤ D} [T.Additive] [T.Linear k]

/-- The two projective-cover multiplicities in the canonical-algebra computation agree.
The realization laws identify native categorical composition factors with those of the
actual finite-algebra models. The cover maps are the images of the actual categorical
maps, and the Hom ranks come from full linear faithfulness, not assumed multiplicity
identities. The two landed module-cover formulas apply before the rigid comparison. -/
theorem canonicalAlgebra_multiplicity (adj : T ⊣ R) (P S Q Qd : C) (E U : D)
    [ExactPairing Q Qd] (onPure : T.obj E ≅ P ⊗ Q)
    (π : P ⟶ S) (ρ : E ⟶ U)
    [IsSimpleModule B (F.obj S)] [FiniteDimensional k (F.obj S)]
    [IsSimpleModule BD (G.obj U)] [FiniteDimensional k (G.obj U)]
    [IsNoetherianObject Qd] [IsArtinianObject Qd]
    [IsNoetherianObject (R.obj (𝟙_ C))] [IsArtinianObject (R.obj (𝟙_ C))]
    [IsNoetherian B (F.obj Qd)] [IsArtinian B (F.obj Qd)]
    [IsNoetherian BD (G.obj (R.obj (𝟙_ C)))] [IsArtinian BD (G.obj (R.obj (𝟙_ C)))]
    (hπ : IsProjectiveCover (F.map π).hom) (hρ : IsProjectiveCover (G.map ρ).hom)
    (realizeC : CategoryTheory.jordanHolderMultiplicity Qd S =
      TauCeti.jordanHolderMultiplicity B (F.obj Qd) (F.obj S))
    (realizeD : CategoryTheory.jordanHolderMultiplicity (R.obj (𝟙_ C)) U =
      TauCeti.jordanHolderMultiplicity BD (G.obj (R.obj (𝟙_ C))) (G.obj U)) :
    CategoryTheory.jordanHolderMultiplicity (R.obj (𝟙_ C)) U =
      CategoryTheory.jordanHolderMultiplicity Qd S := by
  let eC := (F.homLinearEquiv k P Qd).trans (ModuleCat.homLinearEquiv (S := k))
  let eD := (G.homLinearEquiv k E (R.obj (𝟙_ C))).trans
    (ModuleCat.homLinearEquiv (S := k))
  have hC : Module.finrank k (P ⟶ Qd) = CategoryTheory.jordanHolderMultiplicity Qd S :=
    eC.finrank_eq.trans
      ((hπ.finrank_linearMap_eq_jordanHolderMultiplicity_of_isAlgClosed (F.obj Qd)).trans
        realizeC.symm)
  have hD : Module.finrank k (E ⟶ R.obj (𝟙_ C)) =
      CategoryTheory.jordanHolderMultiplicity (R.obj (𝟙_ C)) U :=
    eD.finrank_eq.trans
      ((hρ.finrank_linearMap_eq_jordanHolderMultiplicity_of_isAlgClosed
        (G.obj (R.obj (𝟙_ C)))).trans realizeD.symm)
  exact hD.symm.trans ((coverRank_eq_dual adj P Q Qd E onPure).trans hC)

end CoverMultiplicity

section TensorExtension

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [EssentiallySmall C] [EssentiallySmall D] [MonoidalCategory C]
  {ι : Type*} [Fintype ι]

/-- An additive exact functor preserves two given additive characters when their
composition expansions and values on pure pairs satisfy the stated laws.
No strong monoidal structure on the functor is required. -/
theorem character_tensorExtension (T : D ⥤ C) [T.Additive]
    [CategoryTheory.Limits.PreservesFiniteLimits T]
    [CategoryTheory.Limits.PreservesFiniteColimits T]
    (χC : AbelianK0 C →+ ℝ) (χD : AbelianK0 D →+ ℝ)
    (S : ι → C) (E : ι × ι → D) (multiplicity : D → ι × ι → ℕ)
    (basis : ∀ W : D, (AbelianK0.of W : AbelianK0 D) =
      ∑ p : ι × ι, multiplicity W p • AbelianK0.of (E p))
    (onPure : ∀ p : ι × ι, T.obj (E p) ≅ S p.1 ⊗ S p.2)
    (tensorCharacter : ∀ i j, χC (AbelianK0.of (S i ⊗ S j)) =
      χC (AbelianK0.of (S i)) * χC (AbelianK0.of (S j)))
    (exteriorCharacter : ∀ p : ι × ι, χD (AbelianK0.of (E p)) =
      χC (AbelianK0.of (S p.1)) * χC (AbelianK0.of (S p.2))) (W : D) :
    χC (AbelianK0.of (T.obj W)) = χD (AbelianK0.of W) := by
  let φ := χC.comp (AbelianK0.map T)
  have hp (p : ι × ι) : φ (AbelianK0.of (E p)) = χD (AbelianK0.of (E p)) := by
    dsimp only [φ, AddMonoidHom.comp_apply]
    rw [AbelianK0.map_of, AbelianK0.of_congr (onPure p), tensorCharacter,
      exteriorCharacter]
  have hmap : χC (AbelianK0.of (T.obj W)) = φ (AbelianK0.of W) := by
    simp only [φ, AddMonoidHom.comp_apply, AbelianK0.map_of]
  rw [hmap]
  rw [basis W, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [map_nsmul, hp]

end TensorExtension

section CharacterCalculation

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [EssentiallySmall C] [EssentiallySmall D] {ι : Type*} [Fintype ι]

/-- Evaluate the actual composition expansions, retaining projective-cover weights.
The multiplicity comparison is supplied by `canonicalAlgebra_multiplicity`; the two
basis laws are equalities in exact abelian K₀, rather than assumed dimension identities. -/
theorem character_canonicalAlgebra (χC : AbelianK0 C →+ ℝ) (χD : AbelianK0 D →+ ℝ)
    (S P Pd : ι → C) (E : ι × ι → D) (A : D)
    (mC : C → ι → ℕ) (mD : D → ι × ι → ℕ)
    (basisC : ∀ j, (AbelianK0.of (Pd j) : AbelianK0 C) =
      ∑ i, mC (Pd j) i • AbelianK0.of (S i))
    (basisA : (AbelianK0.of A : AbelianK0 D) = ∑ p, mD A p • AbelianK0.of (E p))
    (multiplicity : ∀ i j, mD A (i, j) = mC (Pd j) i)
    (exteriorCharacter : ∀ p, χD (AbelianK0.of (E p)) =
      χC (AbelianK0.of (S p.1)) * χC (AbelianK0.of (S p.2)))
    (dualCharacter : ∀ j, χC (AbelianK0.of (Pd j)) = χC (AbelianK0.of (P j))) :
    χD (AbelianK0.of A) =
      ∑ j, χC (AbelianK0.of (S j)) * χC (AbelianK0.of (P j)) := by
  classical
  rw [basisA, map_sum, Fintype.sum_prod_type]
  simp only [map_nsmul, exteriorCharacter, nsmul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← dualCharacter j, basisC j, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_nsmul, nsmul_eq_mul, multiplicity]
  ring

end CharacterCalculation

section ActualCovers

variable {k B BD C D : Type*} [Field k] [IsAlgClosed k]
  [Ring B] [Algebra k B] [Ring BD] [Algebra k BD]
  [Category C] [Abelian C] [Linear k C] [EssentiallySmall C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Category D] [Abelian D] [Linear k D] [EssentiallySmall D]
  [∀ X : C, IsNoetherianObject X] [∀ X : C, IsArtinianObject X]
  [∀ X : D, IsNoetherianObject X] [∀ X : D, IsArtinianObject X]
  {ι : Type*} [Fintype ι]

/-- A conditional exact-character identity from categorical composition factors and
projective covers. The module-cover formula proves the Hom-to-multiplicity comparisons;
the realization, basis and character laws remain explicit hypotheses. -/
theorem character_canonicalAlgebra_of_covers
    (F : C ⥤ ModuleCat B) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (G : D ⥤ ModuleCat BD) [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
    (T : D ⥤ C) [T.Additive] [T.Linear k] (R : C ⥤ D) (adj : T ⊣ R)
    (S P Pd : ι → C) (E U : ι × ι → D)
    [∀ j, ExactPairing (P j) (Pd j)]
    (π : ∀ i, P i ⟶ S i) (ρ : ∀ p, E p ⟶ U p)
    [∀ i, IsSimpleModule B (F.obj (S i))] [∀ i, FiniteDimensional k (F.obj (S i))]
    [∀ p, IsSimpleModule BD (G.obj (U p))] [∀ p, FiniteDimensional k (G.obj (U p))]
    [∀ j, IsNoetherian B (F.obj (Pd j))] [∀ j, IsArtinian B (F.obj (Pd j))]
    [IsNoetherian BD (G.obj (R.obj (𝟙_ C)))] [IsArtinian BD (G.obj (R.obj (𝟙_ C)))]
    (hπ : ∀ i, IsProjectiveCover (F.map (π i)).hom)
    (hρ : ∀ p, IsProjectiveCover (G.map (ρ p)).hom)
    (onPure : ∀ p, T.obj (E p) ≅ P p.1 ⊗ P p.2)
    (realizeC : ∀ i j, CategoryTheory.jordanHolderMultiplicity (Pd j) (S i) =
      TauCeti.jordanHolderMultiplicity B (F.obj (Pd j)) (F.obj (S i)))
    (realizeD : ∀ p, CategoryTheory.jordanHolderMultiplicity (R.obj (𝟙_ C)) (U p) =
      TauCeti.jordanHolderMultiplicity BD (G.obj (R.obj (𝟙_ C))) (G.obj (U p)))
    (χC : AbelianK0 C →+ ℝ) (χD : AbelianK0 D →+ ℝ)
    (basisC : ∀ j, (AbelianK0.of (Pd j) : AbelianK0 C) =
      ∑ i, CategoryTheory.jordanHolderMultiplicity (Pd j) (S i) • AbelianK0.of (S i))
    (basisA : (AbelianK0.of (R.obj (𝟙_ C)) : AbelianK0 D) =
      ∑ p, CategoryTheory.jordanHolderMultiplicity (R.obj (𝟙_ C)) (U p) • AbelianK0.of (U p))
    (exteriorCharacter : ∀ p, χD (AbelianK0.of (U p)) =
      χC (AbelianK0.of (S p.1)) * χC (AbelianK0.of (S p.2)))
    (dualCharacter : ∀ j, χC (AbelianK0.of (Pd j)) = χC (AbelianK0.of (P j))) :
    χD (AbelianK0.of (R.obj (𝟙_ C))) =
      ∑ j, χC (AbelianK0.of (S j)) * χC (AbelianK0.of (P j)) := by
  apply character_canonicalAlgebra χC χD S P Pd U (R.obj (𝟙_ C))
    (fun X i ↦ CategoryTheory.jordanHolderMultiplicity X (S i))
    (fun X p ↦ CategoryTheory.jordanHolderMultiplicity X (U p))
    basisC basisA _ exteriorCharacter dualCharacter
  intro i j
  exact canonicalAlgebra_multiplicity (k := k) F G adj (P i) (S i) (P j) (Pd j)
    (E (i, j)) (U (i, j)) (onPure (i, j)) (π i) (ρ (i, j))
    (hπ i) (hρ (i, j)) (realizeC i j) (realizeD (i, j))

end ActualCovers


end TauCeti.CanonicalAlgebraDimension
