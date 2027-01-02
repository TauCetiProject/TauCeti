/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import TauCeti.Algebra.Homology.Single.Cokernel

/-!
# Comparison maps and homotopy uniqueness for augmented exact complexes

A map from a degreewise projective chain complex to an object lifts through any exact,
epimorphically augmented chain complex resolving that object. Only the target must be exact:
this allows, for example, comparison of a Koszul complex with a resolution of its quotient
without requiring the sequence defining the Koszul complex to be regular.

`ChainComplex.liftToAugmented` constructs the comparison from a degree-zero map annihilating
the first differential. `ChainComplex.liftToAugmented_comp` expresses the compatibility as an
equality of chain maps to the single complex. The construction adapts Mathlib's
`CategoryTheory.ProjectiveResolution.lift` by Markus Himmel, Kim Morrison, Jakob von Raumer
and Joël Riou, reusing its inductive chain-map constructor and exact lifting from projectives.

`ChainComplex.homotopyOfCompAugmentationEq` shows that maps agreeing after augmentation are
homotopic, without requiring the augmentation to be epimorphic. The target terms need not be
projective. In particular, this applies to the restriction of a projective resolution along
an arbitrary group homomorphism, even when restriction fails to preserve projective objects.
The homotopy construction follows Kim Morrison and Joël Riou's
`CategoryTheory.ProjectiveResolution.liftHomotopyZero` in Mathlib, using only the exactness
assumptions on its target. The induction is Mathlib's `Homotopy.mkInductive`.

For a resolution given as a quasi-isomorphism `π : K ⟶ Z[0]`, with no hypothesis on the terms of
`K`, `CategoryTheory.ProjectiveResolution.liftOfQuasiIso` lifts a morphism `Y ⟶ Z` to a map from a
projective resolution of `Y` to `K`, unique up to homotopy by
`CategoryTheory.ProjectiveResolution.homotopyOfQuasiIso`. Hence, after an additive functor is
applied, all such lifts induce the same map on homology
(`CategoryTheory.ProjectiveResolution.homologyMap_map_eq_of_comp_eq`).

## References

* The Stacks Project, Lemma 10.71.4 (00LS), comparison with an exact complex.
* C. A. Weibel, *An Introduction to Homological Algebra*, Section 2.2,
  the comparison theorem for resolutions.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C] {P Q : ChainComplex C ℕ}
  [∀ n, Projective (P.X n)] {Z : C} (ε : Q.X 0 ⟶ Z)
  (w : Q.d 1 0 ≫ ε = 0) (h₀ : (ShortComplex.mk _ _ w).Exact)
  (hQ : ∀ n, (ShortComplex.mk _ _ (Q.d_comp_d (n + 2) (n + 1) n)).Exact)

section

variable (P) [Epi ε] (f : P.X 0 ⟶ Z) (hf : P.d 1 0 ≫ f = 0)

/-- Lift a map annihilating the first differential of a degreewise projective complex through
an exact epimorphic augmentation. The source need not be exact and the target terms need not
be projective. -/
@[stacks 00LS "(1), for projective objects in an abelian category"]
def liftToAugmented : P ⟶ Q := by
  let f₀ := Projective.factorThru f ε
  have hf₀ : f₀ ≫ ε = f := Projective.factorThru_comp f ε
  let f₁ := h₀.liftFromProjective (P.d 1 0 ≫ f₀) (by simp [hf₀, hf])
  have hf₁ : f₁ ≫ Q.d 1 0 = P.d 1 0 ≫ f₀ := h₀.liftFromProjective_comp _ _
  refine ChainComplex.mkHom P Q f₀ f₁ hf₁ ?_
  intro n ⟨g, g', hg⟩
  have hz : (P.d (n + 2) (n + 1) ≫ g') ≫ Q.d (n + 1) n = 0 := by
    rw [Category.assoc, hg, ← Category.assoc, P.d_comp_d, zero_comp]
  exact ⟨(hQ n).liftFromProjective _ hz, (hQ n).liftFromProjective_comp _ _⟩

/-- The comparison map lifts the prescribed degree-zero map through the augmentation. -/
@[reassoc (attr := simp)]
theorem liftToAugmented_f_zero_comp :
    (liftToAugmented P ε w h₀ hQ f hf).f 0 ≫ ε = f := by
  simp only [liftToAugmented, mkHom_f_0, Projective.factorThru_comp]

/-- The comparison map preserves the augmentation, as an equality of chain maps. -/
@[reassoc (attr := simp)]
theorem liftToAugmented_comp :
    liftToAugmented P ε w h₀ hQ f hf ≫ (toSingle₀Equiv Q Z).symm ⟨ε, w⟩ =
      (toSingle₀Equiv P Z).symm ⟨f, hf⟩ := by
  ext
  simp

end

/-- A map from a degreewise projective chain complex to an augmented exact complex that
vanishes after augmentation is null-homotopic. No projectivity of the target, exactness of
the source, or surjectivity of the augmentation is required. -/
def nullHomotopyOfCompAugmentationEqZero (f : P ⟶ Q) (hf : f.f 0 ≫ ε = 0) :
    Homotopy f 0 := by
  let s₀ := h₀.liftFromProjective (f.f 0) hf
  have hs₀ : s₀ ≫ Q.d 1 0 = f.f 0 := h₀.liftFromProjective_comp _ _
  have hz : (f.f 1 - P.d 1 0 ≫ s₀) ≫ Q.d 1 0 = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs₀, f.comm, sub_self]
  let s₁ := (hQ 0).liftFromProjective (f.f 1 - P.d 1 0 ≫ s₀) hz
  have hs₁ : s₁ ≫ Q.d 2 1 = f.f 1 - P.d 1 0 ≫ s₀ :=
    (hQ 0).liftFromProjective_comp _ _
  refine Homotopy.mkInductive f s₀ hs₀.symm s₁ (by rw [hs₁]; abel) ?_
  intro n ⟨s, s', hs⟩
  have hz' : (f.f (n + 2) - P.d (n + 2) (n + 1) ≫ s') ≫
      Q.d (n + 2) (n + 1) = 0 := by
    rw [Preadditive.sub_comp, f.comm, hs, Preadditive.comp_add,
      ← Category.assoc, P.d_comp_d, zero_comp, zero_add, Category.assoc, sub_self]
  exact ⟨(hQ (n + 1)).liftFromProjective _ hz', by
    rw [(hQ (n + 1)).liftFromProjective_comp]
    abel⟩

/-- Two maps from a degreewise projective complex into an augmented exact complex are
homotopic if they agree after augmentation. The target need not be degreewise projective. -/
def homotopyOfCompAugmentationEq (f g : P ⟶ Q) (hfg : f.f 0 ≫ ε = g.f 0 ≫ ε) :
    Homotopy f g :=
  Homotopy.equivSubZero.symm <|
    nullHomotopyOfCompAugmentationEqZero ε w h₀ hQ (f - g) (by
      simp only [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, hfg, sub_self])

end ChainComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type*} [Category* C] [Abelian C] {Z : C}

/-- An augmented degreewise projective complex admits an augmentation-preserving map into
any projective resolution. No exactness assumption is made on the source complex. -/
def liftFromComplex (Q : ProjectiveResolution Z) (P : ChainComplex C ℕ)
    [∀ n, Projective (P.X n)] (f : P ⟶ (ChainComplex.single₀ C).obj Z) : P ⟶ Q.complex :=
  P.liftToAugmented (Q.π.f 0) Q.complex_d_comp_π_f_zero Q.exact₀ Q.exact_succ
    (f.f 0) (by
      simpa only [HomologicalComplex.single_obj_d, comp_zero] using (f.comm 1 0).symm)

/-- The degree-zero comparison lifts the prescribed augmentation through the resolution. -/
@[reassoc (attr := simp)]
theorem liftFromComplex_f_zero_comp (Q : ProjectiveResolution Z) (P : ChainComplex C ℕ)
    [∀ n, Projective (P.X n)] (f : P ⟶ (ChainComplex.single₀ C).obj Z) :
    (Q.liftFromComplex P f).f 0 ≫ Q.π.f 0 = f.f 0 := by
  exact ChainComplex.liftToAugmented_f_zero_comp _ _ _ _ _ _ _

/-- The comparison from an augmented projective complex lies over its given augmentation. -/
@[reassoc (attr := simp)]
theorem liftFromComplex_comp (Q : ProjectiveResolution Z) (P : ChainComplex C ℕ)
    [∀ n, Projective (P.X n)] (f : P ⟶ (ChainComplex.single₀ C).obj Z) :
    Q.liftFromComplex P f ≫ Q.π = f := by
  ext
  exact Q.liftFromComplex_f_zero_comp P f

section OfQuasiIso

variable {Y : C} {K : ChainComplex C ℕ} (f : Y ⟶ Z) (P : ProjectiveResolution Y)
  (π : K ⟶ (ChainComplex.single₀ C).obj Z) [QuasiIso π]

/-- **Lifting from a projective resolution.** A morphism `f : Y ⟶ Z` lifts to a morphism of
complexes from a projective resolution of `Y` to any resolution `π : K ⟶ Z[0]` of `Z`
(`CategoryTheory.ProjectiveResolution.liftOfQuasiIso_comp`). The terms of `K` need not be
projective. This is dual to `CategoryTheory.InjectiveResolution.descOfQuasiIso`. -/
def liftOfQuasiIso : P.complex ⟶ K :=
  P.complex.liftToAugmented (π.f 0) _ (ChainComplex.exact_f_zero_of_quasiIsoAt π)
    (fun n ↦ ChainComplex.exact_succ_of_quasiIsoAt π n)
    (P.π.f 0 ≫ ((ChainComplex.single₀ C).map f).f 0)
    (by rw [← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp])

/-- The lift `liftOfQuasiIso f P π` is compatible with `f` and the two augmentations. -/
@[reassoc (attr := simp)]
theorem liftOfQuasiIso_comp :
    liftOfQuasiIso f P π ≫ π = P.π ≫ (ChainComplex.single₀ C).map f := by
  ext
  exact ChainComplex.liftToAugmented_f_zero_comp _ _ _ _ _ _ _

variable {P} in
/-- **Lifts from a projective resolution are unique up to homotopy.** Two morphisms from a
projective resolution to a resolution `π : K ⟶ Z[0]` which agree after composition with `π` are
homotopic. -/
def homotopyOfQuasiIso (g h : P.complex ⟶ K) (hgh : g ≫ π = h ≫ π) : Homotopy g h :=
  ChainComplex.homotopyOfCompAugmentationEq (π.f 0) _
    (ChainComplex.exact_f_zero_of_quasiIsoAt π)
    (fun n ↦ ChainComplex.exact_succ_of_quasiIsoAt π n) g h congr($(hgh).f 0)

variable {P} in
/-- An additive functor `F` sends two morphisms from a projective resolution to a resolution
`π : K ⟶ Z[0]` which agree after composition with `π` to morphisms equal on homology. -/
theorem homologyMap_map_eq_of_comp_eq {D : Type*} [Category* D] [Preadditive D]
    [CategoryWithHomology D] (F : C ⥤ D) [F.Additive] {g h : P.complex ⟶ K}
    (hgh : g ≫ π = h ≫ π) (n : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map g) n =
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map h) n :=
  (F.mapHomotopy (homotopyOfQuasiIso π g h hgh)).homologyMap_eq n

end OfQuasiIso

end CategoryTheory.ProjectiveResolution
