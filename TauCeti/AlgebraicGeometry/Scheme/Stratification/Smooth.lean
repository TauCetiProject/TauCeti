/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Restrict

/-!
# A finite closed filtration with smooth strata

Starting with a closed subset of a scheme over a perfect field, give it its reduced induced
structure and remove its smooth locus. Repetition gives a decreasing closed filtration.
If the ambient space is Noetherian and the structure morphism is locally of finite type,
the filtration reaches the empty set after finitely many steps. Each difference is the
range of a smooth locally closed subscheme of the ambient scheme.

Each stratum is closed in the complement of the next support. There it is the base change
of the reduced closed subscheme on the current support. This is the open used for localization.

This supplies the finite algebraic filtration used to extend classes across singular supports.
It does not assert that a smooth stratum is pure dimensional.

## References

Adapted from the smooth stratification and closed filtration in
[HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture/tree/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Stratification).
The closed stratum in the localization open generalizes the construction for singular layers
in [SingularClosedFiltration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SingularClosedFiltration.lean#L94-L188).
-/

public noncomputable section

open CategoryTheory Topology TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsLocallyNoetherian X] [LocallyOfFinitePresentation f]


/-- The closed remainder after removing the smooth locus of the reduced induced closed
subscheme on `S`. -/
def reducedNonsmoothRemainder (S : Closeds X) : Closeds X :=
  let I := Scheme.IdealSheafData.vanishingIdeal S
  ⟨I.subschemeι '' ((I.subschemeι ≫ f).smoothLocus : Set I.subscheme)ᶜ,
    I.subschemeι.isClosedEmbedding.isClosedMap _
      (I.subschemeι ≫ f).smoothLocus.isOpen.isClosed_compl⟩

/-- The smooth locus of the reduced induced closed subscheme on `S`. -/
def smoothStratum (S : Closeds X) : Scheme :=
  ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus

/-- The smooth stratum is the native smooth-locus open subscheme of the reduced support. -/
theorem smoothStratum_def (S : Closeds X) :
    f.smoothStratum S =
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus := (rfl)

/-- The smooth stratum as an open subscheme of the reduced support. -/
def smoothStratumToSupport (S : Closeds X) :
    f.smoothStratum S ⟶ (Scheme.IdealSheafData.vanishingIdeal S).subscheme :=
  eqToHom (f.smoothStratum_def S) ≫
    ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus.ι

instance (S : Closeds X) : IsOpenImmersion (f.smoothStratumToSupport S) := by
  unfold smoothStratumToSupport
  infer_instance

/-- The canonical locally closed immersion of a smooth stratum in the ambient scheme. -/
def smoothStratumι (S : Closeds X) : f.smoothStratum S ⟶ X :=
  f.smoothStratumToSupport S ≫ (Scheme.IdealSheafData.vanishingIdeal S).subschemeι

@[reassoc (attr := simp)]
theorem smoothStratumToSupport_comp_subschemeι (S : Closeds X) :
    f.smoothStratumToSupport S ≫ (Scheme.IdealSheafData.vanishingIdeal S).subschemeι =
      f.smoothStratumι S := (rfl)

/-- The closed remainder is the image of the nonsmooth locus of the reduced support. -/
theorem coe_reducedNonsmoothRemainder (S : Closeds X) :
    (f.reducedNonsmoothRemainder S : Set X) =
      (Scheme.IdealSheafData.vanishingIdeal S).subschemeι ''
        (((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus :
          Set (Scheme.IdealSheafData.vanishingIdeal S).subscheme)ᶜ := (rfl)

/-- A point belongs to the remainder exactly when it comes from a nonsmooth point of the
reduced induced closed subscheme. -/
@[simp] theorem mem_reducedNonsmoothRemainder (S : Closeds X) (x : X) :
    x ∈ f.reducedNonsmoothRemainder S ↔
      ∃ y : (Scheme.IdealSheafData.vanishingIdeal S).subscheme,
        y ∉ ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus ∧
          (Scheme.IdealSheafData.vanishingIdeal S).subschemeι y = x := Iff.rfl

/-- The stratum immersion is the smooth-locus inclusion followed by the support immersion. -/
theorem smoothStratumι_def (S : Closeds X) :
    f.smoothStratumι S =
      eqToHom (f.smoothStratum_def S) ≫
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus.ι ≫
        (Scheme.IdealSheafData.vanishingIdeal S).subschemeι := by
  simp only [smoothStratumι, smoothStratumToSupport, Category.assoc]

instance (S : Closeds X) : IsImmersion (f.smoothStratumι S) := by
  rw [smoothStratumι_def]
  infer_instance

instance (S : Closeds X) :
    Smooth (f.smoothStratumι S ≫ f) := by
  rw [smoothStratumι_def, Category.assoc, Category.assoc]
  infer_instance

/-- Removing the smooth locus leaves a closed subset of the original support. -/
theorem reducedNonsmoothRemainder_le (S : Closeds X) : f.reducedNonsmoothRemainder S ≤ S := by
  rintro _ ⟨x, _, rfl⟩
  exact (Scheme.IdealSheafData.range_subschemeι _).le ⟨x, rfl⟩

/-- The smooth stratum is exactly the difference between a support and its remainder. -/
@[simp]
theorem range_smoothStratumι (S : Closeds X) :
    Set.range (f.smoothStratumι S) = (S : Set X) \ (f.reducedNonsmoothRemainder S : Set X) := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have hr : Set.range I.subschemeι = (S : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [coe_reducedNonsmoothRemainder]
  -- The smooth stratum scheme is definitionally the open smooth locus. Its immersion
  -- therefore evaluates as the composition of the open and closed support inclusions.
  change Set.range (I.subschemeι ∘ (I.subschemeι ≫ f).smoothLocus.ι) = _
  rw [Set.range_comp, Scheme.Opens.range_ι, ← hr,
    Set.range_sdiff_image I.subschemeι.isClosedEmbedding.injective, compl_compl]

/-- The ambient complement of the nonsmooth remainder pulls back to the smooth locus
of the reduced support. -/
@[simp] theorem preimage_compl_reducedNonsmoothRemainder (S : Closeds X) :
    (Scheme.IdealSheafData.vanishingIdeal S).subschemeι ⁻¹ᵁ
      (f.reducedNonsmoothRemainder S).compl =
    ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus := by
  let i := (Scheme.IdealSheafData.vanishingIdeal S).subschemeι
  apply Opens.ext
  -- The open preimage and the closed complement coerce to the corresponding set operations.
  change i ⁻¹' (i '' ((i ≫ f).smoothLocus : Set _)ᶜ)ᶜ = _
  rw [Set.preimage_compl, Set.preimage_image_eq _ i.isClosedEmbedding.injective, compl_compl]

/-- The smooth stratum as a closed subscheme of the ambient complement of the remainder. -/
def smoothStratumClosedι (S : Closeds X) :
    f.smoothStratum S ⟶ (f.reducedNonsmoothRemainder S).compl :=
  (Scheme.IdealSheafData.vanishingIdeal S).subschemeι.resLE _
    (((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus)
    (f.preimage_compl_reducedNonsmoothRemainder S).ge

/-- The stratum inclusion in the ambient scheme factors through the closed immersion. -/
@[reassoc (attr := simp)]
theorem smoothStratumClosedι_comp_ι (S : Closeds X) :
    f.smoothStratumClosedι S ≫ (Scheme.Opens.ι (X := X) (f.reducedNonsmoothRemainder S).compl) =
      f.smoothStratumι S :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The closed stratum is obtained by base change of the reduced support to the
localization open. -/
theorem isPullback_smoothStratumClosedι (S : Closeds X) :
    IsPullback (f.smoothStratumClosedι S)
      (f.smoothStratumToSupport S)
      (Scheme.Opens.ι (X := X) (f.reducedNonsmoothRemainder S).compl)
      (Scheme.IdealSheafData.vanishingIdeal S).subschemeι :=
  Scheme.Hom.isPullback_resLE_of_eq _ _ (f.preimage_compl_reducedNonsmoothRemainder S).symm

instance (S : Closeds X) : IsClosedImmersion (f.smoothStratumClosedι S) :=
  MorphismProperty.of_isPullback (f.isPullback_smoothStratumClosedι S).flip inferInstance

/-- The image in the localization open is the restriction of the original support.
Applied to a filtration step, this identifies the support in the complement of the next step. -/
@[simp] theorem range_smoothStratumClosedι (S : Closeds X) :
    Set.range (f.smoothStratumClosedι S) =
      (Scheme.Opens.ι (X := X) (f.reducedNonsmoothRemainder S).compl) ⁻¹' (S : Set X) := by
  rw [Scheme.Pullback.range_fst_of_isPullback (f.isPullback_smoothStratumClosedι S),
    Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]


/-- The closed filtration obtained by successively removing the smooth reduced stratum. -/
def smoothClosedFiltration (S : Closeds X) (n : ℕ) : Closeds X :=
  (f.reducedNonsmoothRemainder)^[n] S

@[simp] theorem smoothClosedFiltration_zero (S : Closeds X) :
    f.smoothClosedFiltration S 0 = S := (rfl)

@[simp] theorem smoothClosedFiltration_succ' (S : Closeds X) (n : ℕ) :
    f.smoothClosedFiltration S (n + 1) =
      f.reducedNonsmoothRemainder (f.smoothClosedFiltration S n) := (rfl)

/-- Removing the first stage shifts the filtration by one. -/
theorem smoothClosedFiltration_succ (S : Closeds X) (n : ℕ) :
    f.smoothClosedFiltration S (n + 1) =
      f.smoothClosedFiltration (f.reducedNonsmoothRemainder S) n :=
  Function.iterate_succ_apply _ _ _

/-- Successive closed supports form a decreasing filtration. -/
theorem smoothClosedFiltration_antitone (S : Closeds X) :
    Antitone (f.smoothClosedFiltration S) :=
  fun _ _ h ↦ Function.antitone_iterate_of_le_id (f.reducedNonsmoothRemainder_le) h S

/-- The successive layer is the range of the canonical locally closed immersion of a stratum
smooth over `Y`. -/
theorem range_smoothStratumι_smoothClosedFiltration (S : Closeds X) (n : ℕ) :
    Set.range (f.smoothStratumι (f.smoothClosedFiltration S n)) =
      (f.smoothClosedFiltration S n : Set X) \ (f.smoothClosedFiltration S (n + 1) : Set X) :=
  f.range_smoothStratumι _

omit [IsLocallyNoetherian X]

variable {K : Type u} [Field K] (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]

/-- Over a perfect field a nonempty reduced support has a nonempty smooth locus. -/
theorem reducedNonsmoothRemainder_lt [PerfectField K] (S : Closeds X) (hS : S ≠ ⊥) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
    g.reducedNonsmoothRemainder S < S := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have hr : Set.range I.subschemeι = (S : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  refine lt_of_le_of_ne (g.reducedNonsmoothRemainder_le S) ?_
  have : Nonempty I.subscheme := by
    obtain ⟨x, hx⟩ := Closeds.coe_nonempty.mpr hS
    obtain ⟨y, _⟩ := hr.ge hx
    exact ⟨y⟩
  obtain ⟨x, hx⟩ := (I.subschemeι ≫ g).dense_smoothLocus_of_perfectField.nonempty
  intro h
  have hmem : I.subschemeι x ∈ g.reducedNonsmoothRemainder S := by
    rw [h]
    exact hr.le ⟨x, rfl⟩
  obtain ⟨y, hy, he⟩ := hmem
  exact hy (I.subschemeι.isClosedEmbedding.injective he ▸ hx)

/-- The smooth closed filtration is empty after finitely many steps on a Noetherian scheme
locally of finite type over a perfect field. -/
theorem exists_smoothClosedFiltration_eq_bot [PerfectField K] [NoetherianSpace X]
    (S : Closeds X) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
    ∃ n, g.smoothClosedFiltration S n = ⊥ := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  induction S using (wellFounded_lt (α := Closeds X)).induction with
  | h S ih =>
    by_cases hS : S = ⊥
    · exact ⟨0, hS⟩
    · obtain ⟨n, hn⟩ := ih _ (g.reducedNonsmoothRemainder_lt S hS)
      exact ⟨n + 1, (g.smoothClosedFiltration_succ S n).trans hn⟩

end AlgebraicGeometry.Scheme.Hom
