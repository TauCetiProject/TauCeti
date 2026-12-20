/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Order.Iterate
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

/-!
# A finite closed filtration with smooth strata

Starting with a closed subset of a scheme over a perfect field, give it its reduced induced
structure and remove its smooth locus. Repetition gives a decreasing closed filtration.
If the ambient space is Noetherian and the structure morphism is locally of finite type,
the filtration reaches the empty set after finitely many steps. Each difference is the
range of a smooth locally closed subscheme of the ambient scheme.

This supplies the finite algebraic filtration used to extend classes across singular supports.
It does not assert that a smooth stratum is pure dimensional.

## References

Adapted from the smooth stratification and closed filtration in
[HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture/tree/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Stratification).
-/

public noncomputable section

open CategoryTheory Topology TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsLocallyNoetherian X] [LocallyOfFinitePresentation f]


/-- The closed remainder after removing the smooth locus of the reduced induced closed
subscheme on `S`. -/
def reducedSingularRemainder (S : Closeds X) : Closeds X :=
  let I := Scheme.IdealSheafData.vanishingIdeal S
  ⟨I.subschemeι '' ((I.subschemeι ≫ f).smoothLocus : Set I.subscheme)ᶜ,
    I.subschemeι.isClosedEmbedding.isClosedMap _
      (I.subschemeι ≫ f).smoothLocus.isOpen.isClosed_compl⟩

/-- The smooth locus of the reduced induced closed subscheme on `S`. -/
def smoothStratum (S : Closeds X) : Scheme :=
  ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus

/-- The canonical locally closed immersion of a smooth stratum in the ambient scheme. -/
def smoothStratumι (S : Closeds X) : f.smoothStratum S ⟶ X :=
  ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus.ι ≫
    (Scheme.IdealSheafData.vanishingIdeal S).subschemeι

/-- The closed remainder is the image of the nonsmooth locus of the reduced support. -/
theorem coe_reducedSingularRemainder (S : Closeds X) :
    (f.reducedSingularRemainder S : Set X) =
      (Scheme.IdealSheafData.vanishingIdeal S).subschemeι ''
        (((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus :
          Set (Scheme.IdealSheafData.vanishingIdeal S).subscheme)ᶜ := (rfl)

/-- A point belongs to the remainder exactly when it comes from a nonsmooth point of the
reduced induced closed subscheme. -/
@[simp] theorem mem_reducedSingularRemainder (S : Closeds X) (x : X) :
    x ∈ f.reducedSingularRemainder S ↔
      ∃ y : (Scheme.IdealSheafData.vanishingIdeal S).subscheme,
        y ∉ ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus ∧
          (Scheme.IdealSheafData.vanishingIdeal S).subschemeι y = x := Iff.rfl

/-- The smooth stratum is the native smooth-locus open subscheme of the reduced support. -/
theorem smoothStratum_eq (S : Closeds X) :
    f.smoothStratum S =
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus := (rfl)

/-- The stratum immersion is the smooth-locus inclusion followed by the support immersion. -/
theorem smoothStratumι_eq (S : Closeds X) :
    f.smoothStratumι S =
      eqToHom (f.smoothStratum_eq S) ≫
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ f).smoothLocus.ι ≫
        (Scheme.IdealSheafData.vanishingIdeal S).subschemeι := (rfl)

instance (S : Closeds X) : IsImmersion (f.smoothStratumι S) := by
  rw [smoothStratumι_eq]
  infer_instance

instance (S : Closeds X) :
    Smooth (f.smoothStratumι S ≫ f) := by
  rw [smoothStratumι_eq, Category.assoc, Category.assoc]
  infer_instance

/-- Removing the smooth locus leaves a closed subset of the original support. -/
theorem reducedSingularRemainder_le (S : Closeds X) : f.reducedSingularRemainder S ≤ S := by
  rintro _ ⟨x, _, rfl⟩
  exact (Scheme.IdealSheafData.range_subschemeι _).le ⟨x, rfl⟩

/-- The smooth stratum is exactly the difference between a support and its remainder. -/
theorem range_smoothStratumι (S : Closeds X) :
    Set.range (f.smoothStratumι S) = (S : Set X) \ (f.reducedSingularRemainder S : Set X) := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have hr : Set.range I.subschemeι = (S : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [coe_reducedSingularRemainder]
  -- The smooth stratum scheme is definitionally the open smooth locus. Its immersion
  -- therefore evaluates as the composition of the open and closed support inclusions.
  change Set.range (I.subschemeι ∘ (I.subschemeι ≫ f).smoothLocus.ι) = _
  rw [Set.range_comp, Scheme.Opens.range_ι, ← hr,
    Set.range_sdiff_image I.subschemeι.isClosedEmbedding.injective, compl_compl]

/-- The closed filtration obtained by successively removing the smooth reduced stratum. -/
def smoothClosedFiltration (S : Closeds X) (n : ℕ) : Closeds X :=
  (f.reducedSingularRemainder)^[n] S

@[simp] theorem smoothClosedFiltration_zero (S : Closeds X) :
    f.smoothClosedFiltration S 0 = S := (rfl)

@[simp] theorem smoothClosedFiltration_succ (S : Closeds X) (n : ℕ) :
    f.smoothClosedFiltration S (n + 1) =
      f.reducedSingularRemainder (f.smoothClosedFiltration S n) := (rfl)

/-- Removing the first stage shifts the filtration by one. -/
theorem smoothClosedFiltration_succ_start (S : Closeds X) (n : ℕ) :
    f.smoothClosedFiltration S (n + 1) =
      f.smoothClosedFiltration (f.reducedSingularRemainder S) n :=
  Function.iterate_succ_apply _ _ _

/-- Successive closed supports form a decreasing filtration. -/
theorem smoothClosedFiltration_antitone (S : Closeds X) :
    Antitone (f.smoothClosedFiltration S) :=
  fun _ _ h ↦ Function.antitone_iterate_of_le_id (f.reducedSingularRemainder_le) h S

/-- The successive layer is the range of the canonical locally closed immersion of a stratum
smooth over `Y`. -/
theorem smoothClosedFiltration_layer (S : Closeds X) (n : ℕ) :
    Set.range (f.smoothStratumι (f.smoothClosedFiltration S n)) =
      (f.smoothClosedFiltration S n : Set X) \ (f.smoothClosedFiltration S (n + 1) : Set X) :=
  f.range_smoothStratumι _

omit [IsLocallyNoetherian X]

variable {K : Type u} [Field K] (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]

/-- Over a perfect field a nonempty reduced support has a nonempty smooth locus. -/
theorem reducedSingularRemainder_lt [PerfectField K] (S : Closeds X) (hS : S ≠ ⊥) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
    g.reducedSingularRemainder S < S := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have hr : Set.range I.subschemeι = (S : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  refine lt_of_le_of_ne (g.reducedSingularRemainder_le S) ?_
  have : Nonempty I.subscheme := by
    obtain ⟨x, hx⟩ := Closeds.coe_nonempty.mpr hS
    obtain ⟨y, _⟩ := hr.ge hx
    exact ⟨y⟩
  obtain ⟨x, hx⟩ := (I.subschemeι ≫ g).dense_smoothLocus_of_perfectField.nonempty
  intro h
  have hmem : I.subschemeι x ∈ g.reducedSingularRemainder S := by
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
    · obtain ⟨n, hn⟩ := ih _ (g.reducedSingularRemainder_lt S hS)
      exact ⟨n + 1, (g.smoothClosedFiltration_succ_start S n).trans hn⟩

end AlgebraicGeometry.Scheme.Hom
