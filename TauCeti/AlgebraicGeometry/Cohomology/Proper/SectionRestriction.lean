/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Ample
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.FlatHigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Fiber.Vanishing
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Uniform section restriction on a proper flat family of closed subschemes

For a proper scheme over a Noetherian affine base with an ample invertible sheaf,
restriction of sufficiently high powers to a flat closed subscheme gives a finite
projective section quotient. The degree works after arbitrary affine base change,
without assuming a constant rank.

The affine restriction criterion is in `Cohomology.BaseChange.Canonical`.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X D : Scheme.{u}} (i : D ⟶ X) (p : X ⟶ Spec (.of R))

/-- Global sections of `M` restrict surjectively onto the finite projective sections of
`i^*M`. The degree-zero comparison for the closed family is bijective, and restriction
remains surjective in compatible ambient families after any affine base change. -/
public structure HasFiniteProjectiveSectionQuotient (M : X.Modules) : Prop where
  /-- The surjective linear restriction of global sections. -/
  surjective_pullbackGlobalSectionsBaseLinear :
    letI : X.Over (Spec (.of R)) := ⟨p⟩
    letI : D.Over (Spec (.of R)) := ⟨i ≫ p⟩
    letI : i.IsOver (Spec (.of R)) := ⟨rfl⟩
    Function.Surjective (i.pullbackGlobalSectionsBaseLinear R M)
  /-- The target of restriction is finite projective. -/
  finite_and_projective :
    letI : D.Over (Spec (.of R)) := ⟨i ≫ p⟩
    let N := (Scheme.Modules.pullback i).obj M
    Module.Finite R Γ(N, ⊤) ∧ Module.Projective R Γ(N, ⊤)
  /-- Degree-zero cohomology on the closed family commutes with arbitrary affine base change. -/
  bijective_cohomologyBaseChange (A : Type u) [CommRing A] [Algebra R A]
      (V : Scheme.{u}) [V.Over (Spec (.of A))] {w : V ⟶ D}
      (H : IsPullback w (V ↘ Spec (.of A)) (i ≫ p) (Spec.algebraMap R A)) :
    letI : D.Over (Spec (.of R)) := ⟨i ≫ p⟩
    Function.Bijective (cohomologyBaseChange H.toCommSq ((Scheme.Modules.pullback i).obj M) 0)

variable {i p} in
/-- The surjective quotient and degree-zero comparison imply surjectivity on all compatible
affine tests, without an extra field in the quotient. -/
public theorem HasFiniteProjectiveSectionQuotient.surjectiveOnSectionsAfterAffineBaseChange
    {M : X.Modules} (h : HasFiniteProjectiveSectionQuotient i p M) :
    SurjectiveOnSectionsAfterAffineBaseChange i p M := by
  let : X.Over (Spec (.of R)) := ⟨p⟩
  let : D.Over (Spec (.of R)) := ⟨i ≫ p⟩
  let : i.IsOver (Spec (.of R)) := ⟨rfl⟩
  apply surjectiveOnSectionsAfterAffineBaseChange_of_surjective_cohomologyBaseChange_zero i p M
  · intro t
    obtain ⟨s, hs⟩ := h.surjective_pullbackGlobalSectionsBaseLinear t
    exact ⟨s, (i.pullbackGlobalSectionsBaseLinear_apply R M s).symm.trans hs⟩
  · intro A _ _ V _ w H
    exact (h.bijective_cohomologyBaseChange A V H).surjective

/-- Let `X` be proper over a Noetherian ring, `D` a closed subscheme flat over the base, and `L`
ample on `X`. For all sufficiently large `n`, restriction of sections of `L^⊗n` is surjective,
the target is finite projective and commutes with arbitrary affine base change, and restriction
remains surjective after that base change. -/
public theorem eventually_hasFiniteProjectiveSectionQuotient [IsNoetherianRing R]
    [IsClosedImmersion i] [IsProper p] [Flat (i ≫ p)] (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) :
    ∀ᶠ n in Filter.atTop, HasFiniteProjectiveSectionQuotient i p (L.objTensorPow n).obj := by
  let : X.Over (Spec (.of R)) := ⟨p⟩
  let : D.Over (Spec (.of R)) := ⟨i ≫ p⟩
  have : IsProper (D ↘ Spec (.of R)) := inferInstanceAs (IsProper (i ≫ p))
  have : Flat (D ↘ Spec (.of R)) := inferInstanceAs (Flat (i ≫ p))
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  have : D.IsSeparated := Scheme.IsSeparated.of_isSeparated (i ≫ p)
  let T := (InvertibleSheaf.pullback i).obj L
  have hT : (LineBundleClass.mk T).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hL.pullback i
  filter_upwards [hL.eventually_surjective_pullbackSections p i,
    T.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hT (i ≫ p)
      (𝟙_ D.Modules)] with n hs hv
  let B := (InvertibleSheaf.pullback i).obj (L.objTensorPow n)
  have hs' := hs _ (LineBundleClass.mk_objTensorPow L n)
  have vanish (j : ℕ) (hj : 0 < j) : Subsingleton (Cohomology B.obj j) :=
    (AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
      ((Scheme.Modules.pullback i).mapTensorPowIso L.obj n ≪≫ (λ_ _).symm) j).mpr (hv j hj)
  have hflat (x : D) := B.obj.flat_stalk_over_base R x
  obtain ⟨_, hfin, hproj, hbc⟩ :=
    finite_and_projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber B.obj hflat
      (fun I _ ↦ subsingleton_cohomology_pullback_of_forall_subsingleton_cohomology
        (R' := I.ResidueField)
        (IsPullback.of_hasPullback (D ↘ Spec (.of R)) (Spec.algebraMap R I.ResidueField))
        B.obj hflat 1 (fun j hj ↦ vanish j hj))
  let E := cohomologyZeroBaseLinearEquiv R D B.obj
  refine ⟨?_, ⟨Module.Finite.of_surjective E.toLinearMap E.surjective,
    Module.Projective.of_equiv E⟩, hbc⟩
  let : i.IsOver (Spec (.of R)) := ⟨rfl⟩
  intro t
  obtain ⟨s, hst⟩ := hs' t
  exact ⟨s, (i.pullbackGlobalSectionsBaseLinear_apply R _ s).trans hst⟩

end TauCeti.AlgebraicGeometry
