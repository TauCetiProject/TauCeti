/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Limits
import TauCeti.Algebra.Coalgebra.Comodule.Zero

/-!
# Good filtrations by induced comodules

For the restriction map from the coordinate coalgebra of a group to that of its lower Borel,
take the family of one-dimensional comodules of dominant characters. Their induced comodules
are the modules used in a good filtration.
Over a commutative ring with flat source coalgebra, the construction works for any family
of comodules over the target coalgebra.
We present each stage by an injective map into the ambient comodule.

## Main results

* `ComoduleCat.GoodFiltration` records the stages, their inclusions and the successive quotients.
* `ComoduleCat.hasOneStepGoodFiltration_iff` characterizes the case where stage one is exhaustive.
* `ComoduleCat.hasGoodFiltration_iff_of_iso` transports existence along a comodule isomorphism.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §VIII.5.1, p. 294.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace TauCeti.ComoduleCat

universe u v

variable {k C D : Type u} [CommRing k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Flat k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D]
  {Λ : Type v} (f : C →ₗc[k] D) (V : Λ → ComoduleCat k D)

/-- A direct sum of induced comodules, with repetitions and the empty sum allowed. -/
def IsSumOfInduced (M : ComoduleCat k C) : Prop :=
  ∃ (ι : Type u) (_ : DecidableEq ι) (weight : ι → Λ),
    let W := fun i ↦ ↥(Comodule.induced f (V (weight i)))
    let _ := Comodule.directSum (R := k) (C := C) W
    Nonempty (M ≅ of k C (⨁ i, W i))

/-- An exhaustive ascending filtration from zero, with each successive quotient a direct
sum of induced comodules. The transition maps exhibit the inclusions of the stages. -/
structure GoodFiltration (M : ComoduleCat k C) where
  /-- The stages of the filtration. -/
  stage : ℕ → ComoduleCat k C
  /-- The inclusion of each stage in the ambient comodule. -/
  incl : ∀ n, stage n ⟶ M
  /-- The inclusion of a stage in the next one. -/
  step : ∀ n, stage n ⟶ stage (n + 1)
  /-- The initial stage is zero. -/
  initial : IsZero (stage 0)
  /-- The stages embed in the ambient comodule. -/
  injective : ∀ n, Function.Injective (incl n)
  /-- The inclusions commute with the transition maps. -/
  comm : ∀ n, step n ≫ incl (n + 1) = incl n
  /-- Each vector belongs to a stage. -/
  exhaustive : ∀ x : M, ∃ n y, incl n y = x
  /-- The quotient of each stage by its predecessor is a direct sum of induced comodules. -/
  quotient : ∀ n, IsSumOfInduced f V (cokernel (step n))

variable {f V} {M N : ComoduleCat k C}

/-- Being a direct sum of induced comodules is invariant under isomorphism. -/
theorem IsSumOfInduced.of_iso (h : IsSumOfInduced f V M) (e : M ≅ N) :
    IsSumOfInduced f V N := by
  obtain ⟨ι, dec, weight, ⟨i⟩⟩ := h
  exact ⟨ι, dec, weight, ⟨e.symm.trans i⟩⟩

/-- A good filtration is one-step if its first stage already covers the ambient comodule. -/
def HasOneStepGoodFiltration (f : C →ₗc[k] D) (V : Λ → ComoduleCat k D)
    (M : ComoduleCat k C) : Prop :=
  ∃ F : GoodFiltration f V M, Function.Surjective (F.incl 1)

/-- A comodule has a one-step good filtration precisely when it is itself a direct sum
of induced comodules. -/
theorem hasOneStepGoodFiltration_iff :
    HasOneStepGoodFiltration f V M ↔ IsSumOfInduced f V M := by
  constructor
  · rintro ⟨F, h⟩
    have hz : F.step 0 = 0 := F.initial.eq_of_src _ _
    let i := F.incl 1
    let e := isoOfLinearEquiv k C (M := F.stage 1) (N := M)
      (LinearEquiv.ofBijective i.toLinearMap ⟨F.injective 1, h⟩) i.map_coact
    have q : cokernel (F.step 0) ≅ F.stage 1 := by
      rw [hz]
      exact cokernelZeroIsoTarget
    exact (F.quotient 0).of_iso (q.trans e)
  · intro h
    let stage : ℕ → ComoduleCat k C := fun n ↦ Nat.casesOn n (zero k C) (fun _ ↦ M)
    let incl : ∀ n, stage n ⟶ M := fun n ↦
      Nat.casesOn (motive := fun n ↦ stage n ⟶ M) n 0 (fun _ ↦ 𝟙 M)
    let F : GoodFiltration f V M :=
      { stage := stage
        incl := incl
        step := incl
        initial := isZero_zero k C
        injective := by
          rintro (_ | n)
          · let _ := subsingleton_zero k C
            exact fun _ _ _ ↦ Subsingleton.elim _ _
          · exact Function.injective_id
        comm := fun n ↦ Category.comp_id _
        exhaustive := fun x ↦ ⟨1, x, rfl⟩
        quotient := by
          rintro (_ | n)
          · exact h.of_iso cokernelZeroIsoTarget.symm
          · let W := fun i : PEmpty.{u + 1} ↦ ↥(Comodule.induced f (V (PEmpty.elim i)))
            let _ := Comodule.directSum (R := k) (C := C) W
            have hz : IsZero (cokernel (𝟙 M)) := by
              exact IsZero.of_epi_eq_zero (cokernel.π (𝟙 M))
                (by simpa only [Category.id_comp] using cokernel.condition (𝟙 M))
            exact ⟨PEmpty.{u + 1}, inferInstance, PEmpty.elim,
              ⟨hz.iso (isZero_of_subsingleton k C (of k C (⨁ i, W i)))⟩⟩ }
    exact ⟨F, Function.surjective_id⟩

/-- Existence of a good filtration is invariant under comodule isomorphism. -/
theorem hasGoodFiltration_iff_of_iso (e : M ≅ N) :
    Nonempty (GoodFiltration f V M) ↔ Nonempty (GoodFiltration f V N) := by
  have transport {A B : ComoduleCat k C} (i : A ≅ B) (F : GoodFiltration f V A) :
      Nonempty (GoodFiltration f V B) := by
    refine ⟨{ F with
      incl := fun n ↦ F.incl n ≫ i.hom
      injective := fun n ↦ ?_
      comm := fun n ↦ ?_
      exhaustive := fun x ↦ ?_ }⟩
    · exact (isoToLinearEquiv k C i).injective.comp (F.injective n)
    · rw [← Category.assoc, F.comm]
    · obtain ⟨n, y, hy⟩ := F.exhaustive (i.inv x)
      exact ⟨n, y, by rw [comp_apply, hy]; exact (isoToLinearEquiv k C i).apply_symm_apply x⟩
  exact ⟨fun ⟨F⟩ ↦ transport e F, fun ⟨F⟩ ↦ transport e.symm F⟩

end TauCeti.ComoduleCat
