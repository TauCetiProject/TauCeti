/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Limits
public import TauCeti.CategoryTheory.Filtration.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import TauCeti.Algebra.Coalgebra.Comodule.Zero

/-!
# Good filtrations by induced comodules

For the restriction map from the coordinate coalgebra of a group to that of its lower Borel,
take the family of one-dimensional comodules of dominant characters. Their induced comodules
are the modules used in a good filtration. The definition works for any family `V` over the
target of a coalgebra map `f` with flat source over a commutative ring.

## Main results

* `ComoduleCat.GoodFiltration` records the subcomodules of an exhaustive filtration.
* `ComoduleCat.GoodFiltration.ofFiltration` takes the images of a categorical filtration.
* `ComoduleCat.hasOneStepGoodFiltration_iff` characterizes the case where stage one covers
  the ambient comodule.
* `ComoduleCat.nonempty_goodFiltration_iff_of_iso` transports existence along an isomorphism.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §VIII.5.1, p. 294.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace TauCeti.ComoduleCat

universe u v w x y

variable {k : Type u} {C : Type v} {D : Type w} [CommRing k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Flat k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D]
  {Λ : Type y} (f : C →ₗc[k] D) (V : Λ → ComoduleCat.{u, w, x} k D)
  (M : ComoduleCat.{u, v, max v x} k C)

/-- `M` is isomorphic to a direct sum of comodules induced along `f` from members of `V`.
The family may have repetitions and may be empty. -/
def IsSumOfInduced : Prop :=
  ∃ (ι : Type (max v x)) (_ : DecidableEq ι) (weight : ι → Λ),
    let W := fun i ↦ ↥(Comodule.induced f (V (weight i)))
    let _ := Comodule.directSum (R := k) (C := C) W
    Nonempty (M ≅ of k C (⨁ i, W i))

/-- Present a sum induced from `V` by its index type, weights and a comodule isomorphism. -/
theorem isSumOfInduced_iff :
    IsSumOfInduced f V M ↔
      ∃ (ι : Type (max v x)) (_ : DecidableEq ι) (weight : ι → Λ),
        let W := fun i ↦ ↥(Comodule.induced f (V (weight i)))
        let _ := Comodule.directSum (R := k) (C := C) W
        Nonempty (M ≅ of k C (⨁ i, W i)) :=
  Iff.rfl

/-- A direct sum indexed by weights in `Λ` is a sum induced from `V` along `f`. -/
theorem isSumOfInduced_directSum {ι : Type (max v x)} [dec : DecidableEq ι] (weight : ι → Λ) :
    let W := fun i ↦ ↥(Comodule.induced f (V (weight i)))
    let _ := Comodule.directSum (R := k) (C := C) W
    IsSumOfInduced f V (of k C (⨁ i, W i)) :=
  ⟨ι, dec, weight, ⟨Iso.refl _⟩⟩

/-- A single comodule induced from `V` is the sum over a singleton. -/
theorem isSumOfInduced_induced (a : Λ) :
    IsSumOfInduced f V (of k C (Comodule.induced f (V a))) := by
  let W := fun _ : PUnit.{(max v x) + 1} ↦ ↥(Comodule.induced f (V a))
  let _ := Comodule.directSum (R := k) (C := C) W
  let e := (DirectSum.lid k ↥(Comodule.induced f (V a)) PUnit.{(max v x) + 1}).symm
  have he : e.toLinearMap = (Comodule.directSumLof (R := k) (C := C) W default).toLinearMap := by
    rw [Comodule.directSumLof_toLinearMap]
    exact LinearMap.ext fun m ↦ DirectSum.lid_symm_apply k m
  refine ⟨PUnit.{(max v x) + 1}, inferInstance, fun _ ↦ a, ⟨isoOfLinearEquiv k C e ?_⟩⟩
  rw [he]
  exact (Comodule.directSumLof (R := k) (C := C) W default).map_coact

/-- A zero comodule is the empty sum induced from `V`, even when `Λ` is empty. -/
theorem isSumOfInduced_of_isZero {M : ComoduleCat.{u, v, max v x} k C} (h : IsZero M) :
    IsSumOfInduced f V M := by
  let W := fun i : PEmpty.{(max v x) + 1} ↦ ↥(Comodule.induced f (V (PEmpty.elim i)))
  let _ := Comodule.directSum (R := k) (C := C) W
  exact ⟨PEmpty.{(max v x) + 1}, inferInstance, PEmpty.elim,
    ⟨h.iso (isZero_of_subsingleton k C (of k C (⨁ i, W i)))⟩⟩

/-- An ascending sequence of subcomodules starting at zero and covering `M`, whose successive
quotients are sums induced along `f` from `V`. A categorical filtration presents the stages
by monomorphisms. Its choice does not affect equality of good filtrations. -/
@[ext]
structure GoodFiltration where
  /-- The images in the ambient comodule, ordered by inclusion. -/
  stage : ℕ →o Subcomodule k C M
  /-- The inclusions of an exhaustive filtration have these images, and the cokernels of its
  transition maps are sums induced from `V` along `f`. -/
  presentation : ∃ F : Filtration M ℕ,
    (∀ n (m : M), m ∈ stage n ↔ ∃ z, F.ι.app n z = m) ∧ IsZero (F.obj 0) ∧
    (∀ m : M, ∃ n z, F.ι.app n z = m) ∧
    ∀ n : ℕ, IsSumOfInduced f V (cokernel ((FilteredObject.mk M F).stepMap (homOfLE n.le_succ)))

/-- The comodule `M` has a good filtration relative to `f` and `V` whose first stage covers `M`. -/
def HasOneStepGoodFiltration : Prop :=
  ∃ F : GoodFiltration f V M, F.stage 1 = ⊤

/-- Existence of a one-step filtration amounts to having the whole comodule at stage one. -/
theorem hasOneStepGoodFiltration_iff_exists :
    HasOneStepGoodFiltration f V M ↔ ∃ F : GoodFiltration f V M, F.stage 1 = ⊤ :=
  Iff.rfl

variable {f V M} {N : ComoduleCat.{u, v, max v x} k C}

/-- An isomorphism preserves the property of being a sum induced along `f` from `V`. -/
theorem IsSumOfInduced.of_iso (h : IsSumOfInduced f V M) (e : M ≅ N) :
    IsSumOfInduced f V N := by
  obtain ⟨ι, dec, weight, ⟨i⟩⟩ := h
  exact ⟨ι, dec, weight, ⟨e.symm.trans i⟩⟩

/-- Take the images of a categorical filtration with zero initial object, exhaustive inclusions
and successive quotients induced in direct sums from `V`. -/
noncomputable def GoodFiltration.ofFiltration (F : Filtration M ℕ) (h₀ : IsZero (F.obj 0))
    (he : ∀ m : M, ∃ n z, F.ι.app n z = m)
    (hq : ∀ n : ℕ, IsSumOfInduced f V
      (cokernel ((FilteredObject.mk M F).stepMap (homOfLE n.le_succ)))) :
    GoodFiltration f V M where
  stage := {
    toFun := fun n ↦ Comodule.Hom.range (hom k C (F.ι.app n))
    monotone' := by
      intro i j hij
      apply Comodule.Hom.range_le_iff.mpr
      intro z
      refine Comodule.Hom.mem_range.mpr ⟨F.diagram.map (homOfLE hij) z, ?_⟩
      have hw : F.diagram.map (homOfLE hij) ≫ F.ι.app j = F.ι.app i :=
        (F.ι.naturality (homOfLE hij)).trans (Category.comp_id _)
      exact (comp_apply k C (F.diagram.map (homOfLE hij)) (F.ι.app j) z).symm.trans
        (congrArg (fun g : F.obj i ⟶ M ↦ g z) hw) }
  presentation := ⟨F, fun _ _ ↦ Comodule.Hom.mem_range, h₀, he, hq⟩

/-- Membership in a stage of the image filtration means having a preimage at that stage. -/
@[simp]
theorem GoodFiltration.mem_ofFiltration (F : Filtration M ℕ) (h₀ he hq) (n : ℕ) (m : M) :
    m ∈ (GoodFiltration.ofFiltration (f := f) (V := V) F h₀ he hq).stage n ↔
      ∃ z, F.ι.app n z = m :=
  Comodule.Hom.mem_range

/-- The zeroth subcomodule is zero. -/
@[simp]
theorem GoodFiltration.initial (G : GoodFiltration f V M) : G.stage 0 = ⊥ := by
  obtain ⟨F, hs, h₀, -⟩ := G.presentation
  apply bot_unique
  intro m hm
  obtain ⟨z, rfl⟩ := (hs 0 m).mp hm
  rw [Subcomodule.mem_bot, h₀.eq_of_src (F.ι.app 0) 0, zero_apply]

/-- Every element of `M` belongs to some stage. -/
theorem GoodFiltration.exhaustive (G : GoodFiltration f V M) (m : M) :
    ∃ n, m ∈ G.stage n := by
  obtain ⟨F, hs, _, he, _⟩ := G.presentation
  obtain ⟨n, z, hz⟩ := he m
  exact ⟨n, (hs n m).mpr ⟨z, hz⟩⟩

/-- A sum induced from `V` admits the filtration with zero initial stage and all subsequent
stages equal to the ambient comodule. -/
theorem IsSumOfInduced.hasOneStepGoodFiltration (h : IsSumOfInduced f V M) :
    HasOneStepGoodFiltration f V M := by
  let Z : ComoduleCat.{u, v, max v x} k C := zero k C
  let _ : Mono (0 : Z ⟶ M) := (isZero_zero k C).mono _
  let A : ℕ → MonoOver M := fun n ↦
    Nat.casesOn n (MonoOver.mk (0 : Z ⟶ M)) (fun _ ↦ MonoOver.mk (𝟙 M))
  -- At each successor the structure map is the identity of M.
  let t : ∀ n, A n ⟶ A (n + 1) := fun n ↦ MonoOver.homMk (A n).arrow (Category.comp_id _)
  let F : Filtration M ℕ := ⟨Functor.ofSequence t⟩
  have hs : Function.Surjective (F.ι.app 1) := fun m ↦ ⟨m, id_apply k C M m⟩
  have he : ∀ m : M, ∃ n z, F.ι.app n z = m := fun m ↦ ⟨1, hs m⟩
  have hq (n : ℕ) : IsSumOfInduced f V
      (cokernel ((FilteredObject.mk M F).stepMap (homOfLE n.le_succ))) := by
    have hm : (FilteredObject.mk M F).stepMap (homOfLE n.le_succ) = (A n).arrow := by
      unfold F
      rw [FilteredObject.stepMap_mk, Functor.ofSequence_map_homOfLE_succ]
      -- The target arrow at a successor is the identity of M.
      exact (Category.comp_id (t n).hom.left).symm.trans (MonoOver.w (t n))
    refine IsSumOfInduced.of_iso ?_ (cokernelIsoOfEq hm).symm
    cases n with
    | zero => exact h.of_iso cokernelZeroIsoTarget.symm
    | succ n => exact isSumOfInduced_of_isZero f V (isZero_cokernel_of_epi (𝟙 M))
  have h₀ : IsZero (F.obj 0) := isZero_zero k C
  refine ⟨GoodFiltration.ofFiltration F h₀ he hq, top_unique ?_⟩
  intro m _
  exact (GoodFiltration.mem_ofFiltration F h₀ he hq 1 m).mpr (hs m)

/-- A comodule has a one-step good filtration precisely when it is a direct sum of comodules
induced along `f` from members of `V`. -/
theorem hasOneStepGoodFiltration_iff :
    HasOneStepGoodFiltration f V M ↔ IsSumOfInduced f V M := by
  refine ⟨?_, IsSumOfInduced.hasOneStepGoodFiltration⟩
  rintro ⟨G, hG⟩
  obtain ⟨F, hs, h₀, _, hq⟩ := G.presentation
  have h : Function.Surjective (F.ι.app 1) := fun m ↦
    (hs 1 m).mp (by rw [hG]; exact Subcomodule.mem_top m)
  let _ := ConcreteCategory.epi_of_surjective (F.ι.app 1) h
  let _ := isIso_of_mono_of_epi (F.ι.app 1)
  have hz : (FilteredObject.mk M F).stepMap (homOfLE (Nat.le_succ 0)) = 0 :=
    h₀.eq_of_src _ _
  exact (hq 0).of_iso (cokernelIsoOfEq hz ≪≫ cokernelZeroIsoTarget ≪≫ asIso (F.ι.app 1))

/-- A sum induced along `f` from `V` admits a good filtration. -/
theorem IsSumOfInduced.nonempty_goodFiltration (h : IsSumOfInduced f V M) :
    Nonempty (GoodFiltration f V M) := by
  obtain ⟨G, _⟩ := h.hasOneStepGoodFiltration
  exact ⟨G⟩

/-- Existence of a good filtration relative to `f` and `V` is invariant under isomorphism. -/
theorem nonempty_goodFiltration_iff_of_iso (e : M ≅ N) :
    Nonempty (GoodFiltration f V M) ↔ Nonempty (GoodFiltration f V N) := by
  have transport {A B : ComoduleCat.{u, v, max v x} k C} (i : A ≅ B) (G : GoodFiltration f V A) :
      Nonempty (GoodFiltration f V B) := by
    obtain ⟨F, _, h₀, he, hq⟩ := G.presentation
    refine ⟨GoodFiltration.ofFiltration ⟨F.toMonoOver ⋙ MonoOver.map i.hom⟩ h₀ ?_ ?_⟩
    · intro m
      obtain ⟨n, z, hz⟩ := he (i.inv m)
      refine ⟨n, z, ?_⟩
      calc
        _ = (F.ι.app n ≫ i.hom) z :=
          congrArg (fun g : F.obj n ⟶ B ↦ g z) (F.ι_app_map i.hom n)
        _ = i.hom (F.ι.app n z) := comp_apply k C (F.ι.app n) i.hom z
        _ = i.hom (i.inv m) := congrArg i.hom hz
        _ = (i.inv ≫ i.hom) m := (comp_apply k C i.inv i.hom m).symm
        _ = m := by rw [i.inv_hom_id, id_apply]
    · intro n
      rw [FilteredObject.stepMap_map]
      exact hq n
  exact ⟨fun ⟨G⟩ ↦ transport e G, fun ⟨G⟩ ↦ transport e.symm G⟩

end TauCeti.ComoduleCat
