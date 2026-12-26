/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Filtered colimits of semirings and rings: finite matrices and nonzerodivisors

A finite family of finite matrices over a filtered colimit of semirings lifts to a common
stage. Matrix equalities holding in the colimit hold simultaneously at a later stage.
For commutative rings, a finite matrix of relations likewise lifts to one stage. For commutative
semirings, and hence for commutative rings, compatible nonzerodivisors of the stages have a
nonzerodivisor as their image in the colimit.
A filtered colimit of rings is also a colimit of the underlying semirings
(`CategoryTheory.Limits.IsColimit.mapCoconeSemiRing`), so the semiring statements apply to rings.

The lifting argument uses Mathlib's
`Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT` at `ℵ₀`.
Equality detection uses `Types.FilteredColimit.isColimit_eq_iff'` and
`IsFiltered.wideSpan` to make finitely many entry equalities hold along one arrow.
These arguments are adapted from the closed Tau Ceti PR #55719,
<https://github.com/TauCetiProject/TauCeti/pull/55719>.
-/

public section

universe v u

open CategoryTheory Limits
open scoped nonZeroDivisors

/-- Mapping the entries of a matrix along a transition map of a diagram of semirings and then along
a leg of a cocone is mapping them along the earlier leg. -/
theorem Matrix.map_map_cocone_ι {J : Type*} [Category* J] {F : J ⥤ SemiRingCat.{u}} {c : Cocone F}
    {i j : J} (f : i ⟶ j) {m n : Type*} (M : Matrix m n (F.obj i)) :
    (M.map (F.map f).hom).map (c.ι.app j).hom = M.map (c.ι.app i).hom := by
  rw [Matrix.map_map, ← RingHom.coe_comp, ← SemiRingCat.hom_comp, c.w f]

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ SemiRingCat.{max v u}} {c : Cocone F}

/-- A finite family of finite matrices over a filtered colimit of semirings descends to a common
stage. Row and column index types may be empty. -/
theorem exists_matrix_lift_family (hc : IsColimit c)
    {ν ι κ : Type*} [Finite ν] [Finite ι] [Finite κ] (M : ν → Matrix ι κ c.pt) :
    ∃ (j : J) (N : ν → Matrix ι κ (F.obj j)), ∀ a, (N a).map (c.ι.app j).hom = M a := by
  have := (isCardinalFiltered_aleph0_iff.{0} J).2 (inferInstance : IsFiltered J)
  let : PreservesFilteredColimitsOfSize.{v, v} (forget SemiRingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  let ht := isColimitOfPreserves (forget SemiRingCat) hc
  obtain ⟨j, entries, h⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT Cardinal.aleph0.{0} ht
      ((hasCardinalLT_aleph0_iff (ν × ι × κ)).2 inferInstance)
      (fun p : ν × ι × κ ↦ M p.1 p.2.1 p.2.2)
  refine ⟨j, fun a r s ↦ entries (a, r, s), fun a ↦ Matrix.ext fun r s ↦ ?_⟩
  exact h (a, r, s)

/-- A finite family of matrix equalities that holds in a filtered colimit of semirings
already holds at a common later stage. -/
theorem exists_matrix_map_family_eq (hc : IsColimit c)
    {ν ι κ : Type*} [Finite ν] [Finite ι] [Finite κ] {i : J}
    {M N : ν → Matrix ι κ (F.obj i)}
    (h : ∀ a, (M a).map (c.ι.app i).hom = (N a).map (c.ι.app i).hom) :
    ∃ (j : J) (f : i ⟶ j), ∀ a, (M a).map (F.map f).hom = (N a).map (F.map f).hom := by
  let : PreservesFilteredColimitsOfSize.{v, v} (forget SemiRingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  let ht := isColimitOfPreserves (forget SemiRingCat) hc
  have hentry (p : ν × ι × κ) :=
    (Types.FilteredColimit.isColimit_eq_iff' ht (M p.1 p.2.1 p.2.2) (N p.1 p.2.1 p.2.2)).mp
      (congr_fun (congr_fun (h p.1) p.2.1) p.2.2)
  choose k f hf using hentry
  obtain ⟨j, g, t, ht'⟩ := IsFiltered.wideSpan f
  refine ⟨j, g, fun a ↦ Matrix.ext fun r s ↦ ?_⟩
  simpa [Matrix.map_apply, ← ht' (a, r, s), Functor.map_comp, SemiRingCat.comp_apply] using
    congrArg (F.map (t (a, r, s))) (hf (a, r, s))

/-- A filtered colimit of rings is a colimit of the underlying semirings. -/
noncomputable def mapCoconeSemiRing {F : J ⥤ RingCat.{max v u}} {c : Cocone F}
    (hc : IsColimit c) : IsColimit ((forget₂ RingCat SemiRingCat).mapCocone c) :=
  have : PreservesFilteredColimitsOfSize.{v, v} (forget₂ RingCat.{max v u} SemiRingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  isColimitOfPreserves _ hc

end CategoryTheory.Limits.IsColimit

noncomputable section

namespace TauCeti.CommRingCat

/-- A finite relation matrix over a filtered ring colimit descends to one stage. -/
theorem exists_stage_finite_relation_matrix
    {ι : Type u} [Category.{u} ι] [IsFiltered ι]
    (D : ι ⥤ CommRingCat.{u}) (n m : ℕ)
    (r : (Fin m → (colimit D : CommRingCat.{u})) →ₗ[(colimit D : CommRingCat.{u})]
      (Fin n → (colimit D : CommRingCat.{u}))) :
    ∃ (j : ι) (rᵢ : (Fin m → D.obj j) →ₗ[D.obj j] (Fin n → D.obj j)),
      ∀ (row : Fin n) (col : Fin m),
        (colimit.ι D j).hom (rᵢ (Pi.single col 1) row) = r (Pi.single col 1) row := by
  classical
  have reps (a : Fin n × Fin m) :=
    Concrete.colimit_exists_rep D (r (Pi.single a.2 1) a.1)
  choose j x ha using reps
  obtain ⟨row, hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let f (a : Fin n × Fin m) : j a ⟶ row :=
    (hj (Finset.mem_image_of_mem j (Finset.mem_univ a))).some
  let entry (a : Fin n × Fin m) : D.obj row := D.map (f a) (x a)
  have hb (a : Fin n × Fin m) :
      (colimit.ι D row).hom (entry a) = r (Pi.single a.2 1) a.1 := by
    exact (ConcreteCategory.congr_hom (colimit.w D (f a)) (x a)).trans (ha a)
  refine ⟨row, Matrix.toLin' (Matrix.of
    (fun rowIndex columnIndex ↦ entry (rowIndex, columnIndex))), ?_⟩
  intro rowIndex columnIndex
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  exact hb (rowIndex, columnIndex)

end TauCeti.CommRingCat

namespace TauCeti.CommSemiRingCat

variable {J : Type*} [Category* J] [IsFiltered J] {F : J ⥤ CommSemiRingCat.{u}} {c : Cocone F}
  {π : ∀ j, F.obj j} {ϖ : c.pt}

/-- If nonzerodivisors `π j` of the semirings of a filtered diagram are preserved by the transition
maps, then their common image in the colimit is a nonzerodivisor. The colimit property is only
needed for the underlying sets. -/
theorem mem_nonZeroDivisors_of_isColimit
    (hc : IsColimit ((forget CommSemiRingCat.{u}).mapCocone c))
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ j, π j ∈ (F.obj j)⁰) : ϖ ∈ (c.pt)⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ : ∃ (i : J) (y : F.obj i), c.ι.app i y = x :=
    Types.jointly_surjective_of_isColimit hc x
  have h : c.ι.app i (y * π i) = c.ι.app i 0 := by
    rw [map_mul, hϖ, map_zero]
    exact hx
  obtain ⟨k, a, b, ha⟩ : ∃ (k : J) (a b : i ⟶ k), F.map a (y * π i) = F.map b 0 :=
    (Types.FilteredColimit.isColimit_eq_iff (F ⋙ forget CommSemiRingCat.{u}) hc).mp h
  rw [map_mul, hπ, map_zero] at ha
  have h0 : F.map a y = 0 := (mem_nonZeroDivisors_iff_right.mp (hreg k)) _ ha
  rw [← c.w_apply a y, h0, map_zero]

end TauCeti.CommSemiRingCat

namespace TauCeti.CommRingCat

variable {J : Type*} [Category* J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}}
  [PreservesColimit F (forget CommRingCat.{u})] {c : Cocone F}
  {π : ∀ j, F.obj j} {ϖ : c.pt}

/-- If nonzerodivisors `π j` of the rings of a filtered diagram are preserved by the transition
maps, then their common image in the colimit is a nonzerodivisor. -/
theorem mem_nonZeroDivisors_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ j, π j ∈ (F.obj j)⁰) : ϖ ∈ (c.pt)⁰ :=
  CommSemiRingCat.mem_nonZeroDivisors_of_isColimit
    (F := F ⋙ forget₂ CommRingCat.{u} CommSemiRingCat.{u})
    (c := (forget₂ CommRingCat.{u} CommSemiRingCat.{u}).mapCocone c)
    (isColimitOfPreserves (forget CommRingCat.{u}) hc) hπ hϖ hreg

end TauCeti.CommRingCat
