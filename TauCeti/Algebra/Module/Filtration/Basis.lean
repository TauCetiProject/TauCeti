/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.HodgeNumber
public import TauCeti.Algebra.Module.Filtration.Jump
import TauCeti.Algebra.Module.Filtration.Finrank
import TauCeti.Algebra.Module.Submodule.FilteredIntersection
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# The filtration with prescribed jumps on a basis

Let `b` be a basis of a module and let `w` be a family of integers with the same index type. The
decreasing filtration `b.jumpFiltration w` has as its member at `i` the span of the basis
vectors `b j` with `i ≤ w j`. A vector lies in it exactly when its coordinates at the `j` with
`w j < i` vanish. If the scalar semiring is nontrivial, the vector `b j` has the jump `w j`. If the
basis is finite and the scalars form a division ring, the filtration has type `w`
(`Module.Basis.hasFiltrationType_span`), so its Hodge number is the sum of `w`.

This is the general form of a split filtration of a finite-dimensional space. For the standard basis
of a standard Frobenius block it gives the Hodge filtration of a rank-one filtered isocrystal with
coefficients.

## Main definitions

* `Module.Basis.jumpFiltration b w`: the filtration whose member at `i` is spanned by the `b j`
  with `i ≤ w j`.

## Main results

* `Module.Basis.mem_jumpFiltration_iff`: membership in terms of coordinates.
* `Module.Basis.iSup_jumpFiltration_eq_top`, `Module.Basis.iInf_jumpFiltration_eq_bot`: the
  filtration is exhaustive and separated.
* `Module.Basis.hasFiltrationJump_jumpFiltration`: over a nontrivial semiring, `b j` has the jump
  `w j`.
* `Module.Basis.hodgeNumber_jumpFiltration`: for a finite basis over a division ring, the Hodge
  number of the filtration is the sum of `w`.
* `Module.Basis.jumpFiltration_le_comap_iff`: a semilinear map to a module with a decreasing
  filtration is filtered exactly when it is so on the basis vectors.
* `Module.Basis.sum_le_hodgeNumber`: a lower bound for the Hodge number of a decreasing separated
  filtration, given by a finite basis whose vectors lie in prescribed members.
-/

public section

open Module TauCeti

namespace Module.Basis

section Semiring

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M)
  (w : ι → ℤ)

/-- The decreasing filtration whose member at `i` is spanned by the basis vectors `b j` with
`i ≤ w j`. -/
noncomputable def jumpFiltration (i : ℤ) : Submodule R M :=
  Submodule.span R (b '' {j | i ≤ w j})

/-- The defining formula of the filtration with prescribed jumps on a basis. -/
theorem jumpFiltration_def (i : ℤ) :
    b.jumpFiltration w i = Submodule.span R (b '' {j | i ≤ w j}) := (rfl)

variable {b w} {i : ℤ}

/-- A vector lies in the member at `i` exactly when its coordinates at the indices `j` with
`w j < i` vanish. -/
@[simp]
theorem mem_jumpFiltration_iff {x : M} :
    x ∈ b.jumpFiltration w i ↔ ∀ j, w j < i → b.repr x j = 0 := by
  simp [jumpFiltration_def, b.mem_span_image_iff_repr_eq_zero]

variable (b w) in
/-- The filtration with prescribed jumps on a basis is decreasing. -/
theorem jumpFiltration_antitone : Antitone (b.jumpFiltration w) := fun _ _ hij ↦
  Submodule.span_mono (Set.image_mono fun _ hj ↦ hij.trans hj)

variable (b w) in
/-- The filtration with prescribed jumps on a basis is exhaustive. The basis may be infinite. -/
@[simp]
theorem iSup_jumpFiltration_eq_top : ⨆ i, b.jumpFiltration w i = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_iSup_of_mem (w j) (Submodule.subset_span ⟨j, le_refl (w j), rfl⟩)

variable (b w) in
/-- The filtration with prescribed jumps on a basis is separated. The basis may be infinite. -/
@[simp]
theorem iInf_jumpFiltration_eq_bot : ⨅ i, b.jumpFiltration w i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx ↦ b.ext_elem fun j ↦ by
    simpa using mem_jumpFiltration_iff.1 (Submodule.mem_iInf _ |>.1 hx (w j + 1)) j (Int.lt_succ _)

/-- The basis vector `b j` has the jump `w j`. -/
theorem hasFiltrationJump_jumpFiltration [Nontrivial R] (j : ι) :
    HasFiltrationJump (b.jumpFiltration w) (b j) (w j) where
  mem := Submodule.subset_span ⟨j, le_refl (w j), rfl⟩
  notMem_add_one h := by simpa using mem_jumpFiltration_iff.1 h j (Int.lt_succ _)

/-- The jump of the basis vector `b j` is `w j`. -/
@[simp]
theorem filtrationJump_jumpFiltration [Nontrivial R] (j : ι) :
    filtrationJump (b.jumpFiltration w) (b j) = w j :=
  (hasFiltrationJump_jumpFiltration j).filtrationJump_eq (b.jumpFiltration_antitone w)

/-- A filtration with prescribed jumps on a basis is contained in the pullback of a decreasing
filtration along a semilinear map exactly when the images of the basis vectors lie in the prescribed
members. -/
theorem jumpFiltration_le_comap_iff {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N]
    {τ : R →+* S} {F : ℤ → Submodule S N} (hF : Antitone F) (f : M →ₛₗ[τ] N) :
    (∀ i, b.jumpFiltration w i ≤ (F i).comap f) ↔ ∀ j, f (b j) ∈ F (w j) := by
  refine ⟨fun h j ↦ h _ (Submodule.subset_span ⟨j, le_refl (w j), rfl⟩), fun h i ↦ ?_⟩
  rw [jumpFiltration_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact hF hj (h j)

end Semiring

variable {ι K V : Type*} [Fintype ι] [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The Hodge number of the filtration with prescribed jumps on a basis is the sum of the jumps. -/
@[simp]
theorem hodgeNumber_jumpFiltration (b : Basis ι K V) (w : ι → ℤ) :
    hodgeNumber (b.jumpFiltration w) = ∑ j, w j :=
  have := Module.Finite.of_basis b
  (b.hasFiltrationType_span w).hodgeNumber_eq

/-- If the vectors of a basis `b` lie in the members `Fil (w j)` of a decreasing separated
filtration, then the sum of the integers `w j` is at most the Hodge number. -/
theorem sum_le_hodgeNumber (b : Basis ι K V) {Fil : ℤ → Submodule K V} {w : ι → ℤ}
    (hFil : Antitone Fil) (hbot : ⨅ i, Fil i = ⊥) (hb : ∀ j, b j ∈ Fil (w j)) :
    ∑ j, w j ≤ hodgeNumber Fil := by
  have := Module.Finite.of_basis b
  obtain ⟨c, hc⟩ := Submodule.exists_forall_inf_eq_bot_of_antitone ⊤ Fil hFil hbot
  rw [← b.hodgeNumber_jumpFiltration w]
  exact hodgeNumber_mono (b.jumpFiltration_antitone w) hFil
    ((jumpFiltration_le_comap_iff hFil .id).2 hb)
    (exists_eq_top_of_antitone_iSup_eq_top (b.jumpFiltration_antitone w)
      (b.iSup_jumpFiltration_eq_top w))
    ⟨c, by rw [← top_inf_eq (Fil c), hc c le_rfl]⟩

end Module.Basis
