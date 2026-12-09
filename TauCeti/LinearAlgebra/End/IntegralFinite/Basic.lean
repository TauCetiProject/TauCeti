/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Integrally finite vectors for a family of operators

For an `E`-linear family `T`, a vector is integrally finite over `R` if it belongs to a finitely
generated `R`-submodule preserved by every `T i`. This is the finite-lattice condition used for
Hecke-finite vectors; finite generation over the coefficient algebra `E` would be a different
condition. No commutativity among the operators is required.

The integrally finite vectors form an `E`-submodule. Intertwining linear maps carry witnesses
to witnesses, and every finitely generated `R`-submodule of this part is contained in one
finitely generated invariant `R`-submodule. The latter assertion supplies common witnesses
before enlarging a finite lattice by further commuting operators.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 8.19 and Remark 8.20.
-/

public section

namespace TauCeti

variable (R : Type*) {E V W ι : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E]
  [AddCommMonoid V] [Module E V] [Module R V] [IsScalarTower R E V]
  [AddCommMonoid W] [Module E W] [Module R W] [IsScalarTower R E W]

/-- A vector is integrally finite for `T` if a finitely generated `R`-submodule containing it
is invariant under every operator of `T`. -/
def IsIntegrallyFinite (T : ι → Module.End E V) (x : V) : Prop :=
  ∃ L : Submodule R V, L.FG ∧ x ∈ L ∧
    ∀ i, L ∈ Module.End.invtSubmodule ((T i).restrictScalars R)

/-- The finite invariant witness characterization of an integrally finite vector. -/
theorem isIntegrallyFinite_iff (T : ι → Module.End E V) (x : V) :
    IsIntegrallyFinite R T x ↔ ∃ L : Submodule R V, L.FG ∧ x ∈ L ∧
      ∀ i y, y ∈ L → T i y ∈ L := Iff.rfl

variable {R} {T : ι → Module.End E V} {U : ι → Module.End E W} {x y : V}

namespace IsIntegrallyFinite

/-- The zero vector is integrally finite. -/
@[simp] theorem zero (T : ι → Module.End E V) : IsIntegrallyFinite R T 0 :=
  ⟨⊥, Submodule.fg_bot, Submodule.zero_mem _, fun _ ↦
    Module.End.invtSubmodule.bot_mem _⟩

/-- The sum of two integrally finite vectors is integrally finite. -/
theorem add (hx : IsIntegrallyFinite R T x) (hy : IsIntegrallyFinite R T y) :
    IsIntegrallyFinite R T (x + y) := by
  obtain ⟨L, hL, hx, hLT⟩ := hx
  obtain ⟨M, hM, hy, hMT⟩ := hy
  exact ⟨L ⊔ M, hL.sup hM,
    (L ⊔ M).add_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy),
    fun i ↦ Module.End.invtSubmodule.sup_mem (hLT i) (hMT i)⟩

/-- An intertwining map carries a finite invariant witness to its finitely generated image. -/
theorem map (hx : IsIntegrallyFinite R T x) (f : V →ₗ[E] W)
    (hf : ∀ i, f.comp (T i) = (U i).comp f) : IsIntegrallyFinite R U (f x) := by
  obtain ⟨L, hL, hx, hLT⟩ := hx
  refine ⟨L.map (f.restrictScalars R), hL.map _, ⟨x, hx, rfl⟩, ?_⟩
  rintro i _ ⟨y, hy, rfl⟩
  exact ⟨T i y, hLT i hy, LinearMap.congr_fun (hf i) y⟩

/-- Coefficient scalars preserve integral finiteness: scale the finite witness, rather than
requiring the original witness to be an `E`-module. -/
theorem smul (hx : IsIntegrallyFinite R T x) (c : E) :
    IsIntegrallyFinite R T (c • x) := by
  exact hx.map (LinearMap.lsmul E V c) (fun i ↦ by ext y; simp)

/-- Every operator in the family preserves the integrally finite part. -/
theorem apply (hx : IsIntegrallyFinite R T x) (i : ι) :
    IsIntegrallyFinite R T (T i x) := by
  obtain ⟨L, hL, hx, hLT⟩ := hx
  exact ⟨L, hL, hLT i hx, hLT⟩

/-- Forgetting operators preserves integral finiteness. -/
theorem reindex {κ : Type*} (hx : IsIntegrallyFinite R T x) (f : κ → ι) :
    IsIntegrallyFinite R (T ∘ f) x := by
  obtain ⟨L, hL, hx, hLT⟩ := hx
  exact ⟨L, hL, hx, fun i ↦ hLT (f i)⟩

end IsIntegrallyFinite

variable (R) in
/-- The submodule of vectors with finite invariant `R`-witnesses for `T`. -/
def integrallyFiniteSubmodule (T : ι → Module.End E V) : Submodule E V where
  carrier := {x | IsIntegrallyFinite R T x}
  zero_mem' := IsIntegrallyFinite.zero T
  add_mem' := IsIntegrallyFinite.add
  smul_mem' c _ hx := hx.smul c

/-- Membership in the integrally finite submodule is the finite-witness condition. -/
@[simp] theorem mem_integrallyFiniteSubmodule (T : ι → Module.End E V) (x : V) :
    x ∈ integrallyFiniteSubmodule R T ↔ IsIntegrallyFinite R T x := Iff.rfl

/-- The integrally finite submodule is invariant under every member of the family. -/
theorem integrallyFiniteSubmodule_mem_invtSubmodule (T : ι → Module.End E V) (i : ι) :
    integrallyFiniteSubmodule R T ∈ (T i).invtSubmodule :=
  fun _ hx ↦ hx.apply i

/-- Intertwining maps preserve the integrally finite submodules. -/
theorem _root_.LinearMap.map_integrallyFiniteSubmodule_le (f : V →ₗ[E] W)
    (hf : ∀ i, f.comp (T i) = (U i).comp f) :
    (integrallyFiniteSubmodule R T).map f ≤ integrallyFiniteSubmodule R U := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx.map f hf

/-- A linear equivalence intertwining two families detects integral finiteness in both
directions. -/
theorem _root_.LinearEquiv.isIntegrallyFinite_iff (e : V ≃ₗ[E] W)
    (he : ∀ i, e.toLinearMap.comp (T i) = (U i).comp e.toLinearMap) (x : V) :
    IsIntegrallyFinite R U (e x) ↔ IsIntegrallyFinite R T x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.map e.toLinearMap he⟩
  have he' : ∀ i, e.symm.toLinearMap.comp (U i) = (T i).comp e.symm.toLinearMap := by
    intro i
    ext y
    apply e.injective
    simpa using (LinearMap.congr_fun (he i) (e.symm y)).symm
  simpa using hx.map e.symm.toLinearMap he'

/-- A finite family of integrally finite vectors has a single finite invariant witness. -/
theorem exists_fg_invariant_of_finite (T : ι → Module.End E V) {s : Set V} (hs : s.Finite)
    (h : ∀ x ∈ s, IsIntegrallyFinite R T x) :
    ∃ L : Submodule R V, L.FG ∧ s ⊆ L ∧
      ∀ i, L ∈ Module.End.invtSubmodule ((T i).restrictScalars R) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥, Submodule.fg_bot, Set.empty_subset _,
      fun _ ↦ Module.End.invtSubmodule.bot_mem _⟩
  | @insert x s _ _ ih =>
    obtain ⟨L, hL, hx, hLT⟩ := h x (Set.mem_insert x s)
    obtain ⟨M, hM, hsM, hMT⟩ := ih (fun y hy ↦ h y (Set.mem_insert_of_mem x hy))
    refine ⟨L ⊔ M, hL.sup hM, Set.insert_subset ?_ ?_,
      fun i ↦ Module.End.invtSubmodule.sup_mem (hLT i) (hMT i)⟩
    · exact Submodule.mem_sup_left hx
    · exact fun y hy ↦ Submodule.mem_sup_right (hsM hy)

/-- Every finite `R`-submodule of the integrally finite part is contained in one finite
invariant `R`-submodule. This applies to a whole finite lattice, not just a finite set. -/
theorem exists_fg_invariant_ge (T : ι → Module.End E V) (N : Submodule R V) (hN : N.FG)
    (h : N ≤ (integrallyFiniteSubmodule R T).restrictScalars R) :
    ∃ L : Submodule R V, L.FG ∧ N ≤ L ∧
      ∀ i, L ∈ Module.End.invtSubmodule ((T i).restrictScalars R) := by
  obtain ⟨s, rfl⟩ := hN
  obtain ⟨L, hL, hsL, hLT⟩ := exists_fg_invariant_of_finite T s.finite_toSet
    (fun x hx ↦ h (Submodule.subset_span hx))
  exact ⟨L, hL, Submodule.span_le.2 hsL, hLT⟩

/-- If the entire module is finite over `R`, every vector has the invariant witness `⊤`. -/
theorem integrallyFiniteSubmodule_eq_top_of_finite (T : ι → Module.End E V)
    [Module.Finite R V] : integrallyFiniteSubmodule R T = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨⊤, Module.Finite.fg_top, Submodule.mem_top,
    fun _ ↦ Module.End.invtSubmodule.top_mem _⟩

/-- With no operators every cyclic `R`-submodule is a witness. -/
@[simp] theorem integrallyFiniteSubmodule_eq_top_of_isEmpty [IsEmpty ι]
    (T : ι → Module.End E V) : integrallyFiniteSubmodule R T = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨Submodule.span R {x}, Submodule.fg_span_singleton x,
    Submodule.mem_span_singleton_self x, fun i ↦ isEmptyElim i⟩

/-- Integral scalar operators preserve each cyclic `R`-submodule, so every vector is
integrally finite for such a family. -/
theorem integrallyFiniteSubmodule_algebraMap_smul_eq_top (a : ι → R) :
    integrallyFiniteSubmodule R (fun i ↦ LinearMap.lsmul E V (algebraMap R E (a i))) = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨Submodule.span R {x}, Submodule.fg_span_singleton x,
    Submodule.mem_span_singleton_self x, ?_⟩
  intro i y hy
  simpa using (Submodule.span R {x}).smul_mem (a i) hy

end TauCeti
