/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.FiniteLength

/-!
# The graded radical and head

The graded radical of a module is the intersection of the kernels of its degree-zero maps
into simple graded modules. Its quotient is the graded head. These constructions use simple
objects of the graded category, rather than simple modules after forgetting the grading.

Every map into a simple graded module factors uniquely through the head projection. The
radical is preserved by every graded morphism, so the head is functorial and in particular
preserved by graded isomorphisms. The head has zero graded radical. Over a field the head of a
finite-dimensional nonzero graded module is nonzero, with no finiteness or positivity
assumption on the algebra. These facts allow heads to be used for restrictions and induced
modules over algebras with both positive and negative homogeneous pieces.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory Limits

universe uk uA v

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- The graded radical: the intersection of the kernels of all degree-zero maps to simple
objects of the graded module category. -/
def gradedRadical (M : GradedModuleCat.{v} 𝒜) : Submodule A M :=
  ⨅ (S : GradedModuleCat.{v} 𝒜) (_ : Simple S) (f : M ⟶ S), LinearMap.ker f.hom

/-- Membership in the graded radical is tested by maps to simple graded modules. -/
theorem mem_gradedRadical_iff {M : GradedModuleCat.{v} 𝒜} {x : M} :
    x ∈ gradedRadical M ↔
      ∀ (S : GradedModuleCat.{v} 𝒜) [Simple S] (f : M ⟶ S), f.hom x = 0 := by
  simp [gradedRadical]

/-- It suffices to test the graded radical against simple graded quotients. The kernel of
such a quotient is a maximal proper graded submodule. -/
theorem mem_gradedRadical_iff_epi {M : GradedModuleCat.{v} 𝒜} {x : M} :
    x ∈ gradedRadical M ↔
      ∀ (S : GradedModuleCat.{v} 𝒜) [Simple S] (f : M ⟶ S) [Epi f], f.hom x = 0 := by
  refine ⟨fun hx S _ f _ => mem_gradedRadical_iff.mp hx S f, fun hx => ?_⟩
  apply mem_gradedRadical_iff.mpr
  intro S hS f
  by_cases hf : f = 0
  · simp [hf]
  · have := epi_of_ne_zero_to_simple hf
    exact hx S f

/-- Every map into a simple graded module kills the graded radical. -/
theorem gradedRadical_le_ker {M S : GradedModuleCat.{v} 𝒜} [Simple S] (f : M ⟶ S) :
    gradedRadical M ≤ LinearMap.ker f.hom :=
  fun _ hx => mem_gradedRadical_iff.mp hx S f

/-- A graded morphism carries the graded radical into the graded radical. -/
theorem map_gradedRadical_le {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    (gradedRadical M).map f.hom ≤ gradedRadical N := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_gradedRadical_iff.mpr fun S _ g =>
    mem_gradedRadical_iff.mp hx S (f ≫ g)

/-- The graded radical contains every homogeneous component of each of its elements. -/
theorem isHomogeneous_gradedRadical (M : GradedModuleCat.{v} 𝒜) :
    DirectSum.SetLike.IsHomogeneous M.grading.piece (gradedRadical M) := by
  intro p x hx
  apply mem_gradedRadical_iff.mpr
  intro S hS f
  exact f.isHomogeneous.isHomogeneous_ker p (gradedRadical_le_ker f hx)

/-- The graded head is the quotient by the graded radical, with the quotient grading. -/
abbrev head (M : GradedModuleCat.{v} 𝒜) : GradedModuleCat.{v} 𝒜 where
  carrier := M ⧸ gradedRadical M
  grading := M.grading.quotient (gradedRadical M) (isHomogeneous_gradedRadical M)
  gradedSMul := ⟨fun {_ _} a _ ha hx => by
    obtain ⟨y, hy, rfl⟩ :=
      (M.grading.mem_quotient_piece_iff (gradedRadical M) (isHomogeneous_gradedRadical M)).mp hx
    exact (M.grading.mem_quotient_piece_iff (gradedRadical M) (isHomogeneous_gradedRadical M)).mpr
      ⟨a • y, SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hy, rfl⟩⟩

/-- The canonical degree-zero projection onto the graded head. -/
def headπ (M : GradedModuleCat.{v} 𝒜) : M ⟶ head M :=
  ofHom (gradedRadical M).mkQ (M.grading.isHomogeneous_mkQ _ _)

/-- The underlying linear map of the head projection is the quotient map. -/
@[simp]
theorem hom_headπ (M : GradedModuleCat.{v} 𝒜) :
    (headπ M).hom = (gradedRadical M).mkQ := (rfl)

instance (M : GradedModuleCat.{v} 𝒜) : Epi (headπ M) :=
  (epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

/-- A graded map killing the radical descends to the head. -/
def headDesc {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (hf : gradedRadical M ≤ LinearMap.ker f.hom) : head M ⟶ N :=
  ofHom ((gradedRadical M).liftQ f.hom hf) <|
    LinearMap.isHomogeneous_def.mpr fun p x hx => by
      obtain ⟨y, hy, rfl⟩ :=
        (M.grading.mem_quotient_piece_iff (gradedRadical M) (isHomogeneous_gradedRadical M)).mp hx
      simpa using map_mem f hy

/-- The descended map agrees with the original map on quotient representatives. -/
@[simp]
theorem headDesc_mk {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (hf : gradedRadical M ≤ LinearMap.ker f.hom) (x : M) :
    (headDesc f hf).hom (Submodule.Quotient.mk x) = f.hom x := (rfl)

@[reassoc (attr := simp)]
theorem headπ_headDesc {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (hf : gradedRadical M ≤ LinearMap.ker f.hom) :
    headπ M ≫ headDesc f hf = f :=
  hom_ext (LinearMap.ext fun _ => rfl)

/-- Maps out of a head are determined by their composites with its projection. -/
@[ext]
theorem head_hom_ext {M N : GradedModuleCat.{v} 𝒜} {f g : head M ⟶ N}
    (h : headπ M ≫ f = headπ M ≫ g) : f = g :=
  (cancel_epi (headπ M)).mp h

/-- Every map to a simple graded module factors uniquely through the head. -/
def headHomEquiv (M S : GradedModuleCat.{v} 𝒜) [Simple S] :
    (head M ⟶ S) ≃ₗ[k] (M ⟶ S) where
  toFun f := headπ M ≫ f
  map_add' f g := by simp
  map_smul' r f := by simp
  invFun f := headDesc f (gradedRadical_le_ker f)
  left_inv _ := head_hom_ext (headπ_headDesc _ _)
  right_inv _ := headπ_headDesc _ _

/-- The head Hom equivalence is precomposition with the projection. -/
@[simp]
theorem headHomEquiv_apply (M S : GradedModuleCat.{v} 𝒜) [Simple S] (f : head M ⟶ S) :
    headHomEquiv M S f = headπ M ≫ f := (rfl)

/-- The inverse Hom equivalence descends a map through the head. -/
@[simp]
theorem headHomEquiv_symm_apply (M S : GradedModuleCat.{v} 𝒜) [Simple S] (f : M ⟶ S) :
    (headHomEquiv M S).symm f = headDesc f (gradedRadical_le_ker f) := (rfl)

/-- The graded radical of a simple graded module vanishes. -/
@[simp]
theorem gradedRadical_eq_bot (S : GradedModuleCat.{v} 𝒜) [Simple S] :
    gradedRadical S = ⊥ := by
  apply le_antisymm _ bot_le
  simpa using gradedRadical_le_ker (𝟙 S)

/-- Passing to the graded head kills the entire graded radical. -/
@[simp]
theorem gradedRadical_head (M : GradedModuleCat.{v} 𝒜) :
    gradedRadical (head M) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (gradedRadical M) x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply mem_gradedRadical_iff.mpr
  intro S hS f
  exact mem_gradedRadical_iff.mp hx S (headDesc f (gradedRadical_le_ker f))

/-- The action of a graded morphism on heads. -/
def headMap {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) : head M ⟶ head N :=
  headDesc (f ≫ headπ N) fun _ hx =>
    (Submodule.Quotient.mk_eq_zero _).mpr (map_gradedRadical_le f (Submodule.mem_map_of_mem hx))

@[reassoc (attr := simp)]
theorem headπ_headMap {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    headπ M ≫ headMap f = f ≫ headπ N :=
  headπ_headDesc _ _

/-- Taking graded heads is a functor, so in particular it preserves graded isomorphisms. -/
abbrev headFunctor : GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{v} 𝒜 where
  obj := head
  map := headMap
  map_id M := by apply head_hom_ext; simp
  map_comp f g := by apply head_hom_ext; simp

/-- The head functor acts on objects by taking their graded head. -/
@[simp]
theorem headFunctor_obj (M : GradedModuleCat.{v} 𝒜) :
    headFunctor.obj M = head M := (rfl)

/-- The head functor acts on morphisms by descent through the projections. -/
@[simp]
theorem headFunctor_map {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    headFunctor.map f = headMap f := (rfl)

/-- The head projection is an isomorphism precisely when the graded radical vanishes. -/
theorem isIso_headπ_iff (M : GradedModuleCat.{v} 𝒜) :
    IsIso (headπ M) ↔ gradedRadical M = ⊥ := by
  rw [isIso_iff_bijective, Function.Bijective, hom_headπ,
    and_iff_left (Submodule.mkQ_surjective _), ← LinearMap.ker_eq_bot, Submodule.ker_mkQ]

/-- The head projection of a simple graded module is an isomorphism. -/
instance (S : GradedModuleCat.{v} 𝒜) [Simple S] : IsIso (headπ S) :=
  (isIso_headπ_iff S).mpr (gradedRadical_eq_bot S)

/-- Taking the head a second time does not change the module, via its canonical projection. -/
instance (M : GradedModuleCat.{v} 𝒜) : IsIso (headπ (head M)) :=
  (isIso_headπ_iff (head M)).mpr (gradedRadical_head M)

/-- Finite generation over the base ring passes to the graded head. -/
instance (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M] : Module.Finite k (head M) :=
  Module.Finite.of_surjective ((headπ M).hom.restrictScalars k) (Submodule.mkQ_surjective _)

section Field

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- A nonzero finite-dimensional graded module has a nonzero graded head. -/
theorem not_isZero_head (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M]
    (hM : ¬IsZero M) : ¬IsZero (head M) := by
  obtain ⟨S, f, _, hS, hf⟩ := exists_simple_quotient M hM
  have := hS
  have := hf
  intro h
  have hf0 : f = 0 := by
    rw [← headπ_headDesc f (gradedRadical_le_ker f), h.eq_of_src (headDesc f _) 0,
      Limits.comp_zero]
  have : IsZero S := (IsZero.iff_id_eq_zero S).mpr <| by
    apply (cancel_epi f).mp
    simp [hf0]
  exact (Simple.not_isZero S) this

end Field

end TauCeti.GradedModuleCat
