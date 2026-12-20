/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Basic
public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-!
# Sections of a module and their paired factors

A section is a pair of nested submodules. Intersecting the upper endpoints
of two sections gives a submodule with two distinguished lower pieces, one
for each possible drop to a lower endpoint. Quotienting by their sum gives
the common factor used in the functorial filtration method.

See W. Crawley-Boevey, *Classification of modules for infinite-dimensional
string algebras*, §§6–7.
-/

public section

namespace Submodule

/-- A section of a module, presented by its lower and upper endpoints. -/
abbrev Section (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :=
  NonemptyInterval (Submodule R M)

namespace Section

section Semiring

variable {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- Two sections agree if they have the same endpoints. -/
@[ext]
theorem ext {B C : Section R M} (h₁ : B.fst = C.fst) (h₂ : B.snd = C.snd) : B = C :=
  NonemptyInterval.toProd_injective (Prod.ext h₁ h₂)

/-- Pair two sections by allowing a drop in either coordinate of their intersection. -/
def pair (B D : Section R M) : Section R M :=
  ⟨⟨(B.snd ⊓ D.fst) ⊔ (B.fst ⊓ D.snd), B.snd ⊓ D.snd⟩,
    sup_le (inf_le_inf_left _ D.fst_le_snd) (inf_le_inf_right _ B.fst_le_snd)⟩

theorem pair_fst (B D : Section R M) :
    (B.pair D).fst = (B.snd ⊓ D.fst) ⊔ (B.fst ⊓ D.snd) := (rfl)

@[simp]
theorem pair_snd (B D : Section R M) : (B.pair D).snd = B.snd ⊓ D.snd := (rfl)

@[simp↓]
theorem mem_pair_snd {B D : Section R M} {x : M} :
    x ∈ (B.pair D).snd ↔ x ∈ B.snd ∧ x ∈ D.snd := Iff.rfl

theorem mem_pair_fst {B D : Section R M} {x : M} :
    x ∈ (B.pair D).fst ↔ ∃ a ∈ B.snd ⊓ D.fst, ∃ b ∈ B.fst ⊓ D.snd, a + b = x :=
  mem_sup

/-- Switching the two sections leaves both endpoints unchanged. -/
theorem pair_comm (B D : Section R M) : B.pair D = D.pair B :=
  Section.ext (by simp [pair_fst, inf_comm, sup_comm]) (inf_comm _ _)

@[simp]
theorem pair_self (B : Section R M) : B.pair B = B := by
  apply Section.ext
  · rw [pair_fst, inf_eq_right.mpr B.fst_le_snd, inf_eq_left.mpr B.fst_le_snd, sup_idem]
  · exact inf_idem _

/-- A linear map preserves a section if it sends both endpoints into the corresponding
endpoints of the target section. -/
def MapsTo (B : Section R M) (C : Section R N) (f : M →ₗ[R] N) : Prop :=
  B.fst ≤ C.fst.comap f ∧ B.snd ≤ C.snd.comap f

theorem mapsTo_iff {B : Section R M} {C : Section R N} {f : M →ₗ[R] N} :
    B.MapsTo C f ↔ B.fst ≤ C.fst.comap f ∧ B.snd ≤ C.snd.comap f := Iff.rfl

namespace MapsTo

variable {B D : Section R M} {C E : Section R N} {A : Section R P}
  {f g : M →ₗ[R] N}

theorem fst_le (h : B.MapsTo C f) : B.fst ≤ C.fst.comap f := (mapsTo_iff.mp h).1

theorem snd_le (h : B.MapsTo C f) : B.snd ≤ C.snd.comap f := (mapsTo_iff.mp h).2

/-- The identity preserves each section. -/
theorem id (B : Section R M) : B.MapsTo B LinearMap.id := ⟨le_rfl, le_rfl⟩

/-- The zero map preserves any two sections. -/
theorem zero (B : Section R M) (C : Section R N) : B.MapsTo C 0 :=
  ⟨fun _ _ ↦ C.fst.zero_mem, fun _ _ ↦ C.snd.zero_mem⟩

/-- Composing maps that preserve sections preserves sections. -/
theorem comp {k : N →ₗ[R] P} (hk : C.MapsTo A k) (hf : B.MapsTo C f) :
    B.MapsTo A (k.comp f) :=
  ⟨fun _ hx ↦ hk.1 (hf.1 hx), fun _ hx ↦ hk.2 (hf.2 hx)⟩

/-- Sums of maps preserving a section preserve it. -/
theorem add (hf : B.MapsTo C f) (hg : B.MapsTo C g) : B.MapsTo C (f + g) :=
  ⟨fun _ hx ↦ C.fst.add_mem (hf.1 hx) (hg.1 hx),
    fun _ hx ↦ C.snd.add_mem (hf.2 hx) (hg.2 hx)⟩

/-- A simultaneous map of sections also preserves their pairing. -/
theorem pair (h : B.MapsTo C f) (k : D.MapsTo E f) :
    (B.pair D).MapsTo (C.pair E) f := by
  refine ⟨sup_le ?_ ?_, fun _ hx ↦ ⟨h.2 hx.1, k.2 hx.2⟩⟩
  · exact fun _ hx ↦ mem_sup_left (mem_inf.mpr ⟨h.2 hx.1, k.1 hx.2⟩)
  · exact fun _ hx ↦ mem_sup_right (mem_inf.mpr ⟨h.1 hx.1, k.2 hx.2⟩)

end MapsTo

end Semiring

variable {R M N P : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- The upper endpoint modulo the lower endpoint. -/
abbrev Factor (B : Section R M) := B.snd.Subquotient B.fst

namespace MapsTo

variable {B : Section R M} {C : Section R N} {A : Section R P} {f g : M →ₗ[R] N}

/-- The action of a map preserving a section on its factor. -/
def factorMap (h : B.MapsTo C f) : B.Factor →ₗ[R] C.Factor :=
  Subquotient.map f h.snd_le h.fst_le

@[simp]
theorem factorMap_mk (h : B.MapsTo C f) (x : B.snd) :
    h.factorMap (Quotient.mk x) = Quotient.mk (⟨f x, h.snd_le x.property⟩ : C.snd) :=
  Subquotient.map_mk f h.snd_le h.fst_le x

/-- The induced map is injective exactly when membership in the target lower
endpoint reflects membership in the source lower endpoint on the upper piece. -/
theorem factorMap_injective_iff (h : B.MapsTo C f) :
    Function.Injective h.factorMap ↔ B.snd ⊓ C.fst.comap f ≤ B.fst :=
  Subquotient.map_injective_iff f h.snd_le h.fst_le

/-- Surjectivity on a section factor means that the image of the upper
endpoint generates the target upper endpoint modulo its lower endpoint. -/
theorem factorMap_surjective_iff (h : B.MapsTo C f) :
    Function.Surjective h.factorMap ↔ C.snd ≤ B.snd.map f ⊔ C.fst :=
  Subquotient.map_surjective_iff f h.snd_le h.fst_le

@[simp]
theorem factorMap_id (B : Section R M) : (id B).factorMap = LinearMap.id := by
  ext x
  simp [factorMap_mk]

@[simp]
theorem factorMap_zero (B : Section R M) (C : Section R N) : (zero B C).factorMap = 0 := by
  ext x
  simp [factorMap_mk]

/-- Passing to factors respects composition. -/
theorem factorMap_comp {k : N →ₗ[R] P} (hk : C.MapsTo A k) (hf : B.MapsTo C f) :
    (hk.comp hf).factorMap = hk.factorMap.comp hf.factorMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp only [factorMap_mk, LinearMap.comp_apply]

/-- Passing to factors is additive. -/
theorem factorMap_add (hf : B.MapsTo C f) (hg : B.MapsTo C g) :
    (hf.add hg).factorMap = hf.factorMap + hg.factorMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp [← Quotient.mk_add]

end MapsTo

end Section

end Submodule
