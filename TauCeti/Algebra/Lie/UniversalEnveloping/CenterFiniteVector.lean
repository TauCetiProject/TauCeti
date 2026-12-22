/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Cofinite
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic

/-!
# Vectors finite under the enveloping centre

A vector of a Lie module is finite under the centre of the universal enveloping
algebra if some ideal of the centre of finite codimension annihilates it.
Equivalently, its orbit under the centre spans a finitely generated submodule
over the base ring. For a Noetherian base ring these vectors form a Lie submodule.

For automorphic forms this is a condition on one function at a time. The ideal
may depend on the function. The result on intertwining the centre allows the
action on the centre itself to be nontrivial, as can happen for translations
by elements outside the identity component.

See ArithmeticLocallySymmetricSpaces §ALS.F.6 and AutomorphicFormsOnReductiveGroups §3.2.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

local notation "Z" => Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L)

variable (R L) in
/-- Some ideal of the enveloping centre with quotient finite over `R` kills `m`. -/
@[expose]
def IsCenterFinite (m : M) : Prop :=
  ∃ I : Ideal Z, Module.Finite R (Z ⧸ I) ∧ ∀ z ∈ I, centralAction R L M z m = 0

variable {m n : M}

/-- The range of the evaluation map at `m` is the full central orbit of `m`. -/
theorem isCenterFinite_iff_fg_range :
    IsCenterFinite R L m ↔ (LinearMap.range ((centralAction R L M).toLinearMap.flip m)).FG := by
  rw [Submodule.range_fg_iff_ker_cofg]
  constructor
  · rintro ⟨I, hI, hm⟩
    exact Submodule.CoFG.of_le (S := I.restrictScalars R) (fun z hz ↦ hm z hz) hI
  · intro h
    let : Module Z M := Module.compHom M (centralAction R L M).toRingHom
    let I : Ideal Z := LinearMap.ker (LinearMap.toSpanSingleton Z M m)
    exact ⟨I, h, fun _ hz ↦ hz⟩

namespace IsCenterFinite

theorem zero : IsCenterFinite R L (0 : M) :=
  ⟨⊤, (Submodule.CoFG.top : (⊤ : Submodule R Z).CoFG), fun _ _ ↦ map_zero _⟩

/-- Each vector in a Noetherian module over the base ring is finite under the centre. -/
theorem of_isNoetherian [IsNoetherian R M] : IsCenterFinite R L m :=
  isCenterFinite_iff_fg_range.mpr (IsNoetherian.noetherian _)

/-- Each eigenspace for the centre consists of vectors finite under the centre. -/
theorem of_mem_centerEigenspace {χ : Z → R} (hm : m ∈ centerEigenspace R L M χ) :
    IsCenterFinite R L m := by
  rw [isCenterFinite_iff_fg_range]
  have h : LinearMap.range ((centralAction R L M).toLinearMap.flip m) = R ∙ m := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨χ z, ?_⟩
      change χ z • m = centralAction R L M z m
      rw [centralAction_apply, mem_centerEigenspace.mp hm z]
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨1, ?_⟩)
      change centralAction R L M 1 m = m
      rw [map_one]
      rfl
  rw [h]
  exact Submodule.fg_span_singleton _

theorem add [IsNoetherianRing R] (hm : IsCenterFinite R L m) (hn : IsCenterFinite R L n) :
    IsCenterFinite R L (m + n) := by
  obtain ⟨I, hI, hm⟩ := hm
  obtain ⟨J, hJ, hn⟩ := hn
  refine ⟨I ⊓ J, Submodule.CoFG.inf (S := I.restrictScalars R)
    (T := J.restrictScalars R) hI hJ, fun z hz ↦ ?_⟩
  rw [map_add, hm z hz.1, hn z hz.2, add_zero]

theorem smul (hm : IsCenterFinite R L m) (r : R) : IsCenterFinite R L (r • m) := by
  obtain ⟨I, hI, hm⟩ := hm
  refine ⟨I, hI, fun z hz ↦ ?_⟩
  rw [map_smul, hm z hz, smul_zero]

theorem lie (hm : IsCenterFinite R L m) (x : L) : IsCenterFinite R L ⁅x, m⁆ := by
  obtain ⟨I, hI, hm⟩ := hm
  refine ⟨I, hI, fun z hz ↦ ?_⟩
  rw [centralAction_lie, hm z hz, lie_zero]

/-- A linear map carrying the central orbit onto the new central orbit preserves
finiteness. This applies in particular to covariance under automorphisms of the centre. -/
theorem map_of_surjective (hm : IsCenterFinite R L m) (f : M →ₗ[R] N)
    {σ : Z → Z} (hσ : Function.Surjective σ)
    (hf : ∀ z, f (centralAction R L M z m) = centralAction R L N (σ z) (f m)) :
    IsCenterFinite R L (f m) := by
  rw [isCenterFinite_iff_fg_range] at hm ⊢
  convert hm.map f using 1
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := hσ z
    exact ⟨_, ⟨z, rfl⟩, hf z⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨σ z, (hf z).symm⟩

theorem map (hm : IsCenterFinite R L m) (f : M →ₗ⁅R,L⁆ N) : IsCenterFinite R L (f m) :=
  hm.map_of_surjective f.toLinearMap Function.surjective_id fun z ↦ map_centralAction f z m

theorem of_injective (f : M →ₗ⁅R,L⁆ N) (hf : Function.Injective f)
    (hm : IsCenterFinite R L (f m)) : IsCenterFinite R L m := by
  obtain ⟨I, hI, hm⟩ := hm
  refine ⟨I, hI, fun z hz ↦ hf ?_⟩
  rw [map_centralAction, hm z hz, map_zero]

end IsCenterFinite

variable (R L M) in
/-- Vectors finite under the enveloping centre form a Lie submodule over a Noetherian base. -/
def centerFiniteSubmodule [IsNoetherianRing R] : LieSubmodule R L M where
  carrier := {m | IsCenterFinite R L m}
  zero_mem' := IsCenterFinite.zero
  add_mem' := IsCenterFinite.add
  smul_mem' r _ hm := hm.smul r
  lie_mem {x _} hm := hm.lie x

@[simp]
theorem mem_centerFiniteSubmodule [IsNoetherianRing R] :
    m ∈ centerFiniteSubmodule R L M ↔ IsCenterFinite R L m :=
  (Iff.rfl)

end TauCeti.UniversalEnvelopingAlgebra
