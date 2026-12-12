/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Bilattice.Basic
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.LocalizedModule.Exact
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Lattice

/-!
# Short exact sequences of bilattices

Short exactness of bilattices is short exactness on the vector spaces and on both
lattices. `TauCeti.Bilattice.isShortExact_iff` identifies it with vector-space short
exactness and strictness of both arrows. In particular a vector-space isomorphism
need not give an exact sequence of lattices.

For a subspace `S`, intersecting each lattice with `S` and taking its image in `V / S`
gives a short exact sequence (`TauCeti.Bilattice.isShortExact_subspace_quotient`).
The constructions work over a Noetherian domain and its fraction field, including
all discrete valuation rings.

The exactness convention follows S. Howe and C. Klevdal, *Admissible pairs and
p-adic Hodge structures I*, §§3.1–3.2, <https://arxiv.org/abs/2308.11065>.
-/

public section

open Submodule

namespace TauCeti.Bilattice

variable {R K V W U : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
  [AddCommGroup U] [Module R U] [Module K U] [IsScalarTower R K U]
  {B : Bilattice R K V} {C : Bilattice R K W} {D : Bilattice R K U}

/-- In a vector-space exact pair, exactness on each lattice is equivalent to strictness
of the first arrow. -/
theorem Hom.isStrict_iff_exact_onLattice (f : Hom B C) (g : Hom C D)
    (h : Function.Exact f g) :
    (f.toLinearMap.restrictScalars R).IsStrict B.lattice C.lattice ↔
      ∀ i, Function.Exact (f.onLattice i) (g.onLattice i) := by
  rw [Hom.isStrict_iff]
  constructor
  · intro hs i y
    constructor
    · intro hy
      have hy' : g y = 0 := by simpa using congrArg Subtype.val hy
      obtain ⟨x, hx, he⟩ := hs i y y.property ((h y).mp hy')
      exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using he)⟩
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      simpa using h.apply_apply_eq_zero x
  · intro he i y hy hx
    have hz : g.onLattice i ⟨y, hy⟩ = 0 := Subtype.ext (by simpa using (h y).mpr hx)
    obtain ⟨x, he⟩ := (he i ⟨y, hy⟩).mp hz
    exact ⟨x, x.property, by simpa using congrArg Subtype.val he⟩

/-- A short exact sequence of bilattices is short exact on the underlying vector spaces
and on each of its two lattice sequences. Injectivity on lattices follows from injectivity
on the vector spaces. -/
structure IsShortExact (f : Hom B C) (g : Hom C D) : Prop where
  /-- The first ambient map is injective. -/
  injective : Function.Injective f
  /-- The ambient pair is exact. -/
  exact : Function.Exact f g
  /-- The second ambient map is surjective. -/
  surjective : Function.Surjective g
  /-- The pair is exact on both lattices. -/
  lattice_exact : ∀ i, Function.Exact (f.onLattice i) (g.onLattice i)
  /-- The second map is surjective on both lattices. -/
  lattice_surjective : ∀ i, Function.Surjective (g.onLattice i)

/-- Short exactness can be tested using vector-space short exactness and strictness of
both arrows. -/
theorem isShortExact_iff (f : Hom B C) (g : Hom C D) :
    IsShortExact f g ↔ Function.Injective f ∧ Function.Exact f g ∧
      Function.Surjective g ∧
      (f.toLinearMap.restrictScalars R).IsStrict B.lattice C.lattice ∧
      (g.toLinearMap.restrictScalars R).IsStrict C.lattice D.lattice := by
  constructor
  · intro h
    exact ⟨h.injective, h.exact, h.surjective,
      (f.isStrict_iff_exact_onLattice g h.exact).mpr h.lattice_exact,
      (g.isStrict_iff_surjective_onLattice h.surjective).mpr h.lattice_surjective⟩
  · rintro ⟨hi, he, hs, hf, hg⟩
    exact ⟨hi, he, hs, (f.isStrict_iff_exact_onLattice g he).mp hf,
      (g.isStrict_iff_surjective_onLattice hs).mp hg⟩

/-- The first arrow in a short exact bilattice sequence is injective on each lattice. -/
theorem IsShortExact.injective_onLattice {f : Hom B C} {g : Hom C D}
    (h : IsShortExact f g) (i : Fin 2) : Function.Injective (f.onLattice i) := by
  intro x y he
  exact Subtype.ext (h.injective (by simpa using congrArg Subtype.val he))

/-- Localizing a lattice restriction along the inclusions recovers the ambient map. -/
theorem Hom.localizedMap_onLattice (f : Hom B C) (i : Fin 2) (S : Submonoid R)
    [IsLocalizedModule S (B.lattice i).subtype]
    [IsLocalizedModule S (C.lattice i).subtype] :
    IsLocalizedModule.map S (B.lattice i).subtype (C.lattice i).subtype (f.onLattice i) =
      f.toLinearMap.restrictScalars R := by
  apply IsLocalizedModule.ext S (B.lattice i).subtype
    (IsLocalizedModule.map_units (C.lattice i).subtype)
  ext x
  simpa using IsLocalizedModule.map_apply S (B.lattice i).subtype
    (C.lattice i).subtype (f.onLattice i) x

/-- Over the fraction field, short exactness can be tested on the two lattice sequences
alone: localizing either sequence recovers vector-space short exactness. -/
theorem isShortExact_iff_onLattice [IsFractionRing R K] (f : Hom B C) (g : Hom C D) :
    IsShortExact f g ↔ ∀ i, Function.Injective (f.onLattice i) ∧
      Function.Exact (f.onLattice i) (g.onLattice i) ∧ Function.Surjective (g.onLattice i) := by
  constructor
  · intro h i
    exact ⟨h.injective_onLattice i, h.lattice_exact i, h.lattice_surjective i⟩
  · intro h
    let S := nonZeroDivisors R
    let := (B.lattice 0).isLocalizedModule_subtype_of_span_eq_top S
      (IsFullLattice.span_eq_top (A := K))
    let := (C.lattice 0).isLocalizedModule_subtype_of_span_eq_top S
      (IsFullLattice.span_eq_top (A := K))
    let := (D.lattice 0).isLocalizedModule_subtype_of_span_eq_top S
      (IsFullLattice.span_eq_top (A := K))
    refine ⟨?_, ?_, ?_, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩
    · simpa only [Hom.localizedMap_onLattice, LinearMap.coe_restrictScalars,
        Hom.coe_toLinearMap] using
        IsLocalizedModule.map_injective S
        (B.lattice 0).subtype (C.lattice 0).subtype (f.onLattice 0) (h 0).1
    · simpa only [Hom.localizedMap_onLattice, LinearMap.coe_restrictScalars,
        Hom.coe_toLinearMap] using
        IsLocalizedModule.map_exact S
        (B.lattice 0).subtype (C.lattice 0).subtype (D.lattice 0).subtype
        (f.onLattice 0) (g.onLattice 0) (h 0).2.1
    · simpa only [Hom.localizedMap_onLattice, LinearMap.coe_restrictScalars,
        Hom.coe_toLinearMap] using
        IsLocalizedModule.map_surjective S
        (C.lattice 0).subtype (D.lattice 0).subtype (g.onLattice 0) (h 0).2.2

section Subspace

variable [IsFractionRing R K] [IsNoetherianRing R]

/-- Intersect both lattices with a vector subspace. -/
def subspace (B : Bilattice R K V) (S : Submodule K V) : Bilattice R K S where
  lattice i := (B.lattice i).comap (S.subtype.restrictScalars R)
  isFullLattice i := isFullLattice_comap (B.lattice i) S.subtype S.injective_subtype

@[simp]
theorem subspace_lattice (B : Bilattice R K V) (S : Submodule K V) (i : Fin 2) :
    (B.subspace S).lattice i = (B.lattice i).comap (S.subtype.restrictScalars R) := (rfl)

/-- The inclusion from the bilattice induced on a subspace. -/
def subspaceInclusion (B : Bilattice R K V) (S : Submodule K V) : Hom (B.subspace S) B where
  toLinearMap := S.subtype
  map_mem _ _ hx := hx

@[simp]
theorem subspaceInclusion_toLinearMap (B : Bilattice R K V) (S : Submodule K V) :
    (B.subspaceInclusion S).toLinearMap = S.subtype := (rfl)

@[simp]
theorem subspaceInclusion_apply (B : Bilattice R K V) (S : Submodule K V) (x : S) :
    B.subspaceInclusion S x = (x : V) := (rfl)

/-- A bilattice morphism with image in a subspace lifts to its induced bilattice. -/
def Hom.subspaceLift (f : Hom B C) (S : Submodule K W) (hf : ∀ x, f x ∈ S) :
    Hom B (C.subspace S) where
  toLinearMap := f.toLinearMap.codRestrict S hf
  map_mem i x hx := f.map_mem i x hx

@[simp]
theorem Hom.subspaceLift_toLinearMap (f : Hom B C) (S : Submodule K W)
    (hf : ∀ x, f x ∈ S) :
    (f.subspaceLift S hf).toLinearMap = f.toLinearMap.codRestrict S hf := (rfl)

@[simp]
theorem Hom.coe_subspaceLift (f : Hom B C) (S : Submodule K W)
    (hf : ∀ x, f x ∈ S) (x : V) : (f.subspaceLift S hf x : W) = f x := (rfl)

/-- Lifting to a subspace and then including recovers the original morphism. -/
@[simp]
theorem Hom.subspaceInclusion_comp_subspaceLift (f : Hom B C) (S : Submodule K W)
    (hf : ∀ x, f x ∈ S) : (C.subspaceInclusion S).comp (f.subspaceLift S hf) = f := by
  ext x
  simp

/-- The lift to the induced subspace bilattice is uniquely determined by its inclusion. -/
theorem Hom.subspaceLift_unique (f : Hom B C) (S : Submodule K W)
    (hf : ∀ x, f x ∈ S) (g : Hom B (C.subspace S))
    (hg : (C.subspaceInclusion S).comp g = f) : g = f.subspaceLift S hf := by
  ext x
  simpa using DFunLike.congr_fun hg x

/-- The bilattice induced on a subspace includes strictly. -/
theorem isStrict_subspaceInclusion (B : Bilattice R K V) (S : Submodule K V) :
    ((B.subspaceInclusion S).toLinearMap.restrictScalars R).IsStrict
      (B.subspace S).lattice B.lattice := by
  rw [Hom.isStrict_iff_comap_eq _ S.injective_subtype]
  intro i
  exact (B.subspace_lattice S i).symm

end Subspace

section Quotient

variable [IsFractionRing R K]

/-- Project both lattices to a quotient vector space. -/
def quotient (B : Bilattice R K V) (S : Submodule K V) : Bilattice R K (V ⧸ S) where
  lattice i := (B.lattice i).map (S.mkQ.restrictScalars R)
  isFullLattice i := isFullLattice_map (B.lattice i) S.mkQ S.mkQ_surjective

@[simp]
theorem quotient_lattice (B : Bilattice R K V) (S : Submodule K V) (i : Fin 2) :
    (B.quotient S).lattice i = (B.lattice i).map (S.mkQ.restrictScalars R) := (rfl)

/-- The projection to the bilattice induced on a quotient vector space. -/
def quotientProjection (B : Bilattice R K V) (S : Submodule K V) : Hom B (B.quotient S) where
  toLinearMap := S.mkQ
  map_mem _ x hx := ⟨x, hx, rfl⟩

@[simp]
theorem quotientProjection_toLinearMap (B : Bilattice R K V) (S : Submodule K V) :
    (B.quotientProjection S).toLinearMap = S.mkQ := (rfl)

@[simp]
theorem quotientProjection_apply (B : Bilattice R K V) (S : Submodule K V) (x : V) :
    B.quotientProjection S x = Submodule.Quotient.mk x := (rfl)

/-- A bilattice morphism vanishing on a subspace descends to its quotient bilattice. -/
def Hom.quotientLift (f : Hom B C) (S : Submodule K V)
    (hf : S ≤ LinearMap.ker f.toLinearMap) : Hom (B.quotient S) C where
  toLinearMap := S.liftQ f.toLinearMap hf
  map_mem i _ hx := by
    obtain ⟨x, hx, rfl⟩ := hx
    simpa using f.map_mem i x hx

@[simp]
theorem Hom.quotientLift_toLinearMap (f : Hom B C) (S : Submodule K V)
    (hf : S ≤ LinearMap.ker f.toLinearMap) :
    (f.quotientLift S hf).toLinearMap = S.liftQ f.toLinearMap hf := (rfl)

@[simp]
theorem Hom.quotientLift_mk (f : Hom B C) (S : Submodule K V)
    (hf : S ≤ LinearMap.ker f.toLinearMap) (x : V) :
    f.quotientLift S hf (Submodule.Quotient.mk x) = f x := (rfl)

/-- Descending to a quotient and composing with the projection recovers the morphism. -/
@[simp]
theorem Hom.quotientLift_comp_quotientProjection (f : Hom B C) (S : Submodule K V)
    (hf : S ≤ LinearMap.ker f.toLinearMap) :
    (f.quotientLift S hf).comp (B.quotientProjection S) = f := by
  ext x
  simp

/-- The descent to the quotient bilattice is uniquely determined by its projection. -/
theorem Hom.quotientLift_unique (f : Hom B C) (S : Submodule K V)
    (hf : S ≤ LinearMap.ker f.toLinearMap) (g : Hom (B.quotient S) C)
    (hg : g.comp (B.quotientProjection S) = f) : g = f.quotientLift S hf := by
  ext q
  obtain ⟨x, rfl⟩ := S.mkQ_surjective q
  simpa using DFunLike.congr_fun hg x

/-- The projection to the quotient bilattice is strict. -/
theorem isStrict_quotientProjection (B : Bilattice R K V) (S : Submodule K V) :
    ((B.quotientProjection S).toLinearMap.restrictScalars R).IsStrict
      B.lattice (B.quotient S).lattice := by
  rw [Hom.isStrict_iff_surjective_onLattice _ S.mkQ_surjective]
  intro i y
  obtain ⟨x, hx, he⟩ := y.property
  exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using he)⟩

end Quotient

section Subspace

variable [IsFractionRing R K] [IsNoetherianRing R]

/-- A subspace with its intersection lattices and the quotient with its image lattices
form a short exact sequence of bilattices. -/
theorem isShortExact_subspace_quotient (B : Bilattice R K V) (S : Submodule K V) :
    IsShortExact (B.subspaceInclusion S) (B.quotientProjection S) := by
  apply (isShortExact_iff _ _).mpr
  exact ⟨S.injective_subtype, LinearMap.exact_subtype_mkQ S, S.mkQ_surjective,
    B.isStrict_subspaceInclusion S, B.isStrict_quotientProjection S⟩

end Subspace
end TauCeti.Bilattice
