/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Basic

/-!
# Maps of regular quotients

For a relation from a module to itself, applying the same map to both coordinates
preserves the finite and infinite chains defining C♯ and C♭. The induced map
on C♯/C♭ intertwines the regular automorphisms. This gives the action on maps
for the periodic filtration subquotient of W. Crawley-Boevey, *Classification
of modules for infinite-dimensional string algebras*, §§4, 6.
-/

public section

namespace Submodule

namespace RelMapsTo

variable {R M N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {C : Submodule R (M × M)} {D : Submodule R (N × N)} {f : M →ₗ[R] N}

/-- A map of relations sends C♯ to D♯. -/
theorem mem_relSharp (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relSharp) : f x ∈ D.relSharp := by
  obtain ⟨hx₁, hx₂⟩ := C.mem_relSharp.mp hx
  exact D.mem_relSharp.mpr ⟨h.mem_relInfiniteChain hx₁, h.relInv.mem_relInfiniteChain hx₂⟩

/-- A map of relations sends C♭ to D♭. -/
theorem mem_relFlat (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relFlat) : f x ∈ D.relFlat := by
  obtain ⟨a, ha, b, hb, rfl⟩ := C.mem_relFlat.mp hx
  obtain ⟨ha₁, ha₂⟩ := mem_inf.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_inf.mp hb
  exact D.mem_relFlat.mpr ⟨f a, mem_inf.mpr
    ⟨h.mem_relInfiniteChain ha₁, h.relInv.mem_relFiniteChain ha₂⟩, f b,
    mem_inf.mpr ⟨h.mem_relFiniteChain hb₁, h.relInv.mem_relInfiniteChain hb₂⟩,
    (map_add f a b).symm⟩

/-- A map of relations preserves the regular sections. -/
theorem relRegularSection (h : C.RelMapsTo D f f) :
    C.relRegularSection.MapsTo D.relRegularSection f := by
  simp only [Section.mapsTo_iff, relRegularSection_fst, relRegularSection_snd]
  exact ⟨fun _ hx ↦ h.mem_relFlat hx, fun _ hx ↦ h.mem_relSharp hx⟩

end RelMapsTo

variable {R M N P : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
  (C : Submodule R (M × M)) (D : Submodule R (N × N))
  (f : M →ₗ[R] N) (h : C.RelMapsTo D f f)

/-- The map of regular quotients induced by a map of linear relations. -/
def relRegularMap : C.RelRegular →ₗ[R] D.RelRegular :=
  Subquotient.map (p := C.relSharp) (q := C.relFlat) (p' := D.relSharp) (q' := D.relFlat)
    f (fun _ hx ↦ h.mem_relSharp hx) (fun _ hx ↦ h.mem_relFlat hx)

/-- The induced map on the regular quotient applies the given map to representatives. -/
@[simp]
theorem relRegularMap_apply_mk (x : C.relSharp) :
    C.relRegularMap D f h (Quotient.mk x) =
      Quotient.mk (⟨f x, h.mem_relSharp x.property⟩ : D.relSharp) := by
  exact Subquotient.map_mk (p := C.relSharp) (q := C.relFlat) (p' := D.relSharp)
    (q' := D.relFlat) f (fun _ hx ↦ h.mem_relSharp hx) (fun _ hx ↦ h.mem_relFlat hx) x

/-- The identification of the section factor with the regular quotient is natural
in maps of relations. -/
theorem relRegularSectionFactorEquiv_factorMap (z : C.relRegularSection.Factor) :
    D.relRegularSectionFactorEquiv (h.relRegularSection.factorMap z) =
      C.relRegularMap D f h (C.relRegularSectionFactorEquiv z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp only [Section.MapsTo.factorMap_mk, relRegularSectionFactorEquiv_apply_mk,
    relRegularMap_apply_mk]

/-- Identity maps induce identity maps on regular quotients. -/
@[simp]
theorem relRegularMap_id : C.relRegularMap C LinearMap.id (RelMapsTo.id C) = LinearMap.id := by
  exact Subquotient.map_id C.relSharp C.relFlat

/-- The zero map induces the zero map on regular quotients. -/
@[simp]
theorem relRegularMap_zero : C.relRegularMap D 0 (RelMapsTo.zero C D) = 0 := by
  exact Subquotient.map_zero C.relSharp C.relFlat D.relSharp D.relFlat

/-- The regular quotient map respects composition. -/
theorem relRegularMap_comp {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {E : Submodule R (P × P)} {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : D.RelMapsTo E g g) (hf : C.RelMapsTo D f f) :
    C.relRegularMap E (g.comp f) (hg.comp hf) =
      (D.relRegularMap E g hg).comp (C.relRegularMap D f hf) := by
  exact Subquotient.map_comp (p := C.relSharp) (q := C.relFlat) (p' := D.relSharp)
    (q' := D.relFlat) (p'' := E.relSharp) (q'' := E.relFlat) f
    (fun _ hx ↦ hf.mem_relSharp hx) (fun _ hx ↦ hf.mem_relFlat hx)
    g (fun _ hx ↦ hg.mem_relSharp hx) (fun _ hx ↦ hg.mem_relFlat hx)

/-- The regular quotient map respects addition. -/
theorem relRegularMap_add {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {f g : M →ₗ[R] N} (hf : C.RelMapsTo D f f) (hg : C.RelMapsTo D g g) :
    C.relRegularMap D (f + g) (hf.add hg) =
      C.relRegularMap D f hf + C.relRegularMap D g hg := by
  exact Subquotient.map_add (p := C.relSharp) (q := C.relFlat) (p' := D.relSharp)
    (q' := D.relFlat) f
    (fun _ hx ↦ hf.mem_relSharp hx) (fun _ hx ↦ hf.mem_relFlat hx)
    g (fun _ hx ↦ hg.mem_relSharp hx) (fun _ hx ↦ hg.mem_relFlat hx)

/-- The regular quotient map respects scalar multiplication when the scalar
action on the target is linear. -/
theorem relRegularMap_smul [SMulCommClass R R N] (r : R) :
    C.relRegularMap D (r • f) (h.smul r) = r • C.relRegularMap D f h := by
  ext x
  simp [← Quotient.mk_smul]

/-- Two maps induce the same map precisely when their difference sends C♯ into D♭. -/
theorem relRegularMap_eq_iff {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {f g : M →ₗ[R] N} (hf : C.RelMapsTo D f f) (hg : C.RelMapsTo D g g) :
    C.relRegularMap D f hf = C.relRegularMap D g hg ↔
      ∀ x ∈ C.relSharp, f x - g x ∈ D.relFlat := by
  constructor
  · intro he x hx
    have e := DFunLike.congr_fun he (Quotient.mk (⟨x, hx⟩ : C.relSharp))
    rw [relRegularMap_apply_mk, relRegularMap_apply_mk, Quotient.eq, mem_submoduleOf,
      Submodule.coe_sub] at e
    exact e
  · intro he
    ext x
    simp only [LinearMap.comp_apply, mkQ_apply, relRegularMap_apply_mk, Quotient.eq,
      mem_submoduleOf, Submodule.coe_sub]
    exact he x x.property

/-- A map induces zero precisely when it takes C♯ into D♭. -/
theorem relRegularMap_eq_zero_iff :
    C.relRegularMap D f h = 0 ↔ C.relSharp ≤ D.relFlat.comap f := by
  rw [← C.relRegularMap_zero D, relRegularMap_eq_iff]
  simp only [LinearMap.zero_apply, sub_zero]
  exact ⟨fun H _ hx ↦ H _ hx, fun H _ hx ↦ H hx⟩

/-- The induced map intertwines the regular automorphisms. -/
theorem relRegularMap_relRegularEquiv (z : C.RelRegular) :
    C.relRegularMap D f h (C.relRegularEquiv z) =
      D.relRegularEquiv (C.relRegularMap D f h z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := C.exists_relSharp_succ x.property
  rw [C.relRegularEquiv_apply_mk (y := ⟨y, hy⟩) hxy, relRegularMap_apply_mk,
    relRegularMap_apply_mk]
  exact (D.relRegularEquiv_apply_mk (relMapsTo_iff.mp h hxy)).symm

/-- The comparison with the inverse relation is natural in maps of relations. -/
theorem relInvRegularEquiv_relRegularMap (z : C.relInv.RelRegular) :
    D.relInvRegularEquiv (C.relInv.relRegularMap D.relInv f h.relInv z) =
      C.relRegularMap D f h (C.relInvRegularEquiv z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp

end Submodule
