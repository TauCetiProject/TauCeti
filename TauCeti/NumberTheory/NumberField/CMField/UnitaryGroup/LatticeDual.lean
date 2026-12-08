/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Pairing
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Duality of rational lattices in adelic Hermitian frames

The diagonal image of the rational lattice `V.lattice` is dense in the finite point lattice
`V.finiteLattice 1` at the identity. Thus finite Hermitian self-duality at the identity descends
to the rational lattice: integral pairings with its rational vectors already test membership,
so the rational lattice is its own Hermitian dual (`gramDual_lattice`). Multiplying a vector of
the rational trace dual by any element of the absolute different puts it in the original lattice.
This is the denominator bound needed when applying Euclidean transference to these lattices.

For the short-basis application, see `New.Space.exists_norm_sub_archCoords_le` in
`grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of [lsernau/grh-lean][short-proof].
The comparison here uses `FramedHermitianSpace.mem_finiteLattice_iff_finiteForm` and
`LinearMap.smul_mem_dualSubmodule_of_forall_trace_mem`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField Set
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The diagonal image of the rational lattice is dense in the finite point lattice at the
identity. -/
theorem closure_image_lattice :
    closure ((fun x : ι → E ↦ algebraMap E 𝔸ᶠ[E] ∘ x) '' (V.lattice : Set (ι → E))) =
      (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) := by
  let e : (ι → E) → (ι → 𝔸ᶠ[E]) := fun x ↦ algebraMap E 𝔸ᶠ[E] ∘ x
  have he : DenseRange e := DenseRange.piMap fun _ ↦
    FiniteAdeleRing.denseRange_algebraMap (R := 𝓞 E) (K := E)
  have hpre : e ⁻¹' (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) = V.lattice :=
    Set.ext (V.mem_finiteLattice_one_iff)
  rw [← hpre]
  exact subset_antisymm
    (closure_minimal (image_preimage_subset _ _) (V.isCompact_finiteLattice 1).isClosed)
    (he.subset_closure_image_preimage_of_isOpen (V.isOpen_finiteLattice 1))

/-- A rational vector belongs to the lattice of an adelic frame exactly when its Hermitian
pairings against the lattice are algebraic integers. -/
theorem mem_lattice_iff_forall_isIntegral_gram {z : ι → E} :
    z ∈ V.lattice ↔ ∀ y ∈ V.lattice, IsIntegral ℤ (star z ⬝ᵥ V.gram *ᵥ y) := by
  let e (x : ι → E) : ι → 𝔸ᶠ[E] := algebraMap E 𝔸ᶠ[E] ∘ x
  let f (u : ι → 𝔸ᶠ[E]) : 𝔸ᶠ[E] := V.finiteForm (e z) u
  have htest (y : ι → E) : f (e y) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ↔
      IsIntegral ℤ (star z ⬝ᵥ V.gram *ᵥ y) := by
    dsimp only [f, e]
    rw [V.finiteForm_algebraMap, FiniteAdeleRing.algebraMap_mem_integralAdeles_iff,
      RingHom.mem_range, IsIntegralClosure.isIntegral_iff (A := 𝓞 E)]
  constructor
  · intro hz y hy
    exact (htest y).1 (V.finiteForm_mem_integralAdeles 1
      ((V.mem_finiteLattice_one_iff z).2 hz) ((V.mem_finiteLattice_one_iff y).2 hy))
  · intro hz
    have hclosed : IsClosed (f ⁻¹' (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) :=
      (FiniteAdeleRing.isClosed_integralAdeles (R := 𝓞 E) (K := E)).preimage
        (V.continuous_finiteForm (e z))
    have hsub : e '' (V.lattice : Set (ι → E)) ⊆
        f ⁻¹' (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) := by
      rintro _ ⟨y, hy, rfl⟩
      exact (htest y).2 (hz y hy)
    rw [← V.mem_finiteLattice_one_iff]
    apply (V.mem_finiteLattice_iff_finiteForm 1 (e z)).2
    intro u hu
    have hu' : u ∈ closure (e '' (V.lattice : Set (ι → E))) :=
      V.closure_image_lattice.symm ▸ (hu : u ∈ (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])))
    exact star_mem_integralAdeles_iff.mp <| by
      rw [V.star_finiteForm]
      exact closure_minimal hsub hclosed hu'

/-- The rational lattice of an adelic frame is its own Hermitian dual. -/
theorem gramDual_lattice : V.gramDual V.lattice = V.lattice := by
  ext z
  rw [V.mem_gramDual_iff, V.mem_lattice_iff_forall_isIntegral_gram]
  simp only [gramForm_apply, RingHom.mem_range, IsIntegralClosure.isIntegral_iff (A := 𝓞 E)]

/-- An element of the absolute different clears a trace-dual vector of the rational lattice
of an adelic frame. No positivity hypothesis on the Hermitian form is needed. -/
theorem smul_mem_lattice_of_forall_trace_gram_mem {z : ι → E} {a : 𝓞 E}
    (ha : a ∈ differentIdeal ℤ (𝓞 E))
    (hz : ∀ y ∈ V.lattice, Algebra.trace ℚ E (star z ⬝ᵥ V.gram *ᵥ y) ∈ (algebraMap ℤ ℚ).range) :
    a • z ∈ V.lattice := by
  have ha' : ((complexConj E).restrictScalars ℚ) (algebraMap (𝓞 E) E a) ∈
      (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) :=
    ((complexConj E).restrictScalars ℚ).apply_mem_coeIdeal_differentIdeal_iff.mpr
      (FractionalIdeal.mem_coeIdeal_of_mem _ ha)
  have h : (algebraMap (𝓞 E) E a) • z ∈ V.gramDual V.lattice := by
    rw [V.gramDual_def]
    exact V.gramForm.smul_mem_dualSubmodule_of_forall_trace_mem
      (by simpa only [V.gramForm_apply] using hz) ha'
  rwa [algebraMap_smul E a z, V.gramDual_lattice] at h

end TauCeti.FramedHermitianSpace
