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

Rational vectors in a finite point lattice are dense in that point lattice. Thus the finite
Hermitian self-duality criterion descends to the rational lattice: integral pairings with its
rational vectors already test membership. Multiplying a vector of the rational trace dual by
any element of the absolute different puts it in the original lattice. This is the denominator
bound needed when applying Euclidean transference to these lattices.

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
  have hopen : IsOpen (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) := by
    let A := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E])
    have heq : (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) =
        ⋂ i, (fun u ↦ (A *ᵥ u) i) ⁻¹' (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) := by
      ext u
      simp only [SetLike.mem_coe, V.mem_finiteLattice_iff, mem_iInter, mem_preimage,
        OneMemClass.coe_one, mul_one, A]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (FiniteAdeleRing.isOpen_integralAdeles (R := 𝓞 E) (K := E)).preimage
        ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id))
  have hpre : e ⁻¹' (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) = V.lattice :=
    Set.ext (V.mem_finiteLattice_one_iff)
  rw [← hpre]
  exact subset_antisymm
    (closure_minimal (image_preimage_subset _ _) (V.isCompact_finiteLattice 1).isClosed)
    (he.subset_closure_image_preimage_of_isOpen hopen)

/-- A rational vector belongs to the lattice of an adelic frame exactly when its Hermitian
pairings against the lattice are algebraic integers. -/
theorem mem_lattice_iff_forall_isIntegral_gram {z : ι → E} :
    z ∈ V.lattice ↔ ∀ y ∈ V.lattice, IsIntegral ℤ (star z ⬝ᵥ V.gram *ᵥ y) := by
  let e (x : ι → E) : ι → 𝔸ᶠ[E] := algebraMap E 𝔸ᶠ[E] ∘ x
  let f (u : ι → 𝔸ᶠ[E]) : 𝔸ᶠ[E] := V.finiteForm (e z) u
  have hpair (y : ι → E) :
      f (e y) = algebraMap E 𝔸ᶠ[E] (star z ⬝ᵥ V.gram *ᵥ y) := by
    dsimp only [f, e]
    rw [V.finiteForm_def, RingHom.map_dotProduct]
    congr 1
    · funext i
      exact (algebraMap_star_comm (A := 𝔸ᶠ[E]) (z i)).symm
    · exact (funext fun i ↦ RingHom.map_mulVec _ _ _ i).symm
  have htest (y : ι → E) : f (e y) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ↔
      IsIntegral ℤ (star z ⬝ᵥ V.gram *ᵥ y) := by
    rw [hpair, FiniteAdeleRing.algebraMap_mem_integralAdeles_iff,
      IsIntegralClosure.isIntegral_iff (A := 𝓞 E)]
    rfl
  constructor
  · intro hz y hy
    exact (htest y).1 (V.finiteForm_mem_integralAdeles 1
      ((V.mem_finiteLattice_one_iff z).2 hz) ((V.mem_finiteLattice_one_iff y).2 hy))
  · intro hz
    have hf : Continuous f := by
      simp only [f, V.finiteForm_def]
      fun_prop
    have hclosed : IsClosed (f ⁻¹' (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) :=
      (FiniteAdeleRing.isClosed_integralAdeles (R := 𝓞 E) (K := E)).preimage hf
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

/-- An element of the absolute different clears a trace-dual vector of the rational lattice
of an adelic frame. No positivity hypothesis on the Hermitian form is needed. -/
theorem smul_mem_lattice_of_forall_trace_gram_mem {z : ι → E} {a : 𝓞 E}
    (ha : a ∈ differentIdeal ℤ (𝓞 E))
    (hz : ∀ y ∈ V.lattice, Algebra.trace ℚ E (star z ⬝ᵥ V.gram *ᵥ y) ∈ (algebraMap ℤ ℚ).range) :
    a • z ∈ V.lattice := by
  let σ : E ≃ₐ[ℚ] E := (complexConj E).restrictScalars ℚ
  let B := Matrix.toLinearMapₛₗ₂' E (starRingEnd E) (RingHom.id E) V.gram
  have hB (x y : ι → E) : B x y = star x ⬝ᵥ V.gram *ᵥ y := by
    simp only [B, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum,
      starRingEnd_apply, RingHom.id_apply, smul_eq_mul, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (y _)]
  have hσ (r : 𝓞 E) : starRingEnd E (algebraMap (𝓞 E) E r) ∈ (1 : Submodule (𝓞 E) E) :=
    Submodule.mem_one.mpr ⟨galRestrict ℤ ℚ E (𝓞 E) σ r, algebraMap_galRestrict_apply ℤ σ r⟩
  have ha' : starRingEnd E (algebraMap (𝓞 E) E a) ∈
      (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨galRestrict ℤ ℚ E (𝓞 E) σ a,
      galRestrict_apply_mem_differentIdeal_iff.mpr ha, algebraMap_galRestrict_apply ℤ σ a⟩
  have h := B.smul_mem_dualSubmodule_of_forall_trace_mem (hσ := hσ)
    (L := V.lattice) (x := z) (by simpa only [hB] using hz) ha'
  rw [algebraMap_smul E a z] at h
  refine V.mem_lattice_iff_forall_isIntegral_gram.2 fun y hy ↦ ?_
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (LinearMap.mem_dualSubmodule.mp h y hy)
  rw [← hB, ← hr]
  exact r.isIntegral_coe

end TauCeti.FramedHermitianSpace
