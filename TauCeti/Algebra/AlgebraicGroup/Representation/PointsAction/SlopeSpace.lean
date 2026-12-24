/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Existence
import TauCeti.RingTheory.Isocrystal.SlopeSpace.LocalField

/-!
# The slope decomposition of a representation

Let `G` be an affine group over a field `E`, let `L` be a field over `E` with an `E`-algebra
endomorphism `σ`, and let `b ∈ G(L)`. For a representation `V` of `G`, of any dimension, this file
studies the slope spaces of the `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of `L ⊗[E] V`
(`TauCeti.Comodule.semilinearEndOfPoint`).

Every representation is the union of its finite-dimensional subrepresentations, so the slope spaces
span as soon as they do so in finite dimension. There the Dieudonné–Manin theorem applies if `L` is
the fraction field of a complete discrete valuation ring with algebraically closed residue field of
positive characteristic, and `σ` fixes a uniformizer and lifts a nontrivial power of the Frobenius.
This is so if `L` is the completed maximal unramified extension `Breve E` of a nonarchimedean local
field `E`, of any characteristic, with its arithmetic Frobenius.

## Main results

* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite`: the slope spaces
  of a representation span if those of its finite-dimensional subrepresentations do.
* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top`: the slope spaces of a
  representation span, under the assumptions on `L` and `σ` just described.
* `TauCeti.MaxUnramifiedCompletion.isInternal_slopeSpace_semilinearEndOfPoint`: over `Breve E`, a
  representation is the internal direct sum of its slope spaces.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open IsLocalRing Module ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti

section Subcomodule

variable {E L H V : Type*} [Field E] [Field L] [Algebra E L] [Ring H] [Algebra E H]
  [Coalgebra E H] [AddCommMonoid V] [Module E V] [Comodule E H V] {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {π : L}

/-- **Reduction to finite-dimensional representations.** If the slope spaces of `b ∘ (σ ⊗ id)` span
`L ⊗[E] N` for every finite-dimensional subrepresentation `N` of `V`, then they span `L ⊗[E] V`. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite
    (h : ∀ N : Subcomodule E H V, Module.Finite E N →
      ⨆ q, (semilinearEndOfPoint N σ b).slopeSpace π q = ⊤) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace π q = ⊤ := by
  -- `V` is the union of its finite-dimensional subcomodules.
  let ι := {N : Subcomodule E H V // Module.Finite E N}
  refine LinearMap.iSup_slopeSpace_eq_top_of_iSup_range
    (Θ := fun N : ι ↦ semilinearEndOfPoint N.val σ b)
    (fun N ↦ (Subcomodule.subtype N.val).toLinearMap.baseChange L)
    (fun N ↦ baseChange_semilinearEndOfPoint σ (Subcomodule.subtype N.val) b) ?_
    fun N ↦ h N.val N.property
  refine (Submodule.eq_top_iff').2 fun x ↦ ?_
  induction x with
  | add x y hx hy => exact add_mem hx hy
  | tmul a v =>
    obtain ⟨N, hN, hv⟩ := Subcomodule.exists_finite_subcomodule_mem (R := E) (C := H) v
    exact Submodule.mem_iSup_of_mem (⟨N, hN⟩ : ι) ⟨a ⊗ₜ ⟨v, hv⟩, by simp⟩

end Subcomodule

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {E L H : Type*} [Field E] [Field L] [Algebra O L] [IsFractionRing O L] [Algebra E L]
  {σ : L →ₐ[E] L} [Ring H] [HopfAlgebra E H]

/-- **The slope spaces of a representation span.** Let `O` be a complete discrete valuation ring
with algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of `O`
which fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be
its extension to the fraction field `L`. If `σ` is linear over a subfield `E`, then for every
representation `V` of an affine group `G` over `E`, of any dimension, and every `b ∈ G(L)`, the
slope spaces of `b ∘ (σ ⊗ id)` span `L ⊗[E] V`. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V] (b : WithConv (H →ₐ[E] L)) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace (algebraMap O L π) q = ⊤ :=
  iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite fun _ _ ↦
    LinearMap.iSup_slopeSpace_eq_top hσ hf hφ hπ hφπ
      (semilinearEndOfPoint_injective σ.injective b)

end DiscreteValuationRing

namespace MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [Ring H] [HopfAlgebra E H]

/-- **The slope spaces of a representation over `Breve E` span**: for every representation `V` of an
affine group `G` over `E`, of any dimension, and every `b ∈ G(Breve E)`, the slope spaces of
`b ∘ (σ ⊗ id)` span `Breve E ⊗[E] V`. -/
theorem iSup_slopeSpace_semilinearEndOfPoint_eq_top {π : 𝒪[E]} (hπ : Irreducible π)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V]
    (b : WithConv (H →ₐ[E] Breve E)) :
    ⨆ q, (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q = ⊤ :=
  Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite fun _ _ ↦
    iSup_slopeSpace_eq_top hπ (Comodule.semilinearEndOfPoint_injective (frobenius E).injective b)

/-- **The slope decomposition of a representation over `Breve E`**: for every representation `V` of
an affine group `G` over `E`, of any dimension, and every `b ∈ G(Breve E)`, the space `Breve E ⊗[E]
V` is the internal direct sum of the slope spaces of `b ∘ (σ ⊗ id)`. -/
theorem isInternal_slopeSpace_semilinearEndOfPoint {π : 𝒪[E]} (hπ : Irreducible π)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V] (b : WithConv (H →ₐ[E] Breve E)) :
    DirectSum.IsInternal ((Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E)
      b).slopeSpace (algebraMap E (Breve E) π)) :=
  isInternal_slopeSpace hπ (iSup_slopeSpace_semilinearEndOfPoint_eq_top hπ V b)

end MaxUnramifiedCompletion

end TauCeti
