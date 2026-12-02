/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.RepresentationTheory.Coinduced.Integral.Level
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# Local integrality of algebraic modular forms of character level

In a basis of the coefficient space, local integrality means that the coordinates of each
transported value lie in the valuation ring of the chosen embedding. For a character level,
one can reduce this test to double coset representatives once the combined level and character
action has integral matrix entries. No freeness condition on the level is needed.

This is the coordinate integrality test used in `New.Data.mem_integralVectors_targetLattice` in
`New/Reduction/IntegralTargetForms.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`).
-/

public section

open Matrix NumberField Representation

namespace TauCeti.FramedHermitianSpace

/-- Let the local coefficient action restrict to the inducing action at the rational points.
If the character times the inverse conjugated level action has integral coefficients in `b`,
a form is integral at the shifted base point `a` exactly when the transported values at the
class representatives have integral coordinates in `b`. -/
theorem mem_coindIntegralAt_iff_forall_norm_repr_le_one
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W}
    (σ : Representation ℂ (finiteAdelicUnitaryGroup E ι) W)
    (hσ : σ.comp V.finiteRationalEmbedding = V.coefficientRep ρ)
    (p : PrimePadicIso) {I : Type*} (b : Module.Basis I ℂ W)
    (a : finiteAdelicUnitaryGroup E ι) {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {χ : K →* ℂ}
    (hK : ∀ (u : K) i j, ‖p.iso (b.repr (χ u • σ (a⁻¹ * (u : _)⁻¹ * a) (b j)) i)‖ ≤ 1)
    (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K →
      finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints K (c q) = q)
    (f : V.algebraicModularFormsOfLevel ρ K χ) :
    f.val ∈ σ.coindIntegralAt (Submodule.span p.integers (Set.range b)) a ↔
      ∀ q i, ‖p.iso (b.repr (σ (c q * a)⁻¹ (f.val.val (c q))) i)‖ ≤ 1 := by
  -- Put the representative index in the form used for the coinduced representation.
  revert c
  rw [V.finiteRationalPoints_def]
  intro c hc
  let S : Submodule p.integers W := Submodule.span p.integers (Set.range b)
  have hcoord (v : W) : v ∈ S ↔ ∀ i, ‖p.iso (b.repr v i)‖ ≤ 1 := by
    simpa only [S, Algebra.coe_algebraMap_ofSubsemiring, Subtype.range_coe_subtype,
      Set.mem_ofPred_eq, PrimePadicIso.mem_integers] using
        b.mem_span_range_iff_forall_repr_mem (A := p.integers) v
  have hmaps (u : K) : Set.MapsTo (fun v ↦ χ u • σ (a⁻¹ * (u : _)⁻¹ * a) v) (S : Set W) S := by
    let L := ((χ u) • σ (a⁻¹ * (u : finiteAdelicUnitaryGroup E ι)⁻¹ * a)).restrictScalars p.integers
    have hl : S ≤ S.comap L := Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun j ↦
      (hcoord _).mpr (fun i ↦ hK u i j)
    exact fun _ hv ↦ hl hv
  have hf := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp f.property
  rw [σ.mem_coindIntegralAt_iff_forall_representative hσ S a hmaps c hc
    (mem_weightSpace_coind_comp_subtype_iff.mpr hf.2)]
  simp only [hcoord]

end TauCeti.FramedHermitianSpace
