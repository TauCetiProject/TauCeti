/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Analysis.Normed.Ring.IntegralScalars
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation.IntegralOn

/-!
# The lattice of integral algebraic modular forms

Let `E` be a CM field with a CM type `Φ`, and let `j : ℂ → F` be an embedding into an ultrametric
normed field over `ℚ_[p]`, with valuation ring `𝒪 = {z | ‖j z‖ ≤ 1}`. Consider the algebraic modular
forms of a weight `(μ, e)` and an open level with a character, on the standard definite hermitian
space of `E`. The integral ones are a full lattice in this complex space. Hence they are a finitely
generated `𝒪`-module, which is free because `𝒪` is a valuation ring
(`Submodule.IsLattice.free_of_valuationRing`). Each of their `𝒪`-bases is a complex basis of the
space of forms (`Module.Basis.extendOfIsFullLattice`), and their rank is its dimension
(`Submodule.IsFullLattice.finrank_eq`).

For the proof, the level is intersected with the group of integral points. The smaller level has
finitely many classes, and a form is integral exactly when the finitely many coordinates of its
values at integral representatives of these classes lie in `𝒪`.

## Main results

* `TauCeti.CMType.isFullLattice_integralFormsOfLevel`: the integral forms of an open level are a
  full lattice in the space of forms.
* `TauCeti.CMType.isFullLattice_integralFormsOfLevel_of_finiteDimensional`: the integral forms of
  any finite-dimensional level are a full lattice in the space of forms.
* `TauCeti.CMType.exists_smul_mem_integralFormsOfLevel_maximal`: every nonzero algebraic modular
  form of a level `(K, χ)` scales to a maximal gauge-integral form.

## Provenance

`TauCeti.CMType.exists_smul_mem_integralFormsOfLevel_maximal` is adapted from
`New.DescentPair.exists_smul_mem_integralForms_maximal` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {F : Type*} [NormedField F] [IsUltrametricDist F]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
  {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e
local notation "Classes" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n)))

/-- Integrality of a form does not depend on its level: a form of level `(K, χ)` is integral
exactly when it is integral as a form of another level `(L, ψ)`. -/
theorem inclusion_mem_integralFormsOfLevel_iff {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    {χ : K →* ℂ} {ψ : L →* ℂ}
    (hle : (X).algebraicModularFormsOfLevel ρ K χ ≤ (X).algebraicModularFormsOfLevel ρ L ψ)
    {φ : (X).algebraicModularFormsOfLevel ρ K χ} :
    Submodule.inclusion hle φ ∈ Φ.integralFormsOfLevel μ e p j L ψ ↔
      φ ∈ Φ.integralFormsOfLevel μ e p j K χ := by
  simp only [mem_integralFormsOfLevel, Submodule.coe_inclusion]

/-- **The integral forms of an open level are a full lattice** in the complex space of forms of the
level. -/
theorem isFullLattice_integralFormsOfLevel
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) (χ : K →* ℂ) :
    Submodule.IsFullLattice (V := (X).algebraicModularFormsOfLevel ρ K χ) ℂ
      (Φ.integralFormsOfLevel μ e p j K χ) := by
  -- Pass to the level `L` of the integral points of `K`, which has finitely many classes.
  let L := K ⊓ integralAdelicUnitaryGroup E (Fin n)
  have hL : IsUnitaryLevel L := ⟨inf_le_right, hK.inter (isOpen_integralAdelicUnitaryGroup E _)⟩
  have hfin := (hL.hasFiniteType_finiteRationalPoints X).finite_doubleCoset
  obtain ⟨c, hc, hcp⟩ := (X).exists_rep_mem_integralOn L (Set.finite_range fun τ ↦
    (j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))).padicPrime p)
  have hle : (X).algebraicModularFormsOfLevel ρ K χ ≤
      (X).algebraicModularFormsOfLevel ρ L (χ.comp (Subgroup.inclusion inf_le_left)) :=
    (X).algebraicModularFormsOfLevel_mono ρ inf_le_left χ
  -- The coordinates of the values of a form at the representatives.
  let f : (X).algebraicModularFormsOfLevel ρ K χ →ₗ[ℂ]
      (Classes L × (∀ τ, BoundedSSYT n (μ τ)) → ℂ) :=
    { toFun φ a := (φ.val.val (c a.1)).coords a.2
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hf : Function.Injective f := fun φ ψ h ↦ Submodule.inclusion_injective hle <|
    (X).algebraicModularFormsOfLevel_ext ρ c hc fun q ↦
      WeylCoord.ext (funext fun A ↦ congrFun h (q, A))
  convert Submodule.isFullLattice_comap_of_valuationRing
    (W := (X).algebraicModularFormsOfLevel ρ K χ)
    (coordinateIntegralSubmodule j (Pi.basisFun ℂ _)) f hf using 1
  -- Integrality is tested at the smaller level `L`, on the coordinates at the representatives.
  ext φ
  have hLp : L ≤ integralOn E (Fin n) (Set.range fun τ ↦
      (j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))).padicPrime p) :=
    hL.le_integralAdelicUnitaryGroup.trans (integralAdelicUnitaryGroup_le_integralOn _)
  rw [← Φ.inclusion_mem_integralFormsOfLevel_iff μ e p j hle,
    Φ.mem_integralFormsOfLevel_iff_forall_rep μ e p j hLp hc hcp, Submodule.mem_comap,
    LinearMap.restrictScalars_apply, mem_coordinateIntegralSubmodule, isCoordinateIntegralAt_def,
    Prod.forall]
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_repr,
    RingHom.mem_integralScalarSubring, Submodule.coe_inclusion]

/-- **The integral forms of a finite-dimensional level are a full lattice** in the complex space of
forms of the level. -/
theorem isFullLattice_integralFormsOfLevel_of_finiteDimensional (χ : K →* ℂ)
    [FiniteDimensional ℂ ((X).algebraicModularFormsOfLevel ρ K χ)] :
    Submodule.IsFullLattice (V := (X).algebraicModularFormsOfLevel ρ K χ) ℂ
      (Φ.integralFormsOfLevel μ e p j K χ) := by
  have hdir : Directed (· ≤ ·) fun L : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)) ↦
      (X).algebraicModularFormsOfLevel ρ L.toSubgroup 1 := fun L₁ L₂ ↦
    ⟨L₁ ⊓ L₂,
      by simpa only [MonoidHom.one_comp] using
        (X).algebraicModularFormsOfLevel_mono ρ (inf_le_left : L₁ ⊓ L₂ ≤ L₁) 1,
      by simpa only [MonoidHom.one_comp] using
        (X).algebraicModularFormsOfLevel_mono ρ (inf_le_right : L₁ ⊓ L₂ ≤ L₂) 1⟩
  obtain ⟨L₀, hle⟩ := Submodule.FG.exists_le_of_le_iSup hdir
    ((Submodule.fg_iff_finiteDimensional ((X).algebraicModularFormsOfLevel ρ K χ)).2 inferInstance)
    fun φ hφ ↦ by
      obtain ⟨L, hL, hφL⟩ := ((X).mem_algebraicModularForms_iff_exists_isUnitaryLevel ρ).1
        (((X).mem_algebraicModularFormsOfLevel_iff ρ).1 hφ).1
      exact Submodule.mem_iSup_of_mem ⟨L, hL.isOpen⟩ hφL
  have := Φ.isFullLattice_integralFormsOfLevel μ e p j L₀.isOpen 1
  convert Submodule.isFullLattice_comap_of_valuationRing
    (V := (X).algebraicModularFormsOfLevel ρ L₀.toSubgroup 1)
    (W := (X).algebraicModularFormsOfLevel ρ K χ)
    (Φ.integralFormsOfLevel μ e p j L₀.toSubgroup 1) (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle) using 1
  ext φ
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply,
    Φ.inclusion_mem_integralFormsOfLevel_iff μ e p j hle]

/-- Every nonzero algebraic modular form of a level `(K, χ)` can be scaled to a maximal
gauge-integral form: there is `c ≠ 0` such that `c • φ` is integral at `j`, and `α • c • φ` is
integral at `j` only when `‖j α‖ ≤ 1`. -/
theorem exists_smul_mem_integralFormsOfLevel_maximal (χ : K →* ℂ)
    {φ : (X).algebraicModularFormsOfLevel ρ K χ} (hφ : φ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c • φ ∈ Φ.integralFormsOfLevel μ e p j K χ ∧
      ∀ α : ℂ, α • c • φ ∈ Φ.integralFormsOfLevel μ e p j K χ → ‖j α‖ ≤ 1 := by
  obtain ⟨L, hL, hφL⟩ := ((X).mem_algebraicModularForms_iff_exists_isUnitaryLevel ρ).1
    (((X).mem_algebraicModularFormsOfLevel_iff ρ).1 φ.property).1
  have := Φ.isFullLattice_integralFormsOfLevel μ e p j hL.isOpen 1
  let φL : (X).algebraicModularFormsOfLevel ρ L 1 := ⟨φ.val, hφL⟩
  have hφL0 : φL ≠ 0 := fun h ↦ hφ (Subtype.ext <| by
    have := congrArg Subtype.val h
    simpa [φL] using this)
  obtain ⟨c, hc0, hc, hmax⟩ := j.exists_smul_mem_isFullLattice_maximal
    (V := (X).algebraicModularFormsOfLevel ρ L 1) (Φ.integralFormsOfLevel μ e p j L 1) hφL0
  refine ⟨c, hc0, ?_, fun α hα ↦ hmax α ?_⟩
  · simpa only [mem_integralFormsOfLevel, SetLike.val_smul, φL] using
      (mem_integralFormsOfLevel ..).1 hc
  · simpa only [mem_integralFormsOfLevel, SetLike.val_smul, φL] using
      (mem_integralFormsOfLevel ..).1 hα

end TauCeti.CMType
