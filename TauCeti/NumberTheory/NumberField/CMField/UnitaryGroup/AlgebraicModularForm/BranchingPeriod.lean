/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.BlockPeriod
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight.Branching
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight

/-!
# Periods of the branching pairing

Let `V` be a definite hermitian space of rank `n` and `V'` a definite line. Algebraic modular forms
`ψ` on `V ⊕ V'` for the weight representation `ρ_{ν,e}` of `U(n + 1)^Φ` (read on the group of the
orthogonal sum through `TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`) restrict along
`h ↦ (h, u)` to functions on the adelic group of `V`. If a branching matrix `br` from `ν` to `κ₀`
has multiplicity one for the block inclusion and `A` pairs the coordinates of `κ₀` with those of
`μ'` invariantly, the period of such a restriction against a form `η` of weight `μ'` on `V` is a
constant, independent of `η`, `ψ`, `u` and the level, times the class integral of
`η(g) ⬝ᵥ A br ψ(g, u)`.

## Main definitions

* `TauCeti.DualWeylModule.WeylCoord.coordsDotProduct`: the linear form `v ↦ x ⬝ᵥ v` on Weyl
  coordinates.
* `TauCeti.CMType.blockSuccWeightRep`: `ρ_{ν,e}` on the group of `n` and one definite line.

## Main results

* `TauCeti.CMType.exists_eq_smul_of_intertwines_blockSuccWeightRep`: multiplicity one for
  `blockSuccWeightRep` restricted to `diag(z, 1)`.
* `TauCeti.FramedHermitianSpace.adelicFunction_coordsDotProduct_mulVec`: the adelic function of a
  form for the linear form `v ↦ (A c) ⬝ᵥ v`, for an invariant pairing `A`.
* `TauCeti.FramedHermitianSpace.exists_integral_mul_adelicFunction_blockSucc_eq_classIntegral`:
  the period formula.

## Attribution

Adapted from the field `exists_integral_eq` of `New.Exchange.IsBranchingPairing` and its proof in
`New.Exchange.exists_isBranchingPairing` (`src/New/Determinant/AuxiliaryForms/LastPath.lean`) of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
pairing matrix is built with the period clause; here the invariance of `A` and the multiplicity one
of `br` are hypotheses, and the period formula is the block-period formula
`TauCeti.FramedHermitianSpace.exists_integral_mul_adelicFunction_sumHom_eq_classIntegral`.
-/

public section

open MeasureTheory Matrix NumberField Representation

namespace TauCeti

namespace DualWeylModule.WeylCoord

variable {Φ : Type*} {N : Φ → ℕ} {μ : Φ → YoungDiagram} [Fintype Φ] [DecidableEq Φ]

/-- The linear form `v ↦ x ⬝ᵥ v` on the Weyl coordinate space, for a coordinate vector `x`. -/
noncomputable def coordsDotProduct (x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    WeylCoord N μ →ₗ[ℂ] ℂ where
  toFun v := x ⬝ᵥ v.coords
  map_add' v w := by simp [dotProduct_add]
  map_smul' c v := by simp [dotProduct_smul]

/-- `coordsDotProduct x v = x ⬝ᵥ v.coords`. -/
@[simp]
theorem coordsDotProduct_apply (x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) (v : WeylCoord N μ) :
    coordsDotProduct x v = x ⬝ᵥ v.coords :=
  (rfl)

end DualWeylModule.WeylCoord

/-- The weight representation `ρ_{ν,e}` of `U(n + 1)^Φ`, read on the archimedean group of the
orthogonal sum of `n` and one definite line through
`TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`. -/
noncomputable def CMType.blockSuccWeightRep {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [DecidableEq (InfinitePlace E)] (Φ : CMType E) (n : ℕ) (ν : InfinitePlace E → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] (e : InfinitePlace E → ℤ) :
    Representation ℂ (infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ)))
      (DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :=
  (Φ.schurWeightRep (n + 1) ν e).comp (infiniteAdelicUnitaryGroup.blockSuccEquiv E n).toMonoidHom

/-- `blockSuccWeightRep` acts through `blockSuccEquiv`. -/
@[simp]
theorem CMType.blockSuccWeightRep_apply {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [DecidableEq (InfinitePlace E)] (Φ : CMType E) (n : ℕ) (ν : InfinitePlace E → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] (e : InfinitePlace E → ℤ)
    (z : infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ))) :
    Φ.blockSuccWeightRep n ν e z =
      Φ.schurWeightRep (n + 1) ν e (infiniteAdelicUnitaryGroup.blockSuccEquiv E n z) :=
  (rfl)

/-- The weight representation `ρ_{ν,e}` read through `blockSuccEquiv` is continuous in the group
element. -/
theorem CMType.continuous_blockSuccWeightRep_apply {E : Type*} [Field E] [NumberField E]
    [IsCMField E] [DecidableEq (InfinitePlace E)] (Φ : CMType E) (n : ℕ)
    (ν : InfinitePlace E → YoungDiagram) [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))]
    (e : InfinitePlace E → ℤ) (w : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :
    Continuous fun z ↦ Φ.blockSuccWeightRep n ν e z w := by
  simpa only [CMType.blockSuccWeightRep_apply, Function.comp_def] using
    (Φ.continuous_schurWeightRep_apply (n + 1) ν e w).comp
      (map_continuous (infiniteAdelicUnitaryGroup.blockSuccEquiv E n))

/-- **Multiplicity one for `blockSuccWeightRep`.** If a branching matrix `br` has multiplicity
one for `glBlockSucc` on unitary matrices, every linear map intertwining
`z ↦ ρ_{ν,e}(diag(z, 1))` with `ρ_{κ₀,e}` is a multiple of the map with matrix `br` in
coordinates. -/
theorem CMType.exists_eq_smul_of_intertwines_blockSuccWeightRep {E : Type*} [Field E]
    [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)] (Φ : CMType E) {n : ℕ}
    {ν κ₀ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))]
    [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))] (e : InfinitePlace E → ℤ)
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    (hbr : ∀ T : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ,
      (∀ u : InfinitePlace E → unitaryGroup (Fin n) ℂ,
        T * (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc ℂ n (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
          (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e
            (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) →
      ∃ c : ℂ, T = c • br.map (Int.castRingHom ℂ))
    (T : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν →ₗ[ℂ]
      DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀)
    (hT : ∀ z w, T (Φ.blockSuccWeightRep n ν e (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1)) w) =
      Φ.schurWeightRep n κ₀ e z (T w)) :
    ∃ C : ℂ, T = C • ((DualWeylModule.WeylCoord.toCoords _ κ₀).symm.toLinearMap ∘ₗ
      Matrix.toLin' (br.map (Int.castRingHom ℂ)) ∘ₗ
        (DualWeylModule.WeylCoord.toCoords _ ν).toLinearMap) := by
  obtain ⟨C, hC⟩ := Φ.exists_coords_eq_smul_mulVec_of_intertwines e hbr T fun z w ↦ by
    simpa only [CMType.blockSuccWeightRep_apply] using hT z w
  exact ⟨C, LinearMap.ext fun w ↦ DualWeylModule.WeylCoord.ext (by simp [hC])⟩

namespace FramedHermitianSpace

open adelicUnitaryGroup DualWeylModule

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n : ℕ} (Φ : CMType E) (V : FramedHermitianSpace E (1 : Fin n → ℤˣ))
  (V' : FramedHermitianSpace E (1 : Unit → ℤˣ))
  {ν κ₀ μ' : InfinitePlace E → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]
  [∀ τ, DecidableEq (BoundedSSYT n (μ' τ))]

local notation "H" => infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)
local notation "Gf" => finiteAdelicUnitaryGroup E (Fin n)
local notation "K₀" => integralAdelicUnitaryGroup E (Fin n)
local notation "quotHaar" => V.rationalPoints.cutoffMeasure (prodHaar E 1 (haarProb H))

/-- Let `A` be an integer matrix whose pairing `v' ⬝ᵥ A w` of the coordinates of the Schur
representations of `μ'` (weight `e'`) and `κ₀` (weight `e`) is invariant under `GL_n(ℂ)` at every
place. Then the adelic function of `φ` for the weight representation of `μ'` and the linear form
`v ↦ (A c) ⬝ᵥ v` is `g ↦ (φ(g_f) A) ⬝ᵥ ρ_{κ₀}(g_∞) c`. -/
theorem adelicFunction_coordsDotProduct_mulVec (e e' : InfinitePlace E → ℤ)
    {A : Matrix (∀ τ, BoundedSSYT n (μ' τ)) (∀ τ, BoundedSSYT n (κ₀ τ)) ℤ}
    (hA : ∀ (g : InfinitePlace E → GL (Fin n) ℂ) (v' : (∀ τ, BoundedSSYT n (μ' τ)) → ℂ)
        (w : (∀ τ, BoundedSSYT n (κ₀ τ)) → ℂ),
      ((prodSchurRep (N := fun _ ↦ n) μ' e' g).val *ᵥ v') ⬝ᵥ
          A.map (Int.castRingHom ℂ) *ᵥ (prodSchurRep (N := fun _ ↦ n) κ₀ e g).val *ᵥ w =
        v' ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ w)
    (φ : Gf → WeylCoord (fun _ : InfinitePlace E ↦ n) μ')
    (c : WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀) (g : adelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    adelicFunction (Φ.schurWeightRep n μ' e')
        (WeylCoord.coordsDotProduct (A.map (Int.castRingHom ℂ) *ᵥ c.coords)) φ g =
      ((φ (finitePart E 1 g)).coords ᵥ* A.map (Int.castRingHom ℂ)) ⬝ᵥ
        (Φ.schurWeightRep n κ₀ e (infinitePart E 1 g) c).coords := by
  -- `A` is invariant under the two weight representations; apply this at `g_∞⁻¹`.
  have hinv (x : H) (v' : WeylCoord (fun _ : InfinitePlace E ↦ n) μ')
      (w : WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀) :
      (Φ.schurWeightRep n μ' e' x v').coords ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ
          (Φ.schurWeightRep n κ₀ e x w).coords =
        v'.coords ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ w.coords := by
    rw [CMType.coords_schurWeightRep_apply, CMType.coords_schurWeightRep_apply]
    exact hA _ _ _
  have h := hinv (infinitePart E 1 g)⁻¹ (φ (finitePart E 1 g))
    (Φ.schurWeightRep n κ₀ e (infinitePart E 1 g) c)
  rw [Representation.inv_self_apply] at h
  simp only [adelicFunction_apply, WeylCoord.coordsDotProduct_apply, ← dotProduct_mulVec]
  rw [dotProduct_comm]
  exact h

/-- **Periods of the branching pairing.** Let `A` be an integer matrix whose pairing of the
coordinates of the Schur representations of `μ'` (weight `e'`) and `κ₀` (weight `e`) is invariant
under `GL_n(ℂ)` at every place, and `br` a branching matrix from `ν` to `κ₀` with multiplicity one
for `glBlockSucc` on unitary matrices. For a linear form `ℓ` and Weyl coordinates `c` there is `C`
such that for all algebraic modular forms `η` of weight `μ'` on `V` and `ψ` of weight
`blockSuccWeightRep n ν e` on `V ⊕ V'`, every finite point `u` of `U(V')` and every unitary level
`K`, the period over `[U(V)]` of the adelic function of `η` for `v ↦ (A c) ⬝ᵥ v` against that of
`ψ` for `ℓ` along `h ↦ (h, u)` is `C / [K₀ : K]` times the class integral of
`g ↦ η(g) ⬝ᵥ A br ψ(g, u)`. -/
theorem exists_integral_mul_adelicFunction_blockSucc_eq_classIntegral
    (e e' : InfinitePlace E → ℤ)
    {A : Matrix (∀ τ, BoundedSSYT n (μ' τ)) (∀ τ, BoundedSSYT n (κ₀ τ)) ℤ}
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    (hA : ∀ (g : InfinitePlace E → GL (Fin n) ℂ) (v' : (∀ τ, BoundedSSYT n (μ' τ)) → ℂ)
        (w : (∀ τ, BoundedSSYT n (κ₀ τ)) → ℂ),
      ((prodSchurRep (N := fun _ ↦ n) μ' e' g).val *ᵥ v') ⬝ᵥ
          A.map (Int.castRingHom ℂ) *ᵥ (prodSchurRep (N := fun _ ↦ n) κ₀ e g).val *ᵥ w =
        v' ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ w)
    (hbr : ∀ T : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ,
      (∀ u : InfinitePlace E → unitaryGroup (Fin n) ℂ,
        T * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc ℂ n (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
          (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e
            (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) →
      ∃ c : ℂ, T = c • br.map (Int.castRingHom ℂ))
    (ℓ : WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν →ₗ[ℂ] ℂ)
    (c : WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀) :
    ∃ C : ℂ, ∀ {η : coindV V.finiteRationalEmbedding
        (V.coefficientRep (Φ.schurWeightRep n μ' e'))},
      η ∈ V.algebraicModularForms (Φ.schurWeightRep n μ' e') →
      ∀ {ψ : coindV (V.sum V').finiteRationalEmbedding
        ((V.sum V').coefficientRep (Φ.blockSuccWeightRep n ν e))},
      ψ ∈ (V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e) →
      ∀ (u : finiteAdelicUnitaryGroup E Unit) {K : Subgroup Gf}, IsUnitaryLevel K →
      ∫ h, adelicFunction (Φ.schurWeightRep n μ' e')
          (WeylCoord.coordsDotProduct (A.map (Int.castRingHom ℂ) *ᵥ c.coords)) η.val h *
          adelicFunction (Φ.blockSuccWeightRep n ν e) ℓ ψ.val
            (sumHom E 1 1 (h, ofFinite E 1 u)) ∂quotHaar =
        C / K.relIndex K₀ * classIntegral V.finiteRationalPoints K fun g ↦
          (η.val g).coords ⬝ᵥ (A * br).map (Int.castRingHom ℂ) *ᵥ
            (ψ.val (finiteAdelicUnitaryGroup.sumHom E (Fin n) Unit (g, u))).coords := by
  -- The two weight representations, as continuous representations.
  let ρc := (Φ.blockSuccWeightRep n ν e).toContRepresentation
  have hρ (w : WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) : Continuous fun z ↦ ρc z w := by
    simpa only [ρc, Representation.toContRepresentation_apply]
      using Φ.continuous_blockSuccWeightRep_apply n ν e w
  let πc := (Φ.schurWeightRep n κ₀ e).toContRepresentation
  have hπ (w : WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀) : Continuous fun z ↦ πc z w := by
    simpa only [πc, Representation.toContRepresentation_apply]
      using Φ.continuous_schurWeightRep_apply n κ₀ e w
  -- The branching map `br` on coordinates, and its multiplicity one.
  let brL : WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν →ₗ[ℂ]
      WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀ :=
    (WeylCoord.toCoords _ κ₀).symm.toLinearMap ∘ₗ Matrix.toLin' (br.map (Int.castRingHom ℂ)) ∘ₗ
      (WeylCoord.toCoords _ ν).toLinearMap
  have hbrL (w : WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :
      (brL w).coords = br.map (Int.castRingHom ℂ) *ᵥ w.coords := by
    simp [brL]
  have hmult (T : WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν →ₗ[ℂ]
      WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀)
      (hT : ∀ z w, T (ρc (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1)) w) = πc z (T w)) :
      ∃ C : ℂ, T = C • brL :=
    Φ.exists_eq_smul_of_intertwines_blockSuccWeightRep e hbr T fun z w ↦ by
      simpa only [ρc, πc, Representation.toContRepresentation_apply] using hT z w
  obtain ⟨C, hC⟩ := V.exists_integral_mul_adelicFunction_sumHom_eq_classIntegral V' ρc hρ πc hπ
    hmult ℓ c
  have hρc : ρc.toRepresentation = Φ.blockSuccWeightRep n ν e :=
    Representation.toContRepresentation_toRepresentation _
  rw [hρc] at hC
  refine ⟨C, fun {η} hη {ψ} hψ u K hK ↦ ?_⟩
  -- The adelic function of `η` is `g ↦ L_g(π(g_∞) c)` for `L_g(w) = η(g_f) ⬝ᵥ A w`.
  let L (g : Gf) : WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀ →ₗ[ℂ] ℂ :=
    WeylCoord.coordsDotProduct ((η.val g).coords ᵥ* A.map (Int.castRingHom ℂ))
  have hΦL (g : adelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
      adelicFunction (Φ.schurWeightRep n μ' e')
          (WeylCoord.coordsDotProduct (A.map (Int.castRingHom ℂ) *ᵥ c.coords)) η.val g =
        L (finitePart E 1 g) (πc (infinitePart E 1 g) c) := by
    simpa only [L, WeylCoord.coordsDotProduct_apply, πc,
      Representation.toContRepresentation_apply]
      using adelicFunction_coordsDotProduct_mulVec Φ e e' hA η.val c g
  have hΦ := V.isAutomorphicFunction_adelicFunction (ρ := Φ.schurWeightRep n μ' e')
    (L := WeylCoord.coordsDotProduct (A.map (Int.castRingHom ℂ) *ᵥ c.coords))
    (fun w ↦ (LinearMap.continuous_of_finiteDimensional _).comp
      (Φ.continuous_schurWeightRep_apply n μ' e' w)) hη
  obtain ⟨U, hU⟩ := (V.mem_algebraicModularForms_iff _).1 hη
  rw [hC hψ u hΦ hΦL U.isOpen
    (fun g k hk ↦ by rw [adelicFunction_mul_ofFinite]; simp only [hU k hk]) hK]
  congr 2
  funext g
  simp only [L, WeylCoord.coordsDotProduct_apply, hbrL, Matrix.map_mul, ← mulVec_mulVec,
    dotProduct_mulVec]

end FramedHermitianSpace

end TauCeti
