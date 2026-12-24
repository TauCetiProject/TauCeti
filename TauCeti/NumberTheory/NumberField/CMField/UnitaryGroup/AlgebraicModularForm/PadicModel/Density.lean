/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.PadicModel.Basic
public import TauCeti.GroupTheory.DoubleCoset.DeltaForm.TwistedModel
public import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Density
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.Instances.Matrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# Density for algebraic modular forms with varying weights

`CMType.ofFun_twistedModel_splitValues_mem_closure_span` shows that the twisted model of the
split p-adic values of a form is a uniform limit of linear combinations of twisted models of
forms whose weights are free up to a given bound at the selected places. It applies when
elements of the compact open level with trivial components at those places fix the form and
belong to the kernel of the level character. This approximation is used for congruences between
forms of different weights. The argument bounds the weight factor at the other places and
approximates the selected p-adic weight factor by free matrix coefficients.

Adapted from `src/Lib/GaloisRep/Main/SplitCase.lean` and the weight congruence modules of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026
Anthropic, PBC).
-/

public section

noncomputable section

section

open Matrix NumberField Representation TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ ≃+* F) (P : InfinitePlace E → Prop) [DecidablePred P]
  (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)

/-- **Twisted models of `p`-adic equivariant functions from those of forms.** Let `θ'` be a
character of `K` trivial on an open subgroup `U ≤ K`. If the span of `D` contains the twisted
models of all forms of level `(K, θ')` and of the weight with diagrams `ν` at the places with `P`
and `μ` at the others, then it contains the twisted model of every function of type `j ∘ θ'`
equivariant for the rational points through the Kronecker product of the `p`-adic weights of `ν`
and `μ`. -/
theorem twistedModel_mem_span_of_forms {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (θ' : K →* ℂ) (U : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n))) (hUK : ∀ u ∈ U, u ∈ K)
    (hθ' : ∀ u : K, (u : finiteAdelicUnitaryGroup E (Fin n)) ∈ U → θ' u = 1)
    (ν : {τ // P τ} → YoungDiagram) [∀ τ, DecidableEq (BoundedSSYT n (ν τ))]
    [∀ τ, DecidableEq (BoundedSSYT n (Function.extend Subtype.val ν μ τ))] {ι₁ : Type*}
    {D : Set (finiteAdelicUnitaryGroup E (Fin n) ×
      (ι₁ × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)}
    (M : Matrix (ι₁ × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
      ((∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)
    (hD : ∀ ψ ∈ (X).algebraicModularFormsOfLevel
        (Φ.schurWeightRep n (Function.extend Subtype.val ν μ) e) K θ',
      (Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ)).twistedModel
        (Φ.padicWeightRepOn p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)) M
        (fun g y ↦ j ((ψ.val g).coords ((combineCoordEquiv P n ν μ).symm y))) ∈
        Submodule.span F D)
    (φ' : finiteAdelicUnitaryGroup E (Fin n) →
      (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)
    (hφ' : ∀ (γ : (X).finiteRationalPoints) g (u : K),
      φ' (γ * g * u) = (j.toMonoidHom.comp θ') u •
      (((Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ) γ).val ⊗ₖ
        (Φ.padicWeightRepOn p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ) γ).val) *ᵥ
          φ' g)) :
    (Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ)).twistedModel
      (Φ.padicWeightRepOn p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)) M φ' ∈
      Submodule.span F D := by
  have hψ := Φ.weylCoordOfPadic_mem_algebraicModularFormsOfLevel p j P ν μ e θ' U hUK hθ' φ'
    fun γ g u ↦ hφ' ⟨_, (X).finiteRationalPoints_def ▸ ⟨γ, rfl⟩⟩ g u
  convert hD _ hψ using 2
  ext g y
  rw [RingEquiv.coords_weylCoordOfPadic, Equiv.apply_symm_apply]

end TauCeti.CMType

end

section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

local notation "G" => finiteAdelicUnitaryGroup E (Fin n)

variable {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  [DecidableEq (NumberField.InfinitePlace E)] (Φ : CMType E) (j : ℂ →+* F)

/-- The matrices of a `p`-adic weight depend continuously on the point. -/
theorem CMType.continuous_coe_padicWeightRepOn (Q : InfinitePlace E → Prop) [DecidablePred Q]
    (ν : {τ // Q τ} → YoungDiagram) (e : {τ // Q τ} → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (ν τ))] :
    Continuous fun g : G ↦ (Φ.padicWeightRepOn p j Q ν e g).val := by
  simp only [CMType.padicWeightRepOn_apply]
  exact (continuous_coe_prodSchurRep _ _).comp (continuous_padicComponents p _)

/-- **The off-factor twist is bounded.** For a compact subgroup `K`, a character `θ'` of `K` trivial
on an open subgroup `U` and a point `c`, the entries of `j (θ' u) • ρ (c u)⁻¹` for a `p`-adic
weight `ρ` are bounded on `K`. -/
theorem CMType.exists_bound_character_mul_padicWeightRepOn
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) (θ' : K →* ℂ)
    (U : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)))
    (hθ' : ∀ u : K, (u : finiteAdelicUnitaryGroup E (Fin n)) ∈ U → θ' u = 1)
    (Q : InfinitePlace E → Prop) [DecidablePred Q] (ν : {τ // Q τ} → YoungDiagram)
    (e : {τ // Q τ} → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (ν τ))]
    (c : finiteAdelicUnitaryGroup E (Fin n)) :
    ∃ B : ℝ, ∀ (u : K) (i y : ∀ τ : {τ // Q τ}, BoundedSSYT n (ν τ)),
      ‖j (θ' u) * (Φ.padicWeightRepOn p j Q ν e (c * (u : G))⁻¹).val i y‖ ≤ B := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hθc := θ'.continuous_comp_of_openSubgroup U hθ' j
  have hρ : Continuous fun u : K ↦
      (Φ.padicWeightRepOn p j Q ν e (c * (u : G))⁻¹).val :=
    (Φ.continuous_coe_padicWeightRepOn p j Q ν e).comp
      (continuous_const.mul continuous_subtypeVal).inv
  let f (u : K) (i y : ∀ τ : {τ // Q τ}, BoundedSSYT n (ν τ)) :=
    j (θ' u) * (Φ.padicWeightRepOn p j Q ν e (c * (u : G))⁻¹).val i y
  have hf : Continuous f := continuous_pi fun i ↦ continuous_pi fun y ↦
    hθc.mul (hρ.matrix_elem i y)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun u i y ↦ (norm_le_pi_norm (f u i) y).trans
    ((norm_le_pi_norm (f u) i).trans (hB u (Set.mem_univ u)))⟩

end TauCeti

end

section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F) (P : InfinitePlace E → Prop) [DecidablePred P]
  (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ ν : YoungDiagram, DecidableEq (BoundedSSYT n ν)]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "G" => finiteAdelicUnitaryGroup E (Fin n)
local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))

/-- The transformed value factors through the p-adic components at the places selected by `P`. -/
private theorem factorsThrough_padicWeightRepOn_kronecker_one_mulVec_splitValues
    {K : Subgroup G} (θ' : K →* ℂ)
    {φ : Representation.coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ e))}
    (h_fix : ∀ d : K, padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 →
      (∀ g : G, φ (g * (d : G)) = φ g) ∧ θ' d = 1)
    (c : G)
    (y : (∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) :
    Function.FactorsThrough (fun u : K ↦
      (((Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ) (c * (u : G))⁻¹).val ⊗ₖ
        (1 : Matrix (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
          (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)) *ᵥ
        ((j.toMonoidHom.comp θ') u⁻¹ • Φ.splitValues μ e j P φ (c * (u : G)))) y)
      (fun u : K ↦ padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u : G))⁻¹) := by
  intro u u' huu'
  have huu : padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u : G))⁻¹ =
      padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u' : G))⁻¹ := huu'
  set d := u⁻¹ * u' with hd_def
  have hu' : u' = u * d := by simp [d]
  have hd : padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 := by
    have : (d : G) = (c * (u : G))⁻¹ * ((c * (u' : G))⁻¹)⁻¹ := by
      simp [d, mul_assoc]
    rw [this, map_mul, huu, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨hφd, hθd⟩ := h_fix d hd
  clear_value d
  subst hu'
  have h₁ : Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ)
      (c * ((u * d : K) : G))⁻¹ =
      Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ) (c * (u : G))⁻¹ := by
    simp only [padicWeightRepOn_apply, huu]
  have h₂ : θ' (u * d)⁻¹ = θ' u⁻¹ := by
    have hinv : θ' d⁻¹ = 1 := θ'.ker.inv_mem hθd
    rw [_root_.mul_inv_rev, map_mul, hinv, one_mul]
  have h₃ : Φ.splitValues μ e j P φ (c * ((u * d : K) : G)) =
      Φ.splitValues μ e j P φ (c * (u : G)) := by
    funext x
    rw [splitValues_apply, splitValues_apply, Subgroup.coe_mul, ← mul_assoc, hφd]
  simp only [h₁, h₂, h₃, MonoidHom.comp_apply]

/-- **The selected weight factor is approximated by free matrix coefficients.** Let `F` be
algebraically closed, `φ` a form of weight `(μ, e)`, `K` a compact subgroup, and `θ'` a character
of `K` trivial on an open subgroup `U`. Assume that elements of `K` whose components at the places
with `P` are `1` fix `φ` by right translation and have trivial `θ'`. For every point `c`, coordinate
`y` and bound `B`, the transform `u ↦ ((ρ_P (c u)⁻¹ ⊗ 1) (j (θ' u⁻¹) • φ' (c u))) y` of the `p`-adic
values `φ'` of `φ` is a uniform limit on `K` of linear combinations of matrix coefficients
`u ↦ β ⬝ᵥ ρ_ν (c u)⁻¹ ξ` of the `p`-adic weights at the places with `P` of diagrams `ν` free up to
`B`. -/
theorem ofFun_padicWeightRepOn_kronecker_one_mulVec_splitValues_mem_closure_span
    [IsAlgClosed F] {K : Subgroup G} (hK : IsCompact (K : Set G)) (θ' : K →* ℂ)
    (U : OpenSubgroup G) (hθ' : ∀ u : K, (u : G) ∈ U → θ' u = 1)
    {φ : Representation.coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ e))}
    (hφ : φ ∈ (X).algebraicModularForms (Φ.schurWeightRep n μ e))
    (h_fix : ∀ d : K, padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 →
      (∀ g : G, φ (g * (d : G)) = φ g) ∧ θ' d = 1)
    (B : ℕ) (c : G)
    (y : (∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) :
    UniformFun.ofFun (fun u : K ↦
      (((Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ) (c * (u : G))⁻¹).val ⊗ₖ
        (1 : Matrix (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
          (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)) *ᵥ
        ((j.toMonoidHom.comp θ') u⁻¹ • Φ.splitValues μ e j P φ (c * (u : G)))) y) ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span F
        {ψ : K → F | ∃ (a : {ν : {τ // P τ} → YoungDiagram // ∀ τ, (ν τ).IsFree B n})
          (β ξ : (∀ τ, BoundedSSYT n (a.val τ)) → F),
          ψ = fun u : K ↦ β ⬝ᵥ ((Φ.padicWeightRepOn p j P a.val (fun τ ↦ e τ)
            (c * (u : G))⁻¹).val *ᵥ ξ)} : Set (K → F))) := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcu : Continuous fun u : K ↦ (c * (u : G))⁻¹ :=
    (continuous_const.mul continuous_subtypeVal).inv
  -- continuity of the three factors
  have hθc : Continuous fun u : K ↦ (j.toMonoidHom.comp θ') u⁻¹ :=
    (θ'.continuous_comp_of_openSubgroup U hθ' j).comp continuous_inv
  have hρ : Continuous fun u : K ↦
      (Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ) (c * (u : G))⁻¹).val :=
    (Φ.continuous_coe_padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ)).comp hcu
  have hf (x) : Continuous fun u : K ↦ Φ.splitValues μ e j P φ (c * (u : G)) x := by
    simp only [splitValues_apply]
    exact (((X).isLocallyConstant_val_of_mem_algebraicModularForms _ hφ).comp_continuous
      (continuous_const.mul continuous_subtypeVal)).comp
        (fun v ↦ j (v.coords ((Equiv.piEquivPiSubtypeProd P _).symm x))) |>.continuous
  have hcont : Continuous fun u : K ↦
      (((Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ) (c * (u : G))⁻¹).val ⊗ₖ
        (1 : Matrix (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
          (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)) *ᵥ
        ((j.toMonoidHom.comp θ') u⁻¹ • Φ.splitValues μ e j P φ (c * (u : G)))) y := by
    exact (continuous_apply y).comp ((hρ.matrix_kronecker continuous_const).matrix_mulVec
      (hθc.smul (continuous_pi hf)))
  -- the components at the places with `P`
  let z : C(K, {τ // P τ} → GL (Fin n) F) :=
    ⟨fun u ↦ padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u : G))⁻¹,
      (continuous_padicComponents p _).comp hcu⟩
  have hfac := Φ.factorsThrough_padicWeightRepOn_kronecker_one_mulVec_splitValues
    p j P μ e θ' h_fix c y
  -- the entries lie in a finite extension of `ℚ_[p]`
  have := RingHom.finiteDimensional_iSup_intermediateFieldAdjoin_range
    (L := ℚ_[p]) (fun τ : {τ // P τ} ↦ σ τ)
  have hD := ContinuousMap.mem_topologicalClosure_span_prodSchurRep_of_isAlgClosed z _
    (fun u τ a b ↦ padicComponents_apply_val_mem_iSup p _ _ τ a b) B (fun τ ↦ e τ)
    (φ := ⟨_, hcont⟩) hfac
  refine ContinuousMap.ofFun_mem_closure_span_of_mem_topologicalClosure ?_ hcont hD
  rintro ψ ⟨ν, hν, T, V, hψ⟩
  refine ⟨⟨ν, hν⟩, Pi.single T 1, Pi.single V 1, funext fun u ↦ ?_⟩
  rw [hψ u, single_one_dotProduct, mulVec_single_one, padicWeightRepOn_apply]
  simp only [col_apply, z, ContinuousMap.coe_mk]

end TauCeti.CMType

end

section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ ≃+* F) (P : InfinitePlace E → Prop) [DecidablePred P]
  (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ ν : YoungDiagram, DecidableEq (BoundedSSYT n ν)]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "G" => finiteAdelicUnitaryGroup E (Fin n)
local notation "σ" =>
  fun τ : InfinitePlace E ↦ j.toRingHom.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
local notation "ρ₁" => Φ.padicWeightRepOn p j.toRingHom P (fun τ ↦ μ τ) (fun τ ↦ e τ)
local notation "ρ₂" => Φ.padicWeightRepOn p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)

/-- **Density of free weights.** Let `φ` be a form of weight `(μ, e)` and let `K` be a compact
open subgroup with a character `θ'` trivial on an open subgroup `U`. Assume that elements of `K`
whose components at the places with `P` are `1` fix `φ` by right translation and lie in the
kernel of `θ'`. Suppose the span of `D` contains the twisted
models of all forms of level `(K, θ')` whose weight is `μ` off `P` and a diagram `ν` free up to `B`
on `P`, through coordinate maps `M` intertwining the `p`-adic weights on the points acting
trivially at `P`. Then the twisted model of the `p`-adic values of `φ` is a uniform limit from the
span of `D`. -/
theorem ofFun_twistedModel_splitValues_mem_closure_span
    {K : Subgroup G} (hK : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G)) (θ' : K →* ℂ)
    (U : OpenSubgroup G) (hθ' : ∀ u : K, (u : G) ∈ U → θ' u = 1)
    {φ : Representation.coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ e))}
    (hφ : φ ∈ (X).algebraicModularForms (Φ.schurWeightRep n μ e))
    (h_fix : ∀ d : K, padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 →
      (∀ g : G, φ (g * (d : G)) = φ g) ∧ θ' d = 1)
    (B : ℕ) {D : Set (G × ((∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) ×
      ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)}
    (hD : ∀ ν : {τ // P τ} → YoungDiagram, (∀ τ, (ν τ).IsFree B n) →
      ∀ ψ ∈ (X).algebraicModularFormsOfLevel
        (Φ.schurWeightRep n (Function.extend Subtype.val ν μ) e) K θ',
      ∀ M : Matrix ((∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) ×
          ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
        ((∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F,
      (∀ g : G, ρ₁ g = 1 → Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ) g = 1 →
        ((ρ₁ g).val ⊗ₖ (ρ₂ g).val) * M *
          ((Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ) g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) = M) →
      (Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ)).twistedModel ρ₂ M
        (fun g y ↦ j ((ψ.val g).coords ((combineCoordEquiv P n ν μ).symm y))) ∈
        Submodule.span F D) :
    UniformFun.ofFun ((ρ₁).twistedModel ρ₂ 1 (Φ.splitValues μ e j.toRingHom P φ)) ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span F D : Set (G ×
        ((∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) →
          F))) := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have : CharZero F := charZero_of_injective_ringHom (f := j.toRingHom) j.injective
  have : IsAlgClosed F := .of_ringEquiv' j
  have := ((X).hasFiniteType_finiteRationalPoints hKo hK).finite_doubleCoset
  refine Subgroup.ofFun_twistedModel_mem_closure_span (X).finiteRationalPoints
    (j.toMonoidHom.comp θ') ρ₁ ρ₂ (fun q ↦ q.out) DoubleCoset.out_eq'
    (fun q ↦ (X).finiteRationalPoints.natCast_card_mackeySubgroup_ne_zero K hK _) _ ?_
    (fun a : {ν : {τ // P τ} → YoungDiagram // ∀ τ, (ν τ).IsFree B n} ↦
      Φ.padicWeightRepOn p j.toRingHom P a.val (fun τ ↦ e τ)) ?_
    (fun q ↦ exists_bound_character_mul_padicWeightRepOn p Φ j.toRingHom hK θ' U hθ'
      (fun τ ↦ ¬P τ) _ _ _)
    (fun q y ↦ ?_)
  · rintro ⟨_, hγ⟩ g
    rw [(X).finiteRationalPoints_def] at hγ
    obtain ⟨γ, rfl⟩ := hγ
    exact Φ.splitValues_finiteRationalEmbedding_mul μ e p j.toRingHom P φ γ g
  · rintro ⟨ν, hν⟩ φ' hφ' M hM
    exact Φ.twistedModel_mem_span_of_forms p j P μ e θ' (U ⊓ ⟨K, hKo⟩)
      (fun _ hu ↦ hu.2) (fun u hu ↦ hθ' u hu.1) ν M
      (fun ψ hψ ↦ hD ν hν ψ hψ M hM) φ' hφ'
  · exact Φ.ofFun_padicWeightRepOn_kronecker_one_mulVec_splitValues_mem_closure_span
      p j.toRingHom P μ e hK θ' U hθ' hφ h_fix B q.out y

end TauCeti.CMType

end
