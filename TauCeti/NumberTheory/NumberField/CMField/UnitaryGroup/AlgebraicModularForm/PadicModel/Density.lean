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
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# Density for algebraic modular forms with varying weights

Apply twisted-model density to p-adic values of algebraic modular forms, varying the weight
at a chosen set of infinite places while allowing a fixed weight at the other places.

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

omit [DecidableEq (InfinitePlace E)] [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] in
/-- The Mackey stabilizers of a unitary level and the rational points have order invertible in a
field of characteristic zero. -/
theorem natCast_card_mackeySubgroup_ne_zero [CharZero F]
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (hK : IsUnitaryLevel K)
    (c : finiteAdelicUnitaryGroup E (Fin n)) :
    (Nat.card (mackeySubgroup c K (X).finiteRationalPoints) : F) ≠ 0 := by
  have := Subgroup.finite_mackeySubgroup_of_isCompact (X).finiteRationalPoints K hK.isCompact c
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- **Twisted models of `p`-adic equivariant functions from those of forms.** Let `θ'` be a
character of `K` trivial on an open subgroup `U ≤ K`. If the span of `D` contains the twisted
models of all forms of level `(K, θ')` and of the combined weight of `ν` and `μ`, then it contains
the twisted model of every function of type `j ∘ θ'` equivariant for the rational points through
the Kronecker product of the `p`-adic weights of `ν` and `μ`. -/
theorem twistedModel_mem_span_of_forms {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (θ' : K →* ℂ) (U : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n))) (hUK : ∀ u ∈ U, u ∈ K)
    (hθ' : ∀ u : K, (u : finiteAdelicUnitaryGroup E (Fin n)) ∈ U → θ' u = 1)
    (ν : {τ // P τ} → YoungDiagram) [∀ τ, DecidableEq (BoundedSSYT n (ν τ))]
    [∀ τ, DecidableEq (BoundedSSYT n (combineDiagram P ν μ τ))] {ι₁ : Type*}
    {D : Set (finiteAdelicUnitaryGroup E (Fin n) ×
      (ι₁ × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)}
    (M : Matrix (ι₁ × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
      ((∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)
    (hD : ∀ ψ ∈ (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n (combineDiagram P ν μ) e)
        K θ',
      (Φ.padicSubRep p j.toRingHom P ν (fun τ ↦ e τ)).twistedModel
        (Φ.padicSubRep p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)) M
        (fun g y ↦ j ((ψ.val g).coords ((combineCoordEquiv P n ν μ).symm y))) ∈
        Submodule.span F D)
    (φ' : finiteAdelicUnitaryGroup E (Fin n) →
      (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)
    (hφ' : ∀ (γ : (X).finiteRationalPoints) g (u : K),
      φ' (γ * g * u) = (j.toMonoidHom.comp θ') u •
      (((Φ.padicSubRep p j.toRingHom P ν (fun τ ↦ e τ) γ).val ⊗ₖ
        (Φ.padicSubRep p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ) γ).val) *ᵥ
          φ' g)) :
    (Φ.padicSubRep p j.toRingHom P ν (fun τ ↦ e τ)).twistedModel
      (Φ.padicSubRep p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)) M φ' ∈
      Submodule.span F D := by
  have hψ := Φ.ofPadic_mem_algebraicModularFormsOfLevel p j P ν μ e θ' U hUK hθ' φ'
    fun γ g u ↦ hφ' ⟨_, (X).finiteRationalPoints_def ▸ ⟨γ, rfl⟩⟩ g u
  convert hD _ hψ using 2
  ext g y
  rw [coords_ofPadic, Equiv.apply_symm_apply]

end TauCeti.CMType

end

section

open Matrix NumberField TauCeti.DualWeylModule

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {R : Type*} [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- The matrices of the multi-place Schur representation depend continuously on the point. -/
theorem continuous_val_prodSchurRep (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    Continuous fun g : ∀ τ, GL (Fin (N τ)) R ↦ (prodSchurRep μ e g).val := by
  simp only [coe_prodSchurRep_apply]
  have h (τ : Φ) : Continuous fun g : ∀ τ, GL (Fin (N τ)) R ↦ g τ := continuous_apply τ
  refine Continuous.smul (continuous_finsetProd _ fun τ _ ↦ Units.continuous_val.comp
    ((GeneralLinearGroup.continuous_det.comp (h τ)).zpow (e τ)))
    ((continuous_prodSchurMatrix μ).comp
      (continuous_pi fun τ ↦ Units.continuous_val.comp (h τ)))

/-- **The multi-place Schur representation is continuous.** -/
theorem continuous_prodSchurRep (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    Continuous (prodSchurRep (R := R) (N := N) μ e) := by
  refine Units.continuous_iff.2 ⟨continuous_val_prodSchurRep μ e, ?_⟩
  simp only [← map_inv]
  exact (continuous_val_prodSchurRep μ e).comp continuous_inv

end TauCeti.DualWeylModule

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {T : Type*} (σ : T → E →+* F)

/-- **The `p`-adic components are continuous.** -/
theorem continuous_padicComponents : Continuous (padicComponents (ι := ι) p σ) := by
  refine continuous_pi fun τ ↦ Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [padicComponents_apply]
    exact (Continuous.matrix_map (Units.continuous_val.comp continuous_subtypeVal)
      ((σ τ).continuous_finiteAdeleRingExtension p))
  · simp only [← map_inv, padicComponents_apply]
    exact (Continuous.matrix_map (Units.continuous_val.comp
      (continuous_subtypeVal.comp continuous_inv)) ((σ τ).continuous_finiteAdeleRingExtension p))

end TauCeti.finiteAdelicUnitaryGroup

end

section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

/-- A character of a subgroup `K` that is trivial on an open subgroup `U ≤ K` is continuous into
any topological space through any map. -/
theorem continuous_comp_character_of_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A Y : Type*} [Monoid A] [TopologicalSpace Y] {K : Subgroup G}
    (θ : K →* A) (U : OpenSubgroup G) (hUK : ∀ u ∈ U, u ∈ K)
    (hθ : ∀ u : K, (u : G) ∈ U → θ u = 1) (f : A → Y) : Continuous fun u : K ↦ f (θ u) := by
  refine continuous_iff_continuousAt.2 fun u ↦ tendsto_nhds_of_eventually_eq ?_
  have hS : IsOpen {v : K | (u : G)⁻¹ * v ∈ U} :=
    U.isOpen.preimage (continuous_const.mul continuous_subtypeVal)
  filter_upwards [hS.mem_nhds (by simp)] with v hv
  have h : v = u * ⟨_, hUK _ hv⟩ := Subtype.ext (by simp)
  rw [h, map_mul, hθ ⟨_, hUK _ hv⟩ hv, mul_one]

local notation "G" => finiteAdelicUnitaryGroup E (Fin n)

variable {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  [DecidableEq (NumberField.InfinitePlace E)] (Φ : CMType E) (j : ℂ ≃+* F)

/-- **The off-factor twist is bounded.** For a unitary level `K`, a character `θ'` of `K` trivial
on an open subgroup `U ≤ K` and a point `c`, the entries of `j (θ' u) • ρ (c u)⁻¹` for a `p`-adic
weight `ρ` are bounded on `K`. -/
theorem CMType.exists_bound_character_mul_padicSubRep
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (hK : IsUnitaryLevel K) (θ' : K →* ℂ)
    (U : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n))) (hUK : ∀ u ∈ U, u ∈ K)
    (hθ' : ∀ u : K, (u : finiteAdelicUnitaryGroup E (Fin n)) ∈ U → θ' u = 1)
    (Q : InfinitePlace E → Prop) [DecidablePred Q] (ν : {τ // Q τ} → YoungDiagram)
    (e : {τ // Q τ} → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (ν τ))]
    (c : finiteAdelicUnitaryGroup E (Fin n)) :
    ∃ B : ℝ, ∀ (u : K) (i y : ∀ τ : {τ // Q τ}, BoundedSSYT n (ν τ)),
      ‖(j.toMonoidHom.comp θ') u * (Φ.padicSubRep p j.toRingHom Q ν e (c * (u : G))⁻¹).val i y‖ ≤
        B := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hθc := continuous_comp_character_of_openSubgroup θ' U hUK hθ' j
  have hρ : Continuous fun u : K ↦ (Φ.padicSubRep p j.toRingHom Q ν e (c * (u : G))⁻¹).val := by
    simp only [CMType.padicSubRep_apply]
    exact (continuous_val_prodSchurRep _ _).comp ((continuous_padicComponents p _).comp
      ((continuous_const.mul continuous_subtypeVal).inv))
  have hB (i y) : ∃ B : ℝ, ∀ u : K,
      ‖(j.toMonoidHom.comp θ') u * (Φ.padicSubRep p j.toRingHom Q ν e (c * (u : G))⁻¹).val i y‖ ≤
        B := by
    have h : Continuous fun u : K ↦
        ‖j (θ' u) * (Φ.padicSubRep p j.toRingHom Q ν e (c * (u : G))⁻¹).val i y‖ :=
      (hθc.mul ((continuous_apply y).comp ((continuous_apply i).comp hρ))).norm
    obtain ⟨B, hB⟩ := (isCompact_range h).bddAbove
    exact ⟨B, fun u ↦ hB ⟨u, rfl⟩⟩
  choose B hB using hB
  refine ⟨∑ i, ∑ y, |B i y|, fun u i y ↦ (hB i y u).trans ((le_abs_self _).trans ?_)⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun y _ ↦ abs_nonneg
    (B i y)) (Finset.mem_univ i))
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (B i y)) (Finset.mem_univ y)

end TauCeti

end

section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

/-- A continuous function on a compact space in the closure of the span of a set `S` of continuous
functions is a uniform limit of linear combinations of any set of functions containing those of
`S`. -/
theorem ContinuousMap.ofFun_mem_closure_span_of_mem_topologicalClosure {X k : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedField k] {S : Set C(X, k)} {S' : Set (X → k)}
    (hS : ∀ ψ ∈ S, ⇑ψ ∈ S') {φ : X → k} (hφc : Continuous φ)
    (hφ : ⟨φ, hφc⟩ ∈ (Submodule.span k S).topologicalClosure) :
    UniformFun.ofFun φ ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span k S' : Set (X → k))) := by
  have hc : Continuous fun f : C(X, k) ↦ UniformFun.ofFun ⇑f :=
    ContinuousMap.isUniformEmbedding_uniformFunOfFun.uniformContinuous.continuous
  have hle : Submodule.span k S ≤
      (Submodule.span k S').comap (FunLike.coeLinearMap k C(X, k)) :=
    Submodule.span_le.2 fun ψ hψ ↦ Submodule.subset_span (hS ψ hψ)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hφ
  exact map_mem_closure (f := fun f : C(X, k) ↦ UniformFun.ofFun ⇑f) hc hφ
    fun f hf ↦ ⟨⇑f, hle hf, rfl⟩

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {T : Type*} (σ : T → E →+* F)

/-- The entries of the `p`-adic components lie in the compositum of the fields generated over
`ℚ_[p]` by the images of the embeddings. -/
theorem padicComponents_apply_val_mem_iSup (g : finiteAdelicUnitaryGroup E ι) (τ : T) (a b : ι) :
    (padicComponents p σ g τ).val a b ∈
      ⨆ τ, IntermediateField.adjoin ℚ_[p] (Set.range (σ τ)) := by
  rw [padicComponents_apply]
  refine le_iSup (fun τ ↦ IntermediateField.adjoin ℚ_[p] (Set.range (σ τ))) τ
    (IntermediateField.algebra_adjoin_le_adjoin ℚ_[p] _ ?_)
  simpa using (σ τ).adicCompletionExtension_mem_adjoin p _

omit [IsCMField E] in
/-- The compositum of the fields generated by finitely many images of `E` is finite dimensional
over `ℚ_[p]`. -/
theorem finiteDimensional_iSup_adjoin_range [Finite T] :
    FiniteDimensional ℚ_[p] (⨆ τ, IntermediateField.adjoin ℚ_[p] (Set.range (σ τ)) :
      IntermediateField ℚ_[p] F) := by
  have (τ : T) := (σ τ).finiteDimensional_intermediateFieldAdjoin_range (L := ℚ_[p])
  exact IntermediateField.finiteDimensional_iSup_of_finite

end TauCeti.finiteAdelicUnitaryGroup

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

theorem padicWeightRepOn_eq_padicSubRep :
    Φ.padicWeightRepOn (n := n) μ e p j.toRingHom P =
      Φ.padicSubRep p j.toRingHom P (fun τ ↦ μ τ) (fun τ ↦ e τ) := by
  ext g : 1
  rw [padicWeightRepOn_apply, padicSubRep_apply]

/-- The transformed value factors through the p-adic components at the places selected by `P`. -/
private theorem transform_factorsThrough
    {K : Subgroup G} (θ' : K →* ℂ)
    {φ : Representation.coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ e))}
    (hφ : φ ∈ (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ e) K θ')
    (h_fix : ∀ d : K, padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 → θ' d = 1)
    (c : G)
    (y : (∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) :
    Function.FactorsThrough (fun u : K ↦
      (((Φ.padicWeightRepOn μ e p j.toRingHom P (c * (u : G))⁻¹).val ⊗ₖ
        (1 : Matrix (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
          (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)) *ᵥ
        ((j.toMonoidHom.comp θ') u⁻¹ • Φ.splitValues μ e j.toRingHom P φ (c * (u : G)))) y)
      (fun u : K ↦ padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u : G))⁻¹) := by
  have hlevel := ((X).mem_algebraicModularFormsOfLevel_iff _).1 hφ
  intro u u' huu'
  have huu : padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u : G))⁻¹ =
      padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u' : G))⁻¹ := huu'
  set d := u⁻¹ * u' with hd_def
  have hu' : u' = u * d := by simp [d]
  have hd : padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 := by
    have : (d : G) = (c * (u : G))⁻¹ * ((c * (u' : G))⁻¹)⁻¹ := by
      simp [d, mul_assoc]
    rw [this, map_mul, huu, ← map_mul, mul_inv_cancel, map_one]
  have hθd := h_fix d hd
  clear_value d
  subst hu'
  have h₁ : Φ.padicWeightRepOn μ e p j.toRingHom P (c * ((u * d : K) : G))⁻¹ =
      Φ.padicWeightRepOn μ e p j.toRingHom P (c * (u : G))⁻¹ := by
    rw [Subgroup.coe_mul, ← mul_assoc, _root_.mul_inv_rev, map_mul,
      padicWeightRepOn_apply _ _ _ _ _ _ (d : G)⁻¹, map_inv, hd, inv_one, map_one, one_mul]
  have h₂ : θ' (u * d)⁻¹ = θ' u⁻¹ := by
    have h := map_mul θ' d⁻¹ d
    rw [inv_mul_cancel, map_one, hθd, mul_one] at h
    rw [_root_.mul_inv_rev, map_mul, ← h, one_mul]
  have h₃ : Φ.splitValues μ e j.toRingHom P φ (c * ((u * d : K) : G)) =
      Φ.splitValues μ e j.toRingHom P φ (c * (u : G)) := by
    funext x
    rw [splitValues_apply, splitValues_apply, Subgroup.coe_mul, ← mul_assoc, hlevel.2 d, hθd,
      one_smul]
  simp only [h₁, h₂, h₃, MonoidHom.comp_apply]

/-- **First-factor transforms are limits of free matrix coefficients.** Let `φ` be a form of
weight `(μ, e)` and level `(K, θ')`, where `θ'` is trivial on an open subgroup `U ≤ K` and on the
elements of `K` whose components at the places with `P` are `1`. For every point `c`, coordinate
`y` and bound `B`, the transform `u ↦ ((ρ_P (c u)⁻¹ ⊗ 1) (j (θ' u⁻¹) • φ' (c u))) y` of the `p`-adic
values `φ'` of `φ` is a uniform limit on `K` of linear combinations of matrix coefficients
`u ↦ β ⬝ᵥ ρ_ν (c u)⁻¹ ξ` of the `p`-adic weights at the places with `P` of diagrams `ν` free up to
`B`. -/
theorem ofFun_transform_mem_closure_span [IsUltrametricDist F] [IsAlgClosed F]
    {K : Subgroup G} (hK : IsUnitaryLevel K) (θ' : K →* ℂ) (U : OpenSubgroup G)
    (hUK : ∀ u ∈ U, u ∈ K) (hθ' : ∀ u : K, (u : G) ∈ U → θ' u = 1)
    {φ : Representation.coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ e))}
    (hφ : φ ∈ (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ e) K θ')
    (h_fix : ∀ d : K, padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 → θ' d = 1)
    (B : ℕ) (c : G)
    (y : (∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) :
    UniformFun.ofFun (fun u : K ↦
      (((Φ.padicWeightRepOn μ e p j.toRingHom P (c * (u : G))⁻¹).val ⊗ₖ
        (1 : Matrix (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
          (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)) *ᵥ
        ((j.toMonoidHom.comp θ') u⁻¹ • Φ.splitValues μ e j.toRingHom P φ (c * (u : G)))) y) ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span F
        {ψ : K → F | ∃ (a : {ν : {τ // P τ} → YoungDiagram // ∀ τ, (ν τ).IsFree B n})
          (β ξ : (∀ τ, BoundedSSYT n (a.val τ)) → F),
          ψ = fun u : K ↦ β ⬝ᵥ ((Φ.padicSubRep p j.toRingHom P a.val (fun τ ↦ e τ)
            (c * (u : G))⁻¹).val *ᵥ ξ)} : Set (K → F))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hlevel := ((X).mem_algebraicModularFormsOfLevel_iff _).1 hφ
  have hcu : Continuous fun u : K ↦ (c * (u : G))⁻¹ :=
    (continuous_const.mul continuous_subtypeVal).inv
  -- continuity of the three factors
  have hθc : Continuous fun u : K ↦ (j.toMonoidHom.comp θ') u⁻¹ :=
    (continuous_comp_character_of_openSubgroup θ' U hUK hθ' j).comp continuous_inv
  have hρ : Continuous fun u : K ↦
      (Φ.padicWeightRepOn μ e p j.toRingHom P (c * (u : G))⁻¹).val := by
    simp only [padicWeightRepOn_apply]
    exact (continuous_val_prodSchurRep _ _).comp ((continuous_padicComponents p _).comp hcu)
  have hf (x) : Continuous fun u : K ↦ Φ.splitValues μ e j.toRingHom P φ (c * (u : G)) x := by
    simp only [splitValues_apply]
    exact (((X).isLocallyConstant_val_of_mem_algebraicModularForms _ hlevel.1).comp_continuous
      (continuous_const.mul continuous_subtypeVal)).comp
        (fun v ↦ j (v.coords ((Equiv.piEquivPiSubtypeProd P _).symm x))) |>.continuous
  have hcont : Continuous fun u : K ↦
      (((Φ.padicWeightRepOn μ e p j.toRingHom P (c * (u : G))⁻¹).val ⊗ₖ
        (1 : Matrix (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
          (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F)) *ᵥ
        ((j.toMonoidHom.comp θ') u⁻¹ • Φ.splitValues μ e j.toRingHom P φ (c * (u : G)))) y := by
    simp only [mulVec, dotProduct, kroneckerMap_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun x _ ↦
      ((((continuous_apply x.1).comp ((continuous_apply y.1).comp hρ)).mul continuous_const)).mul
        (hθc.mul (hf x))
  -- the components at the places with `P`
  let z : C(K, {τ // P τ} → GL (Fin n) F) :=
    ⟨fun u ↦ padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (c * (u : G))⁻¹,
      (continuous_padicComponents p _).comp hcu⟩
  have hfac := Φ.transform_factorsThrough p j P μ e θ' hφ h_fix c y
  -- the entries lie in a finite extension of `ℚ_[p]`
  have := finiteDimensional_iSup_adjoin_range p (fun τ : {τ // P τ} ↦ σ τ)
  have hD := ContinuousMap.mem_topologicalClosure_span_prodSchurRep_of_isAlgClosed z _
    (fun u τ a b ↦ padicComponents_apply_val_mem_iSup p _ _ τ a b) B (fun τ ↦ e τ)
    (φ := ⟨_, hcont⟩) hfac
  refine ContinuousMap.ofFun_mem_closure_span_of_mem_topologicalClosure ?_ hcont hD
  rintro ψ ⟨ν, hν, T, V, hψ⟩
  refine ⟨⟨ν, hν⟩, Pi.single T 1, Pi.single V 1, funext fun u ↦ ?_⟩
  rw [hψ u, single_one_dotProduct, mulVec_single_one, padicSubRep_apply]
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
local notation "ρ₁" => Φ.padicSubRep p j.toRingHom P (fun τ ↦ μ τ) (fun τ ↦ e τ)
local notation "ρ₂" => Φ.padicSubRep p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)

/-- **Density of free weights.** Let `φ` be a form of weight `(μ, e)` and level `(K, θ')` for a
unitary level `K`, where `θ'` is trivial on an open subgroup `U ≤ K` and on the elements of `K`
whose components at the places with `P` are `1`. Suppose the span of `D` contains the twisted
models of all forms of level `(K, θ')` whose weight is `μ` off `P` and a diagram `ν` free up to `B`
on `P`, through coordinate maps `M` intertwining the `p`-adic weights on the points acting
trivially at `P`. Then the twisted model of the `p`-adic values of `φ` is a uniform limit from the
span of `D`. -/
theorem ofFun_twistedModel_splitValues_mem_closure_span [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {K : Subgroup G} (hK : IsUnitaryLevel K) (θ' : K →* ℂ) (U : OpenSubgroup G)
    (hUK : ∀ u ∈ U, u ∈ K) (hθ' : ∀ u : K, (u : G) ∈ U → θ' u = 1)
    {φ : Representation.coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ e))}
    (hφ : φ ∈ (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ e) K θ')
    (h_fix : ∀ d : K, padicComponents p (fun τ : {τ // P τ} ↦ σ τ) (d : G) = 1 → θ' d = 1)
    (B : ℕ) {D : Set (G × ((∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) ×
      ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)}
    (hD : ∀ ν : {τ // P τ} → YoungDiagram, (∀ τ, (ν τ).IsFree B n) →
      ∀ ψ ∈ (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n (combineDiagram P ν μ) e) K θ',
      ∀ M : Matrix ((∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) ×
          ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ))
        ((∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) F,
      (∀ g : G, ρ₁ g = 1 → Φ.padicSubRep p j.toRingHom P ν (fun τ ↦ e τ) g = 1 →
        ((ρ₁ g).val ⊗ₖ (ρ₂ g).val) * M *
          ((Φ.padicSubRep p j.toRingHom P ν (fun τ ↦ e τ) g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) = M) →
      (Φ.padicSubRep p j.toRingHom P ν (fun τ ↦ e τ)).twistedModel ρ₂ M
        (fun g y ↦ j ((ψ.val g).coords ((combineCoordEquiv P n ν μ).symm y))) ∈
        Submodule.span F D) :
    UniformFun.ofFun ((ρ₁).twistedModel ρ₂ 1 (Φ.splitValues μ e j.toRingHom P φ)) ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span F D : Set (G ×
        ((∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) × ∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) →
          F))) := by
  have := (hK.hasFiniteType_finiteRationalPoints (X)).finite_doubleCoset
  have hρ₁ := Φ.padicWeightRepOn_eq_padicSubRep (n := n) p j P μ e
  have hρ₂ := Φ.padicWeightRepOn_eq_padicSubRep (n := n) p j (fun τ ↦ ¬P τ) μ e
  refine Subgroup.ofFun_twistedModel_mem_closure_span (X).finiteRationalPoints
    (j.toMonoidHom.comp θ') ρ₁ ρ₂ (fun q ↦ q.out) DoubleCoset.out_eq'
    (fun q ↦ natCast_card_mackeySubgroup_ne_zero hK _) _ ?_
    (fun a : {ν : {τ // P τ} → YoungDiagram // ∀ τ, (ν τ).IsFree B n} ↦
      Φ.padicSubRep p j.toRingHom P a.val (fun τ ↦ e τ)) ?_
    (fun q ↦ exists_bound_character_mul_padicSubRep p Φ j hK θ' U hUK hθ' (fun τ ↦ ¬P τ) _ _ _)
    (fun q y ↦ ?_)
  · rintro ⟨_, hγ⟩ g
    rw [(X).finiteRationalPoints_def] at hγ
    obtain ⟨γ, rfl⟩ := hγ
    have h := Φ.splitValues_finiteRationalEmbedding_mul μ e p j.toRingHom P φ γ g
    rwa [hρ₁, hρ₂] at h
  · rintro ⟨ν, hν⟩ φ' hφ' M hM
    exact Φ.twistedModel_mem_span_of_forms p j P μ e θ' U hUK hθ' ν M
      (fun ψ hψ ↦ hD ν hν ψ hψ M hM) φ' hφ'
  · have h := Φ.ofFun_transform_mem_closure_span p j P μ e hK θ' U hUK hθ' hφ h_fix B q.out y
    rwa [hρ₁] at h

end TauCeti.CMType

end
