/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ScaledRepresentationInduction.Basic
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.ConjGL
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
public import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Translation semisimplicity and scaled induced forms

The finite-coset model from `Basic` yields the actual translation blocks and modular-form
induction, including covariance, holomorphy and growth on each vertical strip. The public
linearity, injectivity and identity-block formulas are kept with the construction.
-/

public noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup Polynomial UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti.ScaledRepresentationInduction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation:100 f " ∣ᵥ[" k "] " γ:100 => vslash k f γ

/-- Conjugating the full-width translation `Tᴹ` by any integral cusp representative lands in
`Γ₀(M)`.  These are the diagonal coefficient blocks of the `M`-th power of the induced
translation operator. -/
@[expose] def fullWidthCuspBlock (M : ℕ) (g : SL(2, ℤ)) :
    CongruenceSubgroup.Gamma0 M :=
  ⟨g * ModularGroup.T ^ M * g⁻¹, by
    rw [show ModularGroup.T ^ M = ModularGroup.T ^ (M : ℤ) by simp]
    rw [TauCeti.conj_T_zpow_mem_Gamma0_iff]
    exact ⟨g 1 0 ^ 2, by ring⟩⟩

@[simp]
theorem fullWidthCuspBlock_coe (M : ℕ) (g : SL(2, ℤ)) :
    (fullWidthCuspBlock M g : SL(2, ℤ)) = g * ModularGroup.T ^ M * g⁻¹ := by
  rfl

/-- After scaling, every full-width cusp block is an integral trace-two parabolic, in the
strong form that it is conjugate in `SL₂(ℤ)` to `Tᵉ²`, where
`e = gcd(g₁₀, M)`.  This is obtained from the actual rational-cusp factorization
`diag(M,1) g = δ β`; the upper-triangular factor satisfies `β Tᴹ β⁻¹ = Tᵉ²`. -/
theorem exists_conjScale_fullWidthCuspBlock_eq_conj_T_pow (M : ℕ) [NeZero M]
    (g : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ),
      conjScaleGamma0 (dvd_refl M) (fullWidthCuspBlock M g) =
        δ * ModularGroup.T ^ ((Int.gcd (g 1 0) M) ^ 2) * δ⁻¹ := by
  obtain ⟨δ, ha, hc⟩ := g.exists_scaled_cusp_reduction (t := M)
  obtain ⟨h00, h10, h11⟩ := g.scaled_cusp_upperTriangular δ ha hc
  let β := (mapGL ℝ δ)⁻¹ * (TauCeti.scaleGL M * mapGL ℝ g)
  have hfactor : TauCeti.scaleGL M * mapGL ℝ g = mapGL ℝ δ * β := by
    simp [β]
  have hβT :
      GeneralLinearGroup.upperRightHom (((Int.gcd (g 1 0) M) ^ 2 : ℕ) : ℝ) =
        β * GeneralLinearGroup.upperRightHom (M : ℝ) * β⁻¹ := by
    rw [GeneralLinearGroup.upperRightHom_conj_of_upperTriangular h10, h00, h11]
    congr 3
    push_cast
    field_simp [NeZero.ne M]
  refine ⟨δ, mapGL_injective (S := ℝ) ?_⟩
  rw [conjScaleGamma0_apply, ← mapGL_conjScale]
  simp only [fullWidthCuspBlock_coe, map_mul, map_inv,
    ModularGroup.mapGL_T_pow_eq_upperRightHom]
  calc
    TauCeti.scaleGL M *
          (mapGL ℝ g * GeneralLinearGroup.upperRightHom (M : ℝ) * (mapGL ℝ g)⁻¹) *
          (TauCeti.scaleGL M)⁻¹ =
        (TauCeti.scaleGL M * mapGL ℝ g) *
          GeneralLinearGroup.upperRightHom (M : ℝ) *
          (TauCeti.scaleGL M * mapGL ℝ g)⁻¹ := by group
    _ = mapGL ℝ δ *
          (β * GeneralLinearGroup.upperRightHom (M : ℝ) * β⁻¹) *
          (mapGL ℝ δ)⁻¹ := by rw [hfactor]; group
    _ = mapGL ℝ δ *
          GeneralLinearGroup.upperRightHom (((Int.gcd (g 1 0) M) ^ 2 : ℕ) : ℝ) *
          (mapGL ℝ δ)⁻¹ := by rw [← hβT]

/-- Every diagonal block of the `M`-th power of induced translation is semisimple, as a genuine
conjugate of a power of the original coefficient translation. -/
theorem scaledRepresentation_fullWidthCuspBlock_isSemisimple
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) (g : SL(2, ℤ)) :
    Module.End.IsSemisimple
      (scaledRepresentation M ρ (fullWidthCuspBlock M g)) := by
  rw [scaledRepresentation_apply]
  obtain ⟨δ, hδ⟩ := exists_conjScale_fullWidthCuspBlock_eq_conj_T_pow M g
  rw [hδ]
  exact representation_conj_T_pow_isSemisimple ρ hT δ ((Int.gcd (g 1 0) M) ^ 2)

/-- Right multiplication by `Tᴹ` returns every coordinate to its original right coset, with
the nontrivial coefficient block `ρ_M(gTᴹg⁻¹)`.  Thus this is an actual block-diagonal
formula, not a replacement by the permutation representation on cosets. -/
theorem inducedCoordinate_translation_pow (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ))
    (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ g (((inducedRepresentation M ρ ModularGroup.T) ^ M) x) =
      scaledRepresentation M ρ (fullWidthCuspBlock M g)
        (inducedCoordinate M ρ g x) := by
  rw [← map_pow, inducedCoordinate_action]
  have hg : g * ModularGroup.T ^ M =
      (fullWidthCuspBlock M g : SL(2, ℤ)) * g := by
    simp [fullWidthCuspBlock, mul_assoc]
  rw [hg]
  exact inducedCoordinate_subgroup M ρ (fullWidthCuspBlock M g) g x

/-- The finite right-coset coordinates of the native induced carrier. -/
@[expose] noncomputable def inducedFiniteCoordinateEquiv (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) :
    InducedCarrier M ρ ≃ₗ[ℂ] (RightCosetIndex M → V) :=
  (inducedCoinducedEquiv M ρ).trans (coinducedFiniteCoordinateEquiv M ρ)

/- The native induced and coinduced carriers are algebraic constructions, so Mathlib does not
equip them with norms.  Since `Γ₀(M)` has finite index, their concrete finite-coordinate
equivalences transport the product norm without making any choice of basis in `V`. -/

noncomputable instance coinducedCarrierNormedAddCommGroup (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) : NormedAddCommGroup (CoinducedCarrier M ρ) :=
  NormedAddCommGroup.induced _ _ (coinducedFiniteCoordinateEquiv M ρ).toLinearMap
    (coinducedFiniteCoordinateEquiv M ρ).injective

noncomputable instance coinducedCarrierNormedSpace (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) : NormedSpace ℂ (CoinducedCarrier M ρ) :=
  NormedSpace.induced ℂ _ _ (coinducedFiniteCoordinateEquiv M ρ).toLinearMap

noncomputable instance inducedCarrierNormedAddCommGroup (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) : NormedAddCommGroup (InducedCarrier M ρ) :=
  NormedAddCommGroup.induced _ _ (inducedFiniteCoordinateEquiv M ρ).toLinearMap
    (inducedFiniteCoordinateEquiv M ρ).injective

noncomputable instance inducedCarrierNormedSpace (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) : NormedSpace ℂ (InducedCarrier M ρ) :=
  NormedSpace.induced ℂ _ _ (inducedFiniteCoordinateEquiv M ρ).toLinearMap

noncomputable instance inducedCarrierFiniteDimensional (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (InducedCarrier M ρ) :=
  FiniteDimensional.of_injective (inducedFiniteCoordinateEquiv M ρ).toLinearMap
    (inducedFiniteCoordinateEquiv M ρ).injective

/-- The coefficient-valued diagonal operator occurring after taking the `M`-th power of
translation.  Its blocks are the actual scaled cusp stabilizers, not scalar placeholders. -/
noncomputable def fullWidthCuspDiagonal (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Module.End ℂ (RightCosetIndex M → V) :=
  LinearMap.pi fun q ↦
    scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)) ∘ₗ LinearMap.proj q

@[simp]
theorem fullWidthCuspDiagonal_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (x : RightCosetIndex M → V)
    (q : RightCosetIndex M) :
    fullWidthCuspDiagonal M ρ x q =
      scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)) (x q) := by
  simp [fullWidthCuspDiagonal]

/-- In finite coordinates, the `M`-th power of induced translation is exactly the diagonal
operator formed from the genuine scaled coefficient blocks. -/
theorem inducedFiniteCoordinateEquiv_translation_pow (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) :
    inducedFiniteCoordinateEquiv M ρ ∘ₗ (inducedRepresentation M ρ ModularGroup.T) ^ M =
      fullWidthCuspDiagonal M ρ ∘ₗ inducedFiniteCoordinateEquiv M ρ := by
  apply LinearMap.ext
  intro x
  funext q
  simp only [LinearMap.comp_apply]
  change inducedFiniteCoordinateEquiv M ρ
      (((inducedRepresentation M ρ ModularGroup.T) ^ M) x) q =
    fullWidthCuspDiagonal M ρ (inducedFiniteCoordinateEquiv M ρ x) q
  change inducedCoordinate M ρ (Quotient.out q)
      (((inducedRepresentation M ρ ModularGroup.T) ^ M) x) =
    _
  rw [fullWidthCuspDiagonal_apply]
  exact inducedCoordinate_translation_pow M ρ (Quotient.out q) x

private theorem pi_diagonal_isSemisimple {ι : Type*} [Finite ι]
    (f : ι → Module.End ℂ V) (hf : ∀ i, Module.End.IsSemisimple (f i)) :
    Module.End.IsSemisimple (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) := by
  let e : (ι → V) ≃ₗ[ℂ] (∀ i, Module.AEval' (f i)) :=
    LinearEquiv.piCongrRight fun i ↦ Module.AEval'.of (f i)
  let ep : Module.AEval' (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) ≃ₗ[ℂ[X]]
      (∀ i, Module.AEval' (f i)) :=
    LinearEquiv.ofAEval _ e fun x ↦ by
      ext i
      simp [e, Module.AEval'.X_smul_of]
  have (i : ι) : IsSemisimpleModule ℂ[X] (Module.AEval' (f i)) := hf i
  exact (ep.isSemisimpleModule_iff).mpr inferInstance

/-- The `M`-th power of native induced translation is semisimple: finite coordinates identify it
with the direct product of the semisimple full-width cusp blocks. -/
theorem inducedRepresentation_translation_pow_isSemisimple
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.End.IsSemisimple ((inducedRepresentation M ρ ModularGroup.T) ^ M) := by
  let e := inducedFiniteCoordinateEquiv M ρ
  have hd : (fullWidthCuspDiagonal M ρ).IsSemisimple :=
    pi_diagonal_isSemisimple
      (fun q ↦ scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)))
      (fun q ↦ scaledRepresentation_fullWidthCuspBlock_isSemisimple M ρ hT (Quotient.out q))
  exact (LinearEquiv.isSemisimple_iff _ _ e
    (inducedFiniteCoordinateEquiv_translation_pow M ρ)).mpr hd

/-- Native induced translation is injective, with left inverse supplied by `T⁻¹`. -/
theorem inducedRepresentation_translation_injective (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Function.Injective (inducedRepresentation M ρ ModularGroup.T) :=
  Function.LeftInverse.injective
      (g := inducedRepresentation M ρ ModularGroup.T⁻¹) fun x ↦ by
        simp

/-- Semisimplicity descends from the positive `M`-th power because induced translation is
invertible.  This supplies the translation hypothesis required for the actual cusp expansion. -/
theorem inducedRepresentation_translation_isSemisimple
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.End.IsSemisimple (inducedRepresentation M ρ ModularGroup.T) := by
  apply isSemisimple_of_pow_of_injective
    (f := inducedRepresentation M ρ ModularGroup.T) (n := M)
  · exact NeZero.pos M
  · exact inducedRepresentation_translation_injective M ρ
  · exact inducedRepresentation_translation_pow_isSemisimple M ρ hT

/-- The actual coinduced function.  Its `g`-coordinate is the right slash translate of the scaled
form by `g`; subgroup covariance is exactly the defining relation of `coindV`. -/
@[expose] def coinducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    ℍ → CoinducedCarrier M ρ := fun τ ↦
  ⟨fun g ↦ ((scale M F) ∣ᵥ[k] g) τ, by
    rw [Representation.mem_coindV]
    intro γ g
    rw [vslash_mul]
    have hγ : scale M F ∣ᵥ[k] (CongruenceSubgroup.Gamma0 M).subtype γ =
        fun τ : ℍ ↦ scaledRepresentation M ρ γ (scale M F τ) := hF γ
    rw [hγ, linearMap_vslash]
    ⟩

@[simp]
theorem coinducedForm_apply (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) (g : SL(2, ℤ)) :
    coinducedForm M k ρ F hF τ g = ((scale M F) ∣ᵥ[k] g) τ := by
  rfl

/-- The identity coordinate is exactly the original function evaluated at `Mτ`. -/
theorem coinducedForm_one (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    coinducedForm M k ρ F hF τ 1 = F (TauCeti.scaleGL M • τ) := by
  simp [coinducedForm]

/-- Full-group covariance of the actual coinduced function under the native coinduced
representation. -/
def coinducedTopRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (CoinducedCarrier M ρ) :=
  (coinducedRepresentation M ρ).comp (⊤ : Subgroup SL(2, ℤ)).subtype

theorem coinducedForm_covariant (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    Covariant k (⊤ : Subgroup SL(2, ℤ)) (coinducedTopRepresentation M ρ)
      (coinducedForm M k ρ F hF) := by
  intro δ
  funext τ
  apply Subtype.ext
  funext g
  change ((scale M F ∣ᵥ[k] g) ∣ᵥ[k] (δ : SL(2, ℤ))) τ =
    (scale M F ∣ᵥ[k] (g * (δ : SL(2, ℤ)))) τ
  rw [vslash_mul]

/-- Every concrete coordinate of the actual coinduced form is holomorphic. -/
theorem coinducedForm_coordinate_mdifferentiable (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ coinducedForm M k ρ F hF τ g) := by
  simpa only [coinducedForm_apply] using
    mdifferentiable_vslash k (scale M F) g (mdifferentiable_scale M F hhol)

/-- Once the scaled form's rational-cusp bounds have been obtained from the original bounds, every
concrete coordinate of the coinduced form inherits the corresponding bound.  The separate
`HasCuspExponentialGrowth k (scale M F)` premise is intentionally exposed here: the endpoint below
must discharge it by the `A g = δ b` rational-cusp reduction, rather than silently assuming growth
under arbitrary real Möbius transformations. -/
theorem coinducedForm_coordinate_exponentialGrowth (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hgrowth : HasCuspExponentialGrowth k (scale M F)) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ coinducedForm M k ρ F hF τ g) =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp (C * τ.im) := by
  simpa only [coinducedForm_apply] using hgrowth g a b

/-- Every concrete coinduced coordinate has exponential growth, derived from the original
full-group rational-cusp bounds through the explicit scaled-cusp reduction. -/
theorem coinducedForm_coordinate_exponentialGrowth_of_original
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ,
      (fun τ ↦ coinducedForm M k ρ F (scale_covariant M k ρ F hF) τ g)
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) :=
  coinducedForm_coordinate_exponentialGrowth M k ρ F
    (scale_covariant M k ρ F hF) (hgrowth.scale M k ρ F hF) g a b

/-- The actual level-raised form in Mathlib's native induced carrier.  Its finite-coordinate
content is the concrete `coinducedForm`, transported through the finite-index equivalence. -/
@[expose] noncomputable def inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) : ℍ → InducedCarrier M ρ := by
  classical
  exact fun τ ↦ (inducedCoinducedEquiv M ρ).symm (coinducedForm M k ρ F hF τ)

/-- Returning the native induced form to concrete coinduced coordinates recovers every slash
coordinate, not merely its dimension or a permutation model. -/
@[simp]
theorem inducedForm_toCoinduced (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedCoinducedEquiv M ρ (inducedForm M k ρ F hF τ) =
      coinducedForm M k ρ F hF τ := by
  simp [inducedForm]

/-- The identity coset block of the native induced form is exactly `F(Mτ)`. -/
theorem inducedForm_one (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedCoinducedEquiv M ρ (inducedForm M k ρ F hF τ) 1 =
      F (TauCeti.scaleGL M • τ) := by
  rw [inducedForm_toCoinduced, coinducedForm_one]

/-- At level one every concrete coordinate is the corresponding `ρ(g)`-translate of the
original form.  Thus induction from `Γ₀(1)` recovers the original representation, not merely
its identity coordinate. -/
theorem coinducedForm_level_one_apply (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) (τ : ℍ) (g : SL(2, ℤ)) :
    coinducedForm 1 k ρ F (scale_covariant 1 k ρ F hF) τ g = ρ g (F τ) := by
  have hg := congrFun (hF (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  simpa [coinducedForm, scale, TauCeti.scaleGL_one] using hg

/-- The same level-one identification, read through Mathlib's native induced carrier. -/
theorem inducedForm_level_one_coordinate (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) (τ : ℍ) (g : SL(2, ℤ)) :
    inducedCoordinate 1 ρ g
        (inducedForm 1 k ρ F (scale_covariant 1 k ρ F hF) τ) = ρ g (F τ) := by
  classical
  calc
    _ = coinducedForm 1 k ρ F (scale_covariant 1 k ρ F hF) τ g :=
      congrArg (fun x : CoinducedCarrier 1 ρ ↦ x g)
        (inducedForm_toCoinduced 1 k ρ F (scale_covariant 1 k ρ F hF) τ)
    _ = ρ g (F τ) := coinducedForm_level_one_apply k ρ F hF τ g

/-- Full-group covariance of the actual native induced form. -/
@[expose] noncomputable def inducedTopRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (InducedCarrier M ρ) :=
  (inducedRepresentation M ρ).comp (⊤ : Subgroup SL(2, ℤ)).subtype

theorem inducedForm_covariant (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    Covariant k (⊤ : Subgroup SL(2, ℤ)) (inducedTopRepresentation M ρ)
      (inducedForm M k ρ F hF) := by
  classical
  intro δ
  change
    (fun τ ↦ (inducedCoinducedEquiv M ρ).symm.toLinearMap
      (coinducedForm M k ρ F hF τ)) ∣ᵥ[k] (δ : SL(2, ℤ)) = _
  rw [linearMap_vslash]
  funext τ
  rw [congrFun (coinducedForm_covariant M k ρ F hF δ) τ]
  exact Rep.hom_comm_apply
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv (δ : SL(2, ℤ)) _

/-- Every native induced coordinate is holomorphic.  This is the intrinsic coordinatewise
holomorphy statement before choosing any norm or basis on the finite induced carrier. -/
theorem inducedForm_coordinate_mdifferentiable (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ inducedCoordinate M ρ g (inducedForm M k ρ F hF τ)) := by
  classical
  simpa only [inducedCoordinate_apply, inducedForm_toCoinduced] using
    coinducedForm_coordinate_mdifferentiable M k ρ F hF hhol g

/-- The same rational-cusp bound in Mathlib's native induced coordinates. -/
theorem inducedForm_coordinate_exponentialGrowth (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hgrowth : HasCuspExponentialGrowth k (scale M F)) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ inducedCoordinate M ρ g (inducedForm M k ρ F hF τ))
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  simpa only [inducedCoordinate_apply, inducedForm_toCoinduced, coinducedForm_apply] using
    hgrowth g a b

/-- The native induced coordinates inherit the same bounds directly from the original form. -/
theorem inducedForm_coordinate_exponentialGrowth_of_original
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ,
      (fun τ ↦ inducedCoordinate M ρ g
        (inducedForm M k ρ F (scale_covariant M k ρ F hF) τ))
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) :=
  inducedForm_coordinate_exponentialGrowth M k ρ F
    (scale_covariant M k ρ F hF) (hgrowth.scale M k ρ F hF) g a b

end TauCeti.ScaledRepresentationInduction

namespace TauCeti.ScaledRepresentationInduction.Expansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The identity block remains exactly `F(Mτ)`, and its width-one local parameter is exactly
`q(τ)^M`.  This records the original level-raising scaling independently of the later eigenbasis
change, which may mix the finite induced coordinates. -/
theorem inducedForm_identityBlock_and_qParam_scale
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    ((Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom
        (inducedForm M k ρ F hF τ)) 1 = F (TauCeti.scaleGL M • τ) ∧
      Function.Periodic.qParam 1 (((TauCeti.scaleGL M • τ : ℍ) : ℂ)) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ M := by
  exact ⟨inducedForm_one M k ρ F hF τ, qParam_scaleGL_smul 1 τ⟩


/-! ### Linearity and injectivity of the actual induction construction -/

/-- Coinduction is additive in the original form. -/
theorem coinducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    coinducedForm M k ρ (F + G)
        (by simpa only [scale_add] using covariant_add k _ _ _ _ hF hG) =
      coinducedForm M k ρ F hF + coinducedForm M k ρ G hG := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_add]

/-- Coinduction is complex-linear in the original form. -/
theorem coinducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    coinducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using covariant_smul k _ _ c _ hF) =
      c • coinducedForm M k ρ F hF := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_smul, smul_smul, mul_comm]

/-- The actual level-raising/coinduction construction is injective. -/
theorem coinducedForm_injective (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : coinducedForm M k ρ F hF = coinducedForm M k ρ G hG) : F = G := by
  apply scale_injective M
  funext τ
  have hτ := congrFun h τ
  have h₁ := congrArg (fun x : CoinducedCarrier M ρ ↦ x 1) hτ
  simpa [coinducedForm] using h₁

/-- The native induced construction is additive. -/
theorem inducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    inducedForm M k ρ (F + G)
        (by simpa only [scale_add] using covariant_add k _ _ _ _ hF hG) =
      inducedForm M k ρ F hF + inducedForm M k ρ G hG := by
  classical
  funext τ
  change (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ (F + G) _ τ) =
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ F hF τ) +
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ G hG τ)
  rw [congrFun (coinducedForm_add M k ρ F G hF hG) τ, Pi.add_apply, map_add]

/-- The native induced construction is complex-linear. -/
theorem inducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    inducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using covariant_smul k _ _ c _ hF) =
      c • inducedForm M k ρ F hF := by
  classical
  funext τ
  change (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ (c • F) _ τ) =
    c • (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ F hF τ)
  rw [congrFun (coinducedForm_smul M k ρ c F hF) τ, Pi.smul_apply, map_smul]

/-- The native induced construction is injective. -/
theorem inducedForm_injective (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : inducedForm M k ρ F hF = inducedForm M k ρ G hG) : F = G := by
  classical
  apply coinducedForm_injective M k ρ F G hF hG
  funext τ
  rw [← inducedForm_toCoinduced M k ρ F hF τ,
    ← inducedForm_toCoinduced M k ρ G hG τ, h]

end TauCeti.ScaledRepresentationInduction.Expansion
