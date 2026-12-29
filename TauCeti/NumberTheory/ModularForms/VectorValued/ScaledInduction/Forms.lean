/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.ScaledInduction.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.Induction.Forms
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.ConjGL
import TauCeti.RepresentationTheory.Semisimple.Operators

/-!
# Translation semisimplicity and scaled induced forms

The finite-coset model from `Basic` gives the translation blocks of the induced representation
and the covariance, holomorphy and strip growth of the induced form. See `Basic` for the
conventions from Calegari–Dimitrov–Tang, Definition 7.3.1 and Remark 7.3.2.

Semisimplicity of the induced translation operator is specific to the level-raising setup. The
remaining results specialize `ModularForms.VectorValued.Induction.Forms`, which induces forms
from an arbitrary finite-index subgroup, to `Γ₀(M)` and the scaled form `scale M F`.
-/

public noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.VectorValuedModularForm
open scoped Manifold MatrixGroups

namespace TauCeti.ScaledRepresentationInduction


variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation:100 f " ∣ᵥ[" k "] " γ:100 => vslash k f γ

/-- Conjugating the full-width translation `Tᴹ` by any integral cusp representative lands in
`Γ₀(M)`.  These are the diagonal coefficient blocks of the `M`-th power of the induced
translation operator. -/
def fullWidthCuspBlock (M : ℕ) (g : SL(2, ℤ)) :
    CongruenceSubgroup.Gamma0 M :=
  ⟨g * ModularGroup.T ^ M * g⁻¹, by
    rw [show ModularGroup.T ^ M = ModularGroup.T ^ (M : ℤ) by simp]
    rw [TauCeti.conj_T_zpow_mem_Gamma0_iff]
    exact ⟨g 1 0 ^ 2, by ring⟩⟩

/-- The full-width cusp block has underlying matrix conjugate to the M-th power of translation. -/
@[simp]
theorem fullWidthCuspBlock_coe (M : ℕ) (g : SL(2, ℤ)) :
    (fullWidthCuspBlock M g : SL(2, ℤ)) = g * ModularGroup.T ^ M * g⁻¹ := by
  rfl

/-- The scaled full-width cusp block is conjugate in `SL₂(ℤ)` to `Tᵉ²`,
where `e = gcd(g₁₀, M)`. -/
theorem exists_conjScale_fullWidthCuspBlock_eq_conj_T_pow (M : ℕ) [NeZero M]
    (g : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ),
      conjScaleGamma0 (dvd_refl M) (fullWidthCuspBlock M g) =
        δ * ModularGroup.T ^ ((Int.gcd (g 1 0) M) ^ 2) * δ⁻¹ := by
  obtain ⟨δ, hδ⟩ := g.exists_scaleGL_conj_T_pow_eq M 1
  refine ⟨δ, mapGL_injective (S := ℝ) ?_⟩
  rw [conjScaleGamma0_apply, ← mapGL_conjScale, fullWidthCuspBlock_coe]
  simpa only [mul_one, one_mul] using hδ

/-- Every diagonal block of the `M`-th power of induced translation is semisimple. -/
theorem isSemisimple_scaledRepresentation_fullWidthCuspBlock
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) (g : SL(2, ℤ)) :
    Module.End.IsSemisimple
      (scaledRepresentation M ρ (fullWidthCuspBlock M g)) := by
  rw [scaledRepresentation_apply]
  obtain ⟨δ, hδ⟩ := exists_conjScale_fullWidthCuspBlock_eq_conj_T_pow M g
  rw [hδ]
  exact ρ.isSemisimple_conj_pow hT δ ((Int.gcd (g 1 0) M) ^ 2)

/-- Right multiplication by `Tᴹ` returns every coordinate to its original right coset, with
coefficient action `ρ_M(gTᴹg⁻¹)` in that coordinate. -/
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

/-- The diagonal operator whose blocks are the scaled cusp stabilizer actions. -/
noncomputable def fullWidthCuspDiagonal (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Module.End ℂ (RightCosetIndex M → V) :=
  LinearMap.pi fun q ↦
    scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)) ∘ₗ LinearMap.proj q

/-- The diagonal cusp action applies the scaled representation in each right-coset coordinate. -/
@[simp]
theorem fullWidthCuspDiagonal_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (x : RightCosetIndex M → V)
    (q : RightCosetIndex M) :
    fullWidthCuspDiagonal M ρ x q =
      scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)) (x q) := by
  simp [fullWidthCuspDiagonal]

/-- In finite coordinates, the `M`-th power of induced translation is exactly the diagonal
operator formed from the scaled coefficient blocks. -/
theorem indVEquivPi_comp_inducedRepresentation_T_pow (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation.indVEquivPi (scaledRepresentation M ρ) ∘ₗ
      (inducedRepresentation M ρ ModularGroup.T) ^ M =
      fullWidthCuspDiagonal M ρ ∘ₗ Representation.indVEquivPi (scaledRepresentation M ρ) := by
  classical
  apply LinearMap.ext
  intro x
  funext q
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fullWidthCuspDiagonal_apply,
    Representation.indVEquivPi_apply, inducedCoordinate_apply] using
      inducedCoordinate_translation_pow M ρ q.out x

/-- The `M`-th power of the induced translation operator is semisimple. -/
theorem isSemisimple_inducedRepresentation_T_pow
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.End.IsSemisimple ((inducedRepresentation M ρ ModularGroup.T) ^ M) := by
  let e := Representation.indVEquivPi (scaledRepresentation M ρ)
  let : Finite (RightCosetIndex M) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel
      (CongruenceSubgroup.Gamma0 M)).symm
  have hd : (fullWidthCuspDiagonal M ρ).IsSemisimple :=
    Module.End.IsSemisimple.pi
      (fun q ↦ scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)))
      (fun q ↦ isSemisimple_scaledRepresentation_fullWidthCuspBlock M ρ hT (Quotient.out q))
  exact (LinearEquiv.isSemisimple_iff _ _ e
    (indVEquivPi_comp_inducedRepresentation_T_pow M ρ)).mpr hd

open LinearMap.GeneralLinearGroup in
/-- The induced translation operator is semisimple. -/
theorem isSemisimple_inducedRepresentation_T
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.End.IsSemisimple (inducedRepresentation M ρ ModularGroup.T) := by
  let g := (inducedRepresentation M ρ).asGroupHom ModularGroup.T
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hp : IsSemisimple (g ^ M) := by
    simpa only [isSemisimple_def, Units.val_pow_eq_pow_val, g,
      Representation.asGroupHom_apply] using
      isSemisimple_inducedRepresentation_T_pow M ρ hT
  have h := (isSemisimple_pow_iff hn g).mp hp
  simpa only [isSemisimple_def, g, Representation.asGroupHom_apply] using h

/-- Semisimplicity of the induced translation operator, phrased for the general induction of the
scaled coefficient representation.  This is the form consumed by the general cusp-expansion API. -/
theorem isSemisimple_inducedRepresentation_T_scaled
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.End.IsSemisimple (RepresentationInduction.inducedRepresentation
      (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ) ModularGroup.T) := by
  rw [← inducedRepresentation_eq]
  exact isSemisimple_inducedRepresentation_T M ρ hT

/-! ### Forms induced from an arbitrary finite-index subgroup -/


/-- The coinduced form.  Its `g`-coordinate is the right slash translate of the scaled
form by `g`; subgroup covariance is exactly the defining relation of `coindV`. -/
def coinducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    ℍ → CoinducedCarrier M ρ :=
  RepresentationInduction.coinducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF

/-- Each group coordinate of the coinduced form is the corresponding slash translate
of the scaled form. -/
@[simp]
theorem coinducedForm_apply (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) (g : SL(2, ℤ)) :
    coinducedForm M k ρ F hF τ g = ((scale M F) ∣ᵥ[k] g) τ :=
  RepresentationInduction.coinducedForm_apply (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF τ g

/-- The identity coordinate is exactly the original function evaluated at `Mτ`. -/
theorem coinducedForm_one (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    coinducedForm M k ρ F hF τ 1 = F (TauCeti.scaleGL M • τ) := by
  rw [coinducedForm_apply, vslash_one, scale_apply]

/-- The coinduced representation restricted to the top subgroup. -/
def coinducedTopRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (CoinducedCarrier M ρ) :=
  RepresentationInduction.coinducedTopRepresentation (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ)

/-- Restricting the coinduced representation to the top subgroup preserves its action. -/
@[simp]
theorem coinducedTopRepresentation_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g : (⊤ : Subgroup SL(2, ℤ))) :
    coinducedTopRepresentation M ρ g = coinducedRepresentation M ρ g := by
  simpa only [coinducedTopRepresentation, coinducedRepresentation_def,
    RepresentationInduction.coinducedRepresentation_def] using
    RepresentationInduction.coinducedTopRepresentation_apply (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) g

/-- The coinduced form satisfies full-group slash covariance. -/
theorem isSlashCovariant_coinducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ)) (coinducedTopRepresentation M ρ)
      (coinducedForm M k ρ F hF) :=
  RepresentationInduction.isSlashCovariant_coinducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF

/-- Every coordinate of the coinduced form is holomorphic. -/
theorem mdifferentiable_coinducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ coinducedForm M k ρ F hF τ g) :=
  RepresentationInduction.mdifferentiable_coinducedForm_coordinate (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF (mdifferentiable_scale M F hhol) g

/-- Each coinduced coordinate inherits the strip bound of the corresponding slash translate. -/
theorem exists_isBigO_exp_coinducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hgrowth : HasCuspExponentialGrowth k (scale M F)) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ coinducedForm M k ρ F hF τ g) =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp (C * τ.im) :=
  RepresentationInduction.exists_isBigO_exp_coinducedForm_coordinate (CongruenceSubgroup.Gamma0 M)
    k (scaledRepresentation M ρ) (scale M F) hF hgrowth g a b

/-- Every coinduced coordinate of a form with rational-cusp exponential growth is exponentially
bounded on each strip. -/
theorem exists_isBigO_exp_coinducedForm_coordinate_of_hasCuspExponentialGrowth
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) W)
    (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ,
      (fun τ ↦ coinducedForm M k ρ F (isSlashCovariant_scale M k ρ F hF) τ g)
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) :=
  exists_isBigO_exp_coinducedForm_coordinate M k ρ F
    (isSlashCovariant_scale M k ρ F hF) (hgrowth.scale M k ρ F hF) g a b

open Classical in
/-- The level-raised form in Mathlib's native induced carrier.  Its finite-coordinate
content is the concrete `coinducedForm`, transported through the finite-index equivalence. -/
noncomputable def inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (scale M F)) : ℍ → InducedCarrier M ρ :=
  RepresentationInduction.inducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF

open Classical in
/-- The induced form is transported through the inverse induction–coinduction equivalence. -/
theorem inducedForm_apply (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedForm M k ρ F hF τ =
      (Representation.indCoindEquiv (scaledRepresentation M ρ)).symm
        (coinducedForm M k ρ F hF τ) :=
  RepresentationInduction.inducedForm_apply (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF τ

/-- The level-raised coinduced form is the general coinduced form of the scaled function. -/
theorem coinducedForm_def (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    coinducedForm M k ρ F hF =
      RepresentationInduction.coinducedForm (CongruenceSubgroup.Gamma0 M) k
        (scaledRepresentation M ρ) (scale M F) hF := by
  rfl

open Classical in
/-- The level-raised induced form is the general induced form of the scaled function. -/
theorem inducedForm_def (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    inducedForm M k ρ F hF =
      RepresentationInduction.inducedForm (CongruenceSubgroup.Gamma0 M) k
        (scaledRepresentation M ρ) (scale M F) hF := by
  rfl

open Classical in
/-- Returning the native induced form to concrete coinduced coordinates recovers every slash
coordinate. -/
@[simp]
theorem indToCoind_inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    (_root_.Rep.of (scaledRepresentation M ρ)).indToCoind (inducedForm M k ρ F hF τ) =
      coinducedForm M k ρ F hF τ := by
  rw [← Representation.indCoindEquiv_apply]
  exact RepresentationInduction.indCoindEquiv_inducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF τ

/-- Each native induced coordinate is the corresponding coinduced slash coordinate. -/
@[simp]
theorem inducedCoordinate_inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) (g : SL(2, ℤ)) :
    inducedCoordinate M ρ g (inducedForm M k ρ F hF τ) =
      coinducedForm M k ρ F hF τ g := by
  classical
  rw [inducedCoordinate_def, inducedForm_def, coinducedForm_def]
  exact RepresentationInduction.inducedCoordinate_inducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF τ g

/-- The identity coset block of the native induced form is exactly `F(Mτ)`. -/
theorem inducedForm_one (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedCoordinate M ρ 1 (inducedForm M k ρ F hF τ) =
      F (TauCeti.scaleGL M • τ) := by
  rw [inducedCoordinate_inducedForm, coinducedForm_one]

/-- At level one every concrete coordinate is the corresponding `ρ(g)`-translate of the
original form. -/
theorem coinducedForm_level_one_apply (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) (τ : ℍ) (g : SL(2, ℤ)) :
    coinducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ g = ρ g (F τ) := by
  rw [isSlashCovariant_iff] at hF
  have hg := congrFun (hF (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  simpa only [coinducedForm_apply, vslash_apply, scale_apply, TauCeti.scaleGL_one, one_smul,
    MonoidHom.comp_apply, Subgroup.subtype_apply] using hg

/-- The same level-one identification, read through Mathlib's native induced carrier. -/
theorem inducedForm_level_one_coordinate (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) (τ : ℍ) (g : SL(2, ℤ)) :
    inducedCoordinate 1 ρ g
        (inducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ) = ρ g (F τ) := by
  classical
  calc
    _ = coinducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ g :=
      inducedCoordinate_inducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ g
    _ = ρ g (F τ) := coinducedForm_level_one_apply k ρ F hF τ g

/-- The induced representation restricted to the top subgroup. -/
noncomputable def inducedTopRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (InducedCarrier M ρ) :=
  RepresentationInduction.inducedTopRepresentation (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ)

/-- The restriction to the top subgroup acts by the original induced action. -/
@[simp]
theorem inducedTopRepresentation_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g : (⊤ : Subgroup SL(2, ℤ))) :
    inducedTopRepresentation M ρ g = inducedRepresentation M ρ g := by
  simpa only [inducedTopRepresentation, inducedRepresentation_def,
    RepresentationInduction.inducedRepresentation_def] using
    RepresentationInduction.inducedTopRepresentation_apply (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) g

/-- The induced form satisfies full-group slash covariance. -/
theorem isSlashCovariant_inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ)) (inducedTopRepresentation M ρ)
      (inducedForm M k ρ F hF) := by
  classical
  rw [inducedForm_def]
  exact RepresentationInduction.isSlashCovariant_inducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF

/-- Every native induced coordinate is holomorphic.  This is the intrinsic coordinatewise
holomorphy statement before choosing any norm or basis on the finite induced carrier. -/
theorem mdifferentiable_inducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ inducedCoordinate M ρ g (inducedForm M k ρ F hF τ)) := by
  classical
  simp only [inducedCoordinate_def, inducedForm_def]
  exact RepresentationInduction.mdifferentiable_inducedForm_coordinate (CongruenceSubgroup.Gamma0 M)
    k (scaledRepresentation M ρ) (scale M F) hF (mdifferentiable_scale M F hhol) g

/-- The same rational-cusp bound in Mathlib's native induced coordinates. -/
theorem exists_isBigO_exp_inducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hgrowth : HasCuspExponentialGrowth k (scale M F)) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ inducedCoordinate M ρ g (inducedForm M k ρ F hF τ))
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  simp only [inducedCoordinate_def, inducedForm_def]
  exact RepresentationInduction.exists_isBigO_exp_inducedForm_coordinate
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F) hF hgrowth g a b

/-- The native induced coordinates inherit the same bounds directly from the original form. -/
theorem exists_isBigO_exp_inducedForm_coordinate_of_hasCuspExponentialGrowth
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) W)
    (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ,
      (fun τ ↦ inducedCoordinate M ρ g
        (inducedForm M k ρ F (isSlashCovariant_scale M k ρ F hF) τ))
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) :=
  exists_isBigO_exp_inducedForm_coordinate M k ρ F
    (isSlashCovariant_scale M k ρ F hF) (hgrowth.scale M k ρ F hF) g a b

/-- Coinduction is additive in the original form. -/
theorem coinducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    coinducedForm M k ρ (F + G)
        (by simpa only [scale_add] using IsSlashCovariant.add k _ _ _ _ hF hG) =
      coinducedForm M k ρ F hF + coinducedForm M k ρ G hG := by
  rw [coinducedForm_def, coinducedForm_def, coinducedForm_def]
  refine Eq.trans ?_ (RepresentationInduction.coinducedForm_add (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) (scale M G) hF hG)
  congr 1
  exact scale_add M F G

/-- Coinduction is complex-linear in the original form. -/
theorem coinducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    coinducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using IsSlashCovariant.smul k _ _ c _ hF) =
      c • coinducedForm M k ρ F hF := by
  rw [coinducedForm_def, coinducedForm_def]
  refine Eq.trans ?_ (RepresentationInduction.coinducedForm_smul (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) c (scale M F) hF)
  congr 1
  exact scale_smul M c F

/-- The level-raising and coinduction construction is injective. -/
theorem eq_of_coinducedForm_eq (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : coinducedForm M k ρ F hF = coinducedForm M k ρ G hG) : F = G :=
  scale_injective M (RepresentationInduction.eq_of_coinducedForm_eq (CongruenceSubgroup.Gamma0 M)
    k (scaledRepresentation M ρ) (scale M F) (scale M G) hF hG h)

/-- The native induced construction is additive. -/
theorem inducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    inducedForm M k ρ (F + G)
        (by simpa only [scale_add] using IsSlashCovariant.add k _ _ _ _ hF hG) =
      inducedForm M k ρ F hF + inducedForm M k ρ G hG := by
  classical
  rw [inducedForm_def, inducedForm_def, inducedForm_def]
  refine Eq.trans ?_ (RepresentationInduction.inducedForm_add (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) (scale M G) hF hG)
  congr 1
  exact scale_add M F G

/-- The native induced construction is complex-linear. -/
theorem inducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    inducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using IsSlashCovariant.smul k _ _ c _ hF) =
      c • inducedForm M k ρ F hF := by
  classical
  rw [inducedForm_def, inducedForm_def]
  refine Eq.trans ?_ (RepresentationInduction.inducedForm_smul (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) c (scale M F) hF)
  congr 1
  exact scale_smul M c F

/-- The native induced construction is injective. -/
theorem eq_of_inducedForm_eq (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : inducedForm M k ρ F hF = inducedForm M k ρ G hG) : F = G := by
  classical
  rw [inducedForm_def, inducedForm_def] at h
  exact scale_injective M (RepresentationInduction.eq_of_inducedForm_eq
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F) (scale M G) hF hG h)

end TauCeti.ScaledRepresentationInduction
