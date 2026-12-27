/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Slash
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Asymptotics.FiniteCoordinates
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Scaling and inducing vector-valued modular forms

This module constructs the representation carried by `τ ↦ F (M τ)` on `Γ₀(M)` and its
concrete coinduced finite-coset model. `Forms` assembles the actual induced functions: their
`g`-coordinate is the weight-`k` slash translate of the scaled form by `g`. For a finite-index
subgroup the coinduced model is canonically isomorphic to Mathlib's induced representation.

The slash convention here is a **right** action.  Subgroup covariance `f ∣ h = ρ(h) f` gives
the defining relation `x(hg) = ρ(h) x(g)` in `Representation.coindV`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, arXiv:2109.09040, Definition 7.3.1
  and Remark 7.3.2, pp. 688–689. These give the right slash convention,
  vertical-strip growth and the shifted expansions for semisimple translation.
-/

public noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.VectorValuedModularForm
open scoped Manifold MatrixGroups

namespace TauCeti.ScaledRepresentationInduction


variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation:100 f " ∣ᵥ[" k "] " γ:100 => vslash k f γ

/-- The representation of `Γ₀(M)` obtained by conjugation by `diag(M,1)` and applying `ρ`. -/
def scaledRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (CongruenceSubgroup.Gamma0 M) V :=
  ρ.comp (conjScaleGamma0 (dvd_refl M))

/-- The scaled representation evaluates through the integral scale-conjugation map. -/
@[simp]
theorem scaledRepresentation_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (γ : CongruenceSubgroup.Gamma0 M) :
    scaledRepresentation M ρ γ = ρ (conjScaleGamma0 (dvd_refl M) γ) := by rfl

/-- Scaling the argument of a vector-valued function. -/
def scale (M : ℕ) [NeZero M] (f : ℍ → V) : ℍ → V :=
  fun τ ↦ f (TauCeti.scaleGL M • τ)

omit [AddCommGroup V] [Module ℂ V] in
/-- The scaled function evaluates the original function at the scaled upper-half-plane point. -/
@[simp]
theorem scale_apply (M : ℕ) [NeZero M] (f : ℍ → V) (τ : ℍ) :
    scale M f τ = f (TauCeti.scaleGL M • τ) := by rfl

omit [Module ℂ V] in
/-- Scaling the zero coefficient-valued function gives the zero function. -/
@[simp]
theorem scale_zero (M : ℕ) [NeZero M] : scale M (0 : ℍ → V) = 0 := by
  ext τ
  rfl

omit [Module ℂ V] in
/-- Scaling preserves addition of coefficient-valued functions. -/
@[simp]
theorem scale_add (M : ℕ) [NeZero M] (f g : ℍ → V) :
    scale M (f + g) = scale M f + scale M g := by
  ext τ
  rfl

/-- Scaling commutes with complex scalar multiplication. -/
@[simp]
theorem scale_smul (M : ℕ) [NeZero M] (c : ℂ) (f : ℍ → V) :
    scale M (c • f) = c • scale M f := by
  ext τ
  rfl

/-- Scaling the argument by `diag(M,1)` preserves vector-valued holomorphy. -/
theorem mdifferentiable_scale {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : ℕ) [NeZero M] (f : ℍ → W) (hf : MDiff f) :
    MDiff (scale M f) := by
  exact hf.comp (UpperHalfPlane.mdifferentiable_smul TauCeti.val_det_scaleGL_pos)

omit [AddCommGroup V] [Module ℂ V] in
/-- Scaling by a positive integer is injective, since `diag(M,1)` acts bijectively on `ℍ`. -/
theorem scale_injective (M : ℕ) [NeZero M] :
    Function.Injective (scale M : (ℍ → V) → ℍ → V) := by
  intro f g h
  funext τ
  have hτ := congrFun h ((TauCeti.scaleGL M)⁻¹ • τ)
  simpa [scale, ← mul_smul] using hτ

/-- The integral conjugate of a subgroup element carries the corresponding scaled point. -/
theorem conjScaleGamma0_smul_scale (M : ℕ) [NeZero M]
    (γ : CongruenceSubgroup.Gamma0 M) (τ : ℍ) :
    conjScaleGamma0 (dvd_refl M) γ • (TauCeti.scaleGL M • τ) =
      TauCeti.scaleGL M • ((γ : SL(2, ℤ)) • τ) := by
  rw [conjScaleGamma0_apply]
  exact conjScale_smul_scaleGL_smul _ _ _ _

/-- The same conjugation preserves the weight automorphy factor after scaling. -/
theorem denom_conjScaleGamma0_scale (M : ℕ) [NeZero M]
    (γ : CongruenceSubgroup.Gamma0 M) (τ : ℍ) :
    UpperHalfPlane.denom (conjScaleGamma0 (dvd_refl M) γ)
        (TauCeti.scaleGL M • τ : ℍ) =
      UpperHalfPlane.denom (γ : SL(2, ℤ)) τ := by
  rw [conjScaleGamma0_apply]
  exact denom_conjScale_scaleGL_smul _ _ _ _

/-- The scaled form is slash covariant under the conjugated coefficient representation. -/
theorem isSlashCovariant_scale (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) :
    IsSlashCovariant k (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ) (scale M F) := by
  rw [isSlashCovariant_iff] at hF ⊢
  intro γ
  funext τ
  have h := congrFun (hF
    (⟨conjScaleGamma0 (dvd_refl M) γ, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ))))
    (TauCeti.scaleGL M • τ)
  simp only [vslash_apply, scale_apply, scaledRepresentation_apply]
  rw [← conjScaleGamma0_smul_scale M γ τ,
    ← denom_conjScaleGamma0_scale M γ τ]
  simpa [vslash_apply, scaledRepresentation] using h

/-- The slash of a scaled function factors through an integral cusp representative and
the remaining real matrix of positive determinant. -/
theorem scale_vslash_factorization (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (g δ : SL(2, ℤ)) (β : GL (Fin 2) ℝ)
    (hβ : TauCeti.scaleGL M * mapGL ℝ g = mapGL ℝ δ * β)
    (hβpos : 0 < β.det.val) :
    scale M F ∣ᵥ[k] g = fun τ ↦ ρ δ (vslashGL k F β τ) := by
  have hscale : scale M F ∣ᵥ[k] g =
      vslashGL k F (TauCeti.scaleGL M * mapGL ℝ g) := by
    ext τ
    have hden : UpperHalfPlane.denom (TauCeti.scaleGL M * mapGL ℝ g) τ =
        UpperHalfPlane.denom g τ := by
      rw [UpperHalfPlane.denom_cocycle_σ, TauCeti.denom_scaleGL]
      simp [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    rw [vslash_apply, scale_apply, vslashGL_apply, hden, mul_smul]
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ModularGroup.sl_moeb]
  rw [isSlashCovariant_iff] at hF
  have hδ : vslashGL k F (mapGL ℝ δ) = fun τ ↦ ρ δ (F τ) := by
    ext τ
    simpa only [vslashGL_apply, vslash_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      ModularGroup.sl_moeb, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using
      congrFun (hF (⟨δ, Subgroup.mem_top δ⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  rw [hscale, hβ, vslashGL_mul_of_det_pos k F (mapGL ℝ δ) β hβpos, hδ,
    linearMap_vslashGL]

/-- Scaling a slash-covariant form preserves exponential growth on strips at each cusp. -/
theorem _root_.TauCeti.VectorValuedModularForm.HasCuspExponentialGrowth.scale
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) :
    HasCuspExponentialGrowth k (scale M F) := by
  rw [hasCuspExponentialGrowth_iff] at hgrowth ⊢
  intro g
  obtain ⟨δ, ha, hc⟩ := g.exists_scaled_cusp_reduction (t := M)
  let β := (mapGL ℝ δ)⁻¹ * (TauCeti.scaleGL M * mapGL ℝ g)
  obtain ⟨-, hβtri, -⟩ := g.scaled_cusp_upperTriangular δ ha hc
  have hβfactor : TauCeti.scaleGL M * mapGL ℝ g = mapGL ℝ δ * β := by
    simp [β]
  have hβdet : (β.det : ℝ) = M := by simp [β]
  have hβpos : 0 < β.det.val := by
    rw [hβdet]
    exact_mod_cast NeZero.pos M
  have hC : HasStripExponentialGrowth F := by
    simpa only [vslash_one] using hgrowth (1 : SL(2, ℤ))
  have hβgrowth := hasStripExponentialGrowth_vslashGL_of_upperTriangular k F β hβtri hC
  rw [hasStripExponentialGrowth_iff] at hβgrowth ⊢
  intro a b
  obtain ⟨C, hc⟩ := hβgrowth a b
  refine ⟨C, ?_⟩
  rw [scale_vslash_factorization M k ρ F hF g δ β hβfactor hβpos]
  exact (ρ δ).isBigO_comp hc

/-- The scaled coefficient representation still has central identity. -/
theorem scaledRepresentation_negOne (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (hρ : ρ (-1) = 1) :
    scaledRepresentation M ρ (CongruenceSubgroup.Gamma0.negOne M) = 1 := by
  simp [scaledRepresentation, hρ]

/-! ### General finite-index induction

The declarations in this section are purely algebraic and apply to an arbitrary finite-index
subgroup and coefficient representation.  The scaled `Γ₀(M)` construction below is their
specialization. -/

namespace General

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The coinduced carrier of a representation of a subgroup. -/
abbrev CoinducedCarrier (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :=
  Representation.coindV Γ.subtype σ

/-- Coinduction of a subgroup representation to `SL₂(ℤ)`. -/
def coinducedRepresentation (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :
    Representation ℂ SL(2, ℤ) (CoinducedCarrier Γ σ) :=
  Representation.coind Γ.subtype σ

/-- The general coinduced representation is Mathlib's right-translation representation. -/
theorem coinducedRepresentation_def (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :
    coinducedRepresentation Γ σ = Representation.coind Γ.subtype σ := by
  rfl

/-- Coinduction acts by right translation on the evaluation argument. -/
@[simp]
theorem coinducedRepresentation_apply (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (δ g : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedRepresentation Γ σ δ x g = x (g * δ) :=
  Representation.coe_coind_apply Γ.subtype σ δ g x

/-- The carrier of the representation induced from a finite-index subgroup. -/
abbrev InducedCarrier (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :=
  Representation.IndV Γ.subtype σ

/-- The right-coset coordinate index of a subgroup. -/
abbrev RightCosetIndex (Γ : Subgroup SL(2, ℤ)) :=
  Quotient (QuotientGroup.rightRel Γ)

/-- Induction of a subgroup representation to `SL₂(ℤ)`. -/
noncomputable def inducedRepresentation (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) : Representation ℂ SL(2, ℤ) (InducedCarrier Γ σ) :=
  Representation.ind Γ.subtype σ

/-- The general induced representation is Mathlib's native induced action. -/
theorem inducedRepresentation_def (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :
    inducedRepresentation Γ σ = Representation.ind Γ.subtype σ := by
  rfl

/-- The finite-index induction–coinduction equivalence intertwines the induced actions. -/
theorem indCoindEquiv_inducedRepresentation (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (δ : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    Representation.indCoindEquiv σ (inducedRepresentation Γ σ δ x) =
      coinducedRepresentation Γ σ δ (Representation.indCoindEquiv σ x) := by
  classical
  exact Representation.IntertwiningMap.isIntertwining _ _
    (Representation.indCoindEquiv σ).toIntertwiningMap δ x

/-- Evaluation is a linear coordinate on a coinduced carrier. -/
def coinducedCoordinate (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W)
    (g : SL(2, ℤ)) : CoinducedCarrier Γ σ →ₗ[ℂ] W :=
  LinearMap.proj g ∘ₗ (Representation.coindV Γ.subtype σ).subtype

/-- A coinduced coordinate evaluates at its group argument. -/
@[simp]
theorem coinducedCoordinate_apply (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (g : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedCoordinate Γ σ g x = x g := by
  rfl

/-- Coinduced coordinates jointly determine their carrier element. -/
theorem coinducedCoordinate_ext (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) {x y : CoinducedCarrier Γ σ}
    (h : ∀ g, coinducedCoordinate Γ σ g x = coinducedCoordinate Γ σ g y) : x = y := by
  apply Subtype.ext
  funext g
  exact h g

/-- Left multiplication by a subgroup element acts through the coefficient representation. -/
@[simp]
theorem coinducedCoordinate_subgroup (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (γ : Γ) (g : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedCoordinate Γ σ ((γ : SL(2, ℤ)) * g) x =
      σ γ (coinducedCoordinate Γ σ g x) :=
  x.property γ g

/-- The full-group action moves a coinduced coordinate by right multiplication. -/
@[simp]
theorem coinducedCoordinate_action (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (g δ : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedCoordinate Γ σ g (coinducedRepresentation Γ σ δ x) =
      coinducedCoordinate Γ σ (g * δ) x := by
  simpa only [coinducedCoordinate_apply] using coinducedRepresentation_apply Γ σ δ g x

/-- A coordinate on the induced carrier, transported through induction–coinduction. -/
noncomputable def inducedCoordinate (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (g : SL(2, ℤ)) : InducedCarrier Γ σ →ₗ[ℂ] W :=
  by
    classical
    exact coinducedCoordinate Γ σ g ∘ₗ
      (Representation.indCoindEquiv σ).toLinearEquiv.toLinearMap

/-- An induced coordinate evaluates the corresponding coinduced function. -/
@[simp]
theorem inducedCoordinate_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (g : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    inducedCoordinate Γ σ g x = Representation.indCoindEquiv σ x g := by
  classical
  rfl

/-- Induced coordinates jointly determine their carrier element. -/
theorem inducedCoordinate_ext (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) {x y : InducedCarrier Γ σ}
    (h : ∀ g, inducedCoordinate Γ σ g x = inducedCoordinate Γ σ g y) : x = y := by
  classical
  apply (Representation.indCoindEquiv σ).toLinearEquiv.injective
  apply coinducedCoordinate_ext Γ σ
  intro g
  change inducedCoordinate Γ σ g x = inducedCoordinate Γ σ g y
  exact h g

/-- The full-group action moves an induced coordinate by right multiplication. -/
@[simp]
theorem inducedCoordinate_action (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (g δ : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    inducedCoordinate Γ σ g (inducedRepresentation Γ σ δ x) =
      inducedCoordinate Γ σ (g * δ) x := by
  classical
  rw [inducedCoordinate_apply, inducedCoordinate_apply,
    indCoindEquiv_inducedRepresentation, coinducedRepresentation_apply]

/-- Left multiplication by a subgroup element acts on induced coordinates through `σ`. -/
@[simp]
theorem inducedCoordinate_subgroup (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (γ : Γ) (g : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    inducedCoordinate Γ σ ((γ : SL(2, ℤ)) * g) x =
      σ γ (inducedCoordinate Γ σ g x) := by
  classical
  rw [inducedCoordinate_apply, inducedCoordinate_apply]
  exact coinducedCoordinate_subgroup Γ σ γ g _

end General

/-- The native coinduced carrier for the scaled coefficient representation.  For the finite-index
subgroup `Γ₀(M)`, Mathlib's `Rep.indCoindIso` identifies this carrier with native induction. -/
abbrev CoinducedCarrier (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :=
  General.CoinducedCarrier (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)

/-- The native full-group coinduced representation. -/
def coinducedRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ SL(2, ℤ) (CoinducedCarrier M ρ) :=
  General.coinducedRepresentation (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)

/-- The concrete coinduced representation is Mathlib's right-translation representation. -/
theorem coinducedRepresentation_def (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    coinducedRepresentation M ρ =
      Representation.coind (CongruenceSubgroup.Gamma0 M).subtype (scaledRepresentation M ρ) := by
  rfl

/-- The coinduced action shifts the evaluation argument by right multiplication. -/
@[simp]
theorem coinducedRepresentation_apply (M : ℕ) (ρ : Representation ℂ SL(2, ℤ) V)
    (δ g : SL(2, ℤ)) (x : CoinducedCarrier M ρ) :
    coinducedRepresentation M ρ δ x g = x (g * δ) :=
  General.coinducedRepresentation_apply (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) δ g x

/-- The native induced carrier `Representation.IndV` of the scaled coefficient representation. -/
abbrev InducedCarrier (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :=
  General.InducedCarrier (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)

/-- The right cosets of `Γ₀(M)` in `SL(2, ℤ)`. -/
abbrev RightCosetIndex (M : ℕ) :=
  General.RightCosetIndex (CongruenceSubgroup.Gamma0 M)

/-- The native representation induced from the conjugated coefficient representation. -/
noncomputable def inducedRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ SL(2, ℤ) (InducedCarrier M ρ) :=
  General.inducedRepresentation (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)

/-- The induced representation uses Mathlib's native action on the induced carrier. -/
theorem inducedRepresentation_def (M : ℕ) (ρ : Representation ℂ SL(2, ℤ) V) :
    inducedRepresentation M ρ = Representation.ind (CongruenceSubgroup.Gamma0 M).subtype
      (scaledRepresentation M ρ) := by
  rfl

open Classical in
/-- The induction--coinduction equivalence intertwines the two native representations. -/
theorem indCoindEquiv_inducedRepresentation (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (δ : SL(2, ℤ)) (x : InducedCarrier M ρ) :
    Representation.indCoindEquiv (scaledRepresentation M ρ)
        (inducedRepresentation M ρ δ x) =
      coinducedRepresentation M ρ δ
        (Representation.indCoindEquiv (scaledRepresentation M ρ) x) := by
  classical
  rw [inducedRepresentation_def, coinducedRepresentation_def]
  exact Representation.IntertwiningMap.isIntertwining _ _
    (Representation.indCoindEquiv (scaledRepresentation M ρ)).toIntertwiningMap δ x

/-- Central identity on the scaled coefficient representation induces central identity on the
concrete coinduced representation. -/
theorem coinducedRepresentation_negOne (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (hρ : ρ (-1) = 1) :
    coinducedRepresentation M ρ (-1) = 1 := by
  ext x g
  simp only [coinducedRepresentation_apply, one_apply_eq_self]
  have hx := x.property (CongruenceSubgroup.Gamma0.negOne M) g
  rw [show g * (-1) = (-1) * g by simp]
  simpa [scaledRepresentation_negOne M ρ hρ] using hx

/-- Central identity also holds on Mathlib's native induced representation. -/
theorem inducedRepresentation_negOne (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (hρ : ρ (-1) = 1) :
    inducedRepresentation M ρ (-1) = 1 := by
  classical
  apply LinearMap.ext
  intro x
  apply (Representation.indCoindEquiv (scaledRepresentation M ρ)).toLinearEquiv.injective
  change Representation.indCoindEquiv (scaledRepresentation M ρ)
      (inducedRepresentation M ρ (-1) x) =
    Representation.indCoindEquiv (scaledRepresentation M ρ) x
  rw [indCoindEquiv_inducedRepresentation, coinducedRepresentation_negOne M ρ hρ]
  rfl

/-- Evaluation at a group element is a linear coordinate on the concrete coinduced carrier. -/
def coinducedCoordinate (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ)) :
    CoinducedCarrier M ρ →ₗ[ℂ] V :=
  General.coinducedCoordinate (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ) g

/-- A coinduced coordinate evaluates the carrier function at the specified group element. -/
theorem coinducedCoordinate_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ))
    (x : CoinducedCarrier M ρ) : coinducedCoordinate M ρ g x = x g :=
  General.coinducedCoordinate_apply (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) g x

/-- All group coordinates jointly determine an element of the coinduced carrier. -/
theorem coinducedCoordinate_ext (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) {x y : CoinducedCarrier M ρ}
    (h : ∀ g, coinducedCoordinate M ρ g x = coinducedCoordinate M ρ g y) : x = y :=
  General.coinducedCoordinate_ext (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) h

/-- The coefficient block at `γg` is the scaled coefficient action on the block at `g`. -/
@[simp]
theorem coinducedCoordinate_subgroup (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (γ : CongruenceSubgroup.Gamma0 M)
    (g : SL(2, ℤ)) (x : CoinducedCarrier M ρ) :
    coinducedCoordinate M ρ ((γ : SL(2, ℤ)) * g) x =
      scaledRepresentation M ρ γ (coinducedCoordinate M ρ g x) :=
  General.coinducedCoordinate_subgroup (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) γ g x

/-- The full-group action moves a coordinate by right multiplication. -/
@[simp]
theorem coinducedCoordinate_action (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g δ : SL(2, ℤ))
    (x : CoinducedCarrier M ρ) :
    coinducedCoordinate M ρ g (coinducedRepresentation M ρ δ x) =
      coinducedCoordinate M ρ (g * δ) x :=
  General.coinducedCoordinate_action (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) g δ x

/-- A linear coordinate on the native induced carrier, obtained through the finite-index
induction/coinduction equivalence. -/
noncomputable def inducedCoordinate (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ)) :
    InducedCarrier M ρ →ₗ[ℂ] V := by
  classical
  exact General.inducedCoordinate (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ) g

open Classical in
/-- An induced coordinate evaluates its image under the native induction–coinduction equivalence. -/
theorem inducedCoordinate_apply (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ)) (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ g x =
      (Representation.indCoindEquiv (scaledRepresentation M ρ) x) g :=
  by
    classical
    exact General.inducedCoordinate_apply (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) g x

/-- All induced coordinates jointly determine an element of the native induced carrier. -/
theorem inducedCoordinate_ext (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) {x y : InducedCarrier M ρ}
    (h : ∀ g, inducedCoordinate M ρ g x = inducedCoordinate M ρ g y) : x = y := by
  classical
  apply General.inducedCoordinate_ext (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)
  intro g
  simpa only [inducedCoordinate] using h g

/-- Native induction has exactly the same right-multiplication transition blocks as the concrete
coinduced coordinates. -/
@[simp]
theorem inducedCoordinate_action (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g δ : SL(2, ℤ))
    (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ g (inducedRepresentation M ρ δ x) =
      inducedCoordinate M ρ (g * δ) x := by
  classical
  simpa only [inducedCoordinate, inducedRepresentation] using
    General.inducedCoordinate_action (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) g δ x

/-- Left multiplication by a subgroup element acts on the induced coordinate by
the scaled coefficient representation. -/
@[simp]
theorem inducedCoordinate_subgroup (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (γ : CongruenceSubgroup.Gamma0 M)
    (g : SL(2, ℤ)) (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ ((γ : SL(2, ℤ)) * g) x =
      scaledRepresentation M ρ γ (inducedCoordinate M ρ g x) := by
  classical
  simpa only [inducedCoordinate] using
    General.inducedCoordinate_subgroup (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) γ g x

end TauCeti.ScaledRepresentationInduction
