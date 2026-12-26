/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.GenusOne
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Manifold
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.Slash
public import TauCeti.NumberTheory.ModularForms.Siegel.Weight
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Algebra.Group.AutomorphyFactor.Map
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Topology
import TauCeti.NumberTheory.ModularForms.Basic

/-!
# Slash operators for Siegel modular forms

Let `ρ : GL_g(ℂ) → GL(V)` be a representation (the weight). The positive similitude group
`GSp⁺_{2g}(ℝ)` acts on functions `f : H_g → V` on the Siegel upper half space by the **slash
operator** `(f ∣_ρ γ)(Ω) = ρ(C Ω + D)⁻¹ f(γ · Ω)` for `γ = [[A, B], [C, D]]`, where
`C Ω + D = j(γ, Ω)` is the automorphy factor (`TauCeti.SiegelUpperHalfSpace.autFactor`). The
cocycle relation `j(γ δ, Ω) = j(γ, δ · Ω) j(δ, Ω)` makes this a right action,
`f ∣ (γ δ) = (f ∣ γ) ∣ δ`, so it is a Mathlib `SlashAction` indexed by the representation, and
Mathlib's notation `f ∣[ρ] γ` applies. It is the slash action
`TauCeti.AutomorphicBundles.slashActionOfAutomorphyFactor` of the automorphy factors `ρ ∘ j`.
The symplectic group `Sp_{2g}(ℝ)`, and through it every arithmetic subgroup, acts through its
inclusion in `GSp⁺_{2g}(ℝ)`. A Siegel modular form of weight `ρ` for `Γ ≤ Sp_{2g}(ℝ)` is a
holomorphic `f` with `f ∣[ρ] γ = f` for `γ ∈ Γ` and a growth condition.

For a holomorphic weight `ρ` (`TauCeti.SiegelModularForm.Weight`), slashing preserves holomorphy
(`TauCeti.SiegelModularForm.mdifferentiable_slash`): in the upper-triangular chart of `H_g`, the
factor `Ω ↦ ρ(C Ω + D)⁻¹` is the holomorphic matrix function of `ρ` composed with the inverse of the
holomorphic automorphy factor. Slashing also commutes with equivariant products
(`TauCeti.SiegelModularForm.map₂_slash`), which is how products of forms are formed.

Since `-1` acts trivially on `H_g` with automorphy factor `-1`, the slash by `-1` is the value-wise
action of `ρ(-1)` (`TauCeti.SiegelModularForm.slash_of_coe_eq_neg_one`); this is the source of the
parity constraints on Siegel modular forms. For the scalar weight `det^k`
(`TauCeti.detPowerRep ℂ g k`) the slash is `det(C Ω + D)^{-k} f(γ · Ω)`; it is multiplicative
in the weight, `(f h) ∣_{k+l} γ = (f ∣_k γ) (h ∣_l γ)`, so products of invariant functions of
scalar weights `k` and `l` are invariant of weight `k + l`.

For the Hecke operators the slash is twisted by a power of the multiplier `μ(γ)`:
`f ∣_{ρ,e} γ = μ(γ)^e (f ∣_ρ γ)` (`TauCeti.SiegelModularForm.multiplierSlash`). It is again a right
action, it agrees with `f ∣_ρ γ` on `Sp_{2g}(ℝ)`, and changing the exponent multiplies it by a power
of `μ(γ)`. In genus one, with `ρ = det^k` and `e = k - 1`, it is Mathlib's weight-`k` slash
`f ∣[k] γ` of `GL (Fin 2) ℝ` on the upper half plane, whose factor `|det γ|^{k-1}` is
`μ(γ)^{k-1}` (`TauCeti.SiegelModularForm.multiplierSlash_detPowerRep_comp_symm`).

## Main definitions

* The instance `SlashAction (Representation ℂ (GL (Fin g) ℂ) V) (GSpPos (Fin g) ℝ) (H_g → V)`,
  with `TauCeti.SiegelModularForm.slash_apply`, and the same action of `GLSymplectic (Fin g) ℝ`,
  with `TauCeti.SiegelModularForm.GLSymplectic_slash_apply`.
* `TauCeti.SiegelModularForm.multiplierSlash ρ e γ f`: the slash `μ(γ)^e (f ∣_ρ γ)` twisted by the
  `e`-th power of the multiplier, with `TauCeti.SiegelModularForm.multiplierSlash_apply`.

## Main results

* `TauCeti.SiegelModularForm.smul_slash`, `TauCeti.SiegelModularForm.GLSymplectic_smul_slash`:
  the slash is complex-linear.
* `TauCeti.SiegelModularForm.slash_inclusion`: `Sp_{2g}(ℝ)` slashes through `GSp⁺_{2g}(ℝ)`.
* `TauCeti.SiegelModularForm.mdifferentiable_slash`,
  `TauCeti.SiegelModularForm.GLSymplectic_mdifferentiable_slash`: for a holomorphic weight,
  slashing preserves holomorphy.
* `TauCeti.SiegelModularForm.map₂_slash`: slashing commutes with equivariant products.
* `TauCeti.SiegelModularForm.slash_of_coe_eq_neg_one`,
  `TauCeti.SiegelModularForm.GLSymplectic_slash_of_coe_eq_neg_one`: `f ∣_ρ (-1) = ρ(-1) ∘ f`.
* `TauCeti.SiegelModularForm.slash_detPowerRep_apply` and
  `TauCeti.SiegelModularForm.mul_slash_detPowerRep`: the scalar-weight slash and its
  multiplicativity in the weight.
* `TauCeti.SiegelModularForm.multiplierSlash_mul`, `multiplierSlash_one`: the twisted slash is a
  right action; `multiplierSlash_inclusion`: it is the slash on `Sp_{2g}(ℝ)`;
  `multiplierSlash_exponent_add`: changing the exponent multiplies it by a power of `μ(γ)`.
* `TauCeti.SiegelModularForm.multiplierSlash_detPowerRep_comp_symm`: in genus one the twisted
  scalar slash is Mathlib's `f ∣[k] γ`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §§3, 16: the slash operators and their normalization for Hecke operators.
-/

public section

open Matrix UpperHalfPlane
open scoped ModularForm

namespace TauCeti.SiegelModularForm

open SiegelUpperHalfSpace

variable {g : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-! ### The slash action -/

/-- The **slash action** of `GSp⁺_{2g}(ℝ)` on functions `f : H_g → V` in weight `ρ`:
`(f ∣_ρ γ)(Ω) = ρ(C Ω + D)⁻¹ f(γ · Ω)`. -/
@[no_expose]
noncomputable instance : SlashAction (Representation ℂ (GL (Fin g) ℂ) V) (GSpPos (Fin g) ℝ)
    (SiegelUpperHalfSpace g → V) :=
  AutomorphicBundles.slashActionOfAutomorphyFactor fun ρ ↦ autFactor.map ρ.asGroupHom

/-- The value of a slashed function: `(f ∣_ρ γ)(Ω) = ρ(C Ω + D)⁻¹ f(γ · Ω)`. -/
theorem slash_apply (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GSpPos (Fin g) ℝ)
    (f : SiegelUpperHalfSpace g → V) (Ω : SiegelUpperHalfSpace g) :
    (f ∣[ρ] γ) Ω = ρ (autFactor γ Ω)⁻¹ (f (γ • Ω)) := by
  rw [AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply
    (fun ρ : Representation ℂ (GL (Fin g) ℂ) V ↦ autFactor.map ρ.asGroupHom)]
  simp [← map_inv, Units.smul_def, Representation.asGroupHom_apply]

/-- The slashed function is `Ω ↦ ρ(C Ω + D)⁻¹ f(γ · Ω)`. -/
theorem slash_def (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GSpPos (Fin g) ℝ)
    (f : SiegelUpperHalfSpace g → V) :
    f ∣[ρ] γ = fun Ω ↦ ρ (autFactor γ Ω)⁻¹ (f (γ • Ω)) :=
  funext (slash_apply ρ γ f)

/-- **The slash is complex-linear.** -/
@[simp]
theorem smul_slash (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GSpPos (Fin g) ℝ) (c : ℂ)
    (f : SiegelUpperHalfSpace g → V) : (c • f) ∣[ρ] γ = c • f ∣[ρ] γ :=
  AutomorphicBundles.slashActionOfAutomorphyFactor_map_smul
    (fun ρ : Representation ℂ (GL (Fin g) ℂ) V ↦ autFactor.map ρ.asGroupHom) ρ γ c f

/-- The slash action of the real symplectic group `Sp_{2g}(ℝ)`, through its inclusion in
`GSp⁺_{2g}(ℝ)`. -/
noncomputable instance : SlashAction (Representation ℂ (GL (Fin g) ℂ) V)
    (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g → V) :=
  monoidHomSlashAction (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ))

/-- An element of `Sp_{2g}(ℝ)` slashes as its image in `GSp⁺_{2g}(ℝ)`. -/
@[simp]
theorem slash_inclusion (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GLSymplectic (Fin g) ℝ)
    (f : SiegelUpperHalfSpace g → V) :
    f ∣[ρ] Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ = f ∣[ρ] γ :=
  (rfl)

/-- The value of a function slashed by `γ ∈ Sp_{2g}(ℝ)`: `(f ∣_ρ γ)(Ω) = ρ(C Ω + D)⁻¹ f(γ · Ω)`. -/
theorem GLSymplectic_slash_apply (ρ : Representation ℂ (GL (Fin g) ℂ) V)
    (γ : GLSymplectic (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) (Ω : SiegelUpperHalfSpace g) :
    (f ∣[ρ] γ) Ω =
      ρ (autFactor (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ) Ω)⁻¹
        (f (γ • Ω)) := by
  rw [← slash_inclusion, slash_apply, inclusion_smul]

/-- **The slash by `Sp_{2g}(ℝ)` is complex-linear.** -/
@[simp]
theorem GLSymplectic_smul_slash (ρ : Representation ℂ (GL (Fin g) ℂ) V)
    (γ : GLSymplectic (Fin g) ℝ) (c : ℂ) (f : SiegelUpperHalfSpace g → V) :
    (c • f) ∣[ρ] γ = c • f ∣[ρ] γ := by
  rw [← slash_inclusion, smul_slash, slash_inclusion]

/-- **The slash by `-1` is `ρ(-1)`**: `-1` fixes every point of `H_g` and has automorphy factor
`-1`, so `(f ∣_ρ (-1))(Ω) = ρ(-1)⁻¹ f(Ω) = ρ(-1) f(Ω)`. -/
theorem slash_of_coe_eq_neg_one (ρ : Representation ℂ (GL (Fin g) ℂ) V) {γ : GSpPos (Fin g) ℝ}
    (hγ : (((γ : GL (Fin g ⊕ Fin g) ℝ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = -1)
    (f : SiegelUpperHalfSpace g → V) : f ∣[ρ] γ = fun Ω ↦ ρ (-1) (f Ω) := by
  rw [← neg_one_smul ℝ] at hγ
  have hj (Ω : SiegelUpperHalfSpace g) : autFactor γ Ω = -1 :=
    Units.ext <| by
      rw [coe_autFactor_of_coe_eq_smul_one hγ, Units.val_neg, Units.val_one]
      simp
  funext Ω
  rw [slash_apply, hj, inv_neg_one, smul_eq_self_of_coe_eq_smul_one (neg_ne_zero.2 one_ne_zero) hγ]

/-- **The slash by `-1 ∈ Sp_{2g}(ℝ)` is `ρ(-1)`**: `(f ∣_ρ (-1))(Ω) = ρ(-1) f(Ω)`. -/
theorem GLSymplectic_slash_of_coe_eq_neg_one (ρ : Representation ℂ (GL (Fin g) ℂ) V)
    {γ : GLSymplectic (Fin g) ℝ}
    (hγ : (((γ : GL (Fin g ⊕ Fin g) ℝ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = -1)
    (f : SiegelUpperHalfSpace g → V) : f ∣[ρ] γ = fun Ω ↦ ρ (-1) (f Ω) := by
  rw [← slash_inclusion]
  exact slash_of_coe_eq_neg_one ρ hγ f

/-! ### Holomorphy -/

section Holomorphy

open scoped Manifold ContDiff

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- For a holomorphic weight `ρ`, `γ ∈ GSp⁺_{2g}(ℝ)` and a vector `v`, the map
`Ω ↦ ρ(C Ω + D)⁻¹ v` is holomorphic on `H_g`. -/
theorem mdifferentiable_rep_autFactor_inv_apply (ρ : Weight (Fin g) W) (γ : GSpPos (Fin g) ℝ)
    (v : W) :
    MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, W) fun Ω ↦ ρ.rep (autFactor γ Ω)⁻¹ v := by
  obtain ⟨μ, hμ, hγ⟩ := GSpPos.mem_iff'.1 γ.property
  set M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
    ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
  have hval (Ω : SiegelUpperHalfSpace g) :
      ((autFactor γ Ω)⁻¹ : GL (Fin g) ℂ) =
        (siegelFactor M (ofUpperEntries (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ))))⁻¹ := by
    rw [ofUpperEntries_upperEntries_coe, coe_units_inv, coe_autFactor]
  intro Ω
  have hA : DifferentiableAt ℂ (fun u : Coordinates g ↦ (siegelFactor M (ofUpperEntries u))⁻¹)
      (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)) :=
    (analyticAt_matrix_iff.2 fun i j ↦ AnalyticAt.matrix_inv_apply
      (fun k l ↦
        ((analyticAt_siegelFactor M _).comp (analyticAt_ofUpperEntries _)).matrix_apply k l)
      (isUnit_det_siegelFactor_ofUpperEntries hγ hμ.ne' Ω).ne_zero i j).differentiableAt
  have hρ := ρ.differentiableAt_matrixFun v (autFactor γ Ω)⁻¹
  rw [hval] at hρ
  have hchart : MDifferentiableAt 𝓘(ℂ, Coordinates g) 𝓘(ℂ, Coordinates g)
      (fun Ω' : SiegelUpperHalfSpace g ↦ upperEntries (Ω' : Matrix (Fin g) (Fin g) ℂ)) Ω :=
    contMDiff_upperEntries.mdifferentiableAt one_ne_zero
  refine (DifferentiableAt.comp_mdifferentiableAt
    (f := fun Ω' : SiegelUpperHalfSpace g ↦ upperEntries (Ω' : Matrix (Fin g) (Fin g) ℂ))
    (hρ.comp (f := fun u : Coordinates g ↦ (siegelFactor M (ofUpperEntries u))⁻¹) _ hA)
    hchart).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Ω' ↦ ?_)
  simp only [Function.comp_apply, ← hval, Representation.matrixFun_coe]

/-- **Slashing preserves holomorphy.** For a holomorphic weight `ρ` and `γ ∈ GSp⁺_{2g}(ℝ)`, if
`f` is holomorphic on `H_g` then so is `f ∣_ρ γ`. -/
theorem mdifferentiable_slash (ρ : Weight (Fin g) W) (γ : GSpPos (Fin g) ℝ)
    {f : SiegelUpperHalfSpace g → W} (hf : MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, W) f) :
    MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, W) (f ∣[ρ.rep] γ) := by
  -- Expand `f(γ • Ω)` in a basis `b` of `W`: `(f ∣_ρ γ)(Ω) = ∑ i, fᵢ(γ • Ω) ρ(C Ω + D)⁻¹ bᵢ`.
  let b := Module.finBasis ℂ W
  have hfγ : MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, W) fun Ω ↦ f (γ • Ω) :=
    hf.comp ((contMDiff_const_smul (I := 𝓘(ℂ, Coordinates g)) (n := ω) γ).mdifferentiable
      (by simp))
  have hsum : f ∣[ρ.rep] γ =
      ∑ i, fun Ω ↦ b.coord i (f (γ • Ω)) • ρ.rep (autFactor γ Ω)⁻¹ (b i) := by
    funext Ω
    rw [slash_apply, Finset.sum_apply, ← b.sum_repr (f (γ • Ω)), map_sum]
    simp
  rw [hsum]
  exact MDifferentiable.sum fun i _ ↦ MDifferentiable.fun_smul
    ((LinearMap.toContinuousLinearMap (b.coord i)).differentiable.comp_mdifferentiable hfγ)
    (mdifferentiable_rep_autFactor_inv_apply ρ γ (b i))

/-- **Slashing by `Sp_{2g}(ℝ)` preserves holomorphy.** -/
theorem GLSymplectic_mdifferentiable_slash (ρ : Weight (Fin g) W) (γ : GLSymplectic (Fin g) ℝ)
    {f : SiegelUpperHalfSpace g → W} (hf : MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, W) f) :
    MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, W) (f ∣[ρ.rep] γ) := by
  rw [← slash_inclusion]
  exact mdifferentiable_slash ρ _ hf

end Holomorphy

/-- **Slashing commutes with equivariant products.** If `B : V → W → U` satisfies
`σ(A) B(v, w) = B(ρ(A) v, ρ'(A) w)` for every `A ∈ GL_g(ℂ)`, then the slash of
`Ω ↦ B(f(Ω), h(Ω))` in weight `σ` is `Ω ↦ B((f ∣_ρ γ)(Ω), (h ∣_ρ' γ)(Ω))`. -/
theorem map₂_slash {W U : Type*} [AddCommMonoid W] [Module ℂ W] [AddCommMonoid U] [Module ℂ U]
    (ρ : Representation ℂ (GL (Fin g) ℂ) V) (ρ' : Representation ℂ (GL (Fin g) ℂ) W)
    (σ : Representation ℂ (GL (Fin g) ℂ) U) (B : V → W → U)
    (hB : ∀ A v w, σ A (B v w) = B (ρ A v) (ρ' A w)) (γ : GSpPos (Fin g) ℝ)
    (f : SiegelUpperHalfSpace g → V) (h : SiegelUpperHalfSpace g → W) :
    (fun Ω ↦ B (f Ω) (h Ω)) ∣[σ] γ = fun Ω ↦ B ((f ∣[ρ] γ) Ω) ((h ∣[ρ'] γ) Ω) := by
  funext Ω
  simp only [slash_apply, hB]

/-! ### Scalar weight -/

/-- **The slash in scalar weight `det^k`**: `(f ∣_k γ)(Ω) = det(C Ω + D)^{-k} f(γ · Ω)`. -/
theorem slash_detPowerRep_apply (k : ℤ) (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    (f ∣[detPowerRep ℂ g k] γ) Ω =
      (siegelFactor (γ : GL (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ)).det ^ (-k) *
        f (γ • Ω) := by
  rw [slash_apply, detPowerRep_apply]
  simp [GeneralLinearGroup.val_det_apply]

/-- **The scalar slash is multiplicative**: `(f h) ∣_{k + l} γ = (f ∣_k γ) (h ∣_l γ)`. -/
theorem mul_slash_detPowerRep (k l : ℤ) (γ : GSpPos (Fin g) ℝ)
    (f h : SiegelUpperHalfSpace g → ℂ) :
    (f * h) ∣[detPowerRep ℂ g (k + l)] γ =
      f ∣[detPowerRep ℂ g k] γ * h ∣[detPowerRep ℂ g l] γ := by
  have hj (Ω : SiegelUpperHalfSpace g) :
      (siegelFactor (γ : GL (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ)).det ≠ 0 :=
    (SiegelUpperHalfSpace.isUnit_det_siegelFactor γ Ω).ne_zero
  funext Ω
  simp only [Pi.mul_apply, slash_detPowerRep_apply, neg_add, zpow_add₀ (hj Ω)]
  ring

/-! ### The slash twisted by a power of the multiplier -/

section Multiplier

variable [NeZero g]

/-- The slash twisted by the `e`-th power of the multiplier,
`(f ∣_{ρ,e} γ)(Ω) = μ(γ)^e ρ(C Ω + D)⁻¹ f(γ · Ω)`. With `e = ∑ λᵢ - g(g+1)/2` for the highest
weight `λ` of `ρ` this is the normalization of the Hecke operators; on `Sp_{2g}(ℝ)` it is the
slash `f ∣_ρ γ` (`TauCeti.SiegelModularForm.multiplierSlash_inclusion`). -/
noncomputable def multiplierSlash (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) : SiegelUpperHalfSpace g → V :=
  ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e • f ∣[ρ] γ

/-- The twisted slash is `μ(γ)^e` times the slash. -/
theorem multiplierSlash_def (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e γ f = ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e • f ∣[ρ] γ :=
  (rfl)

/-- The value of the twisted slash: `(f ∣_{ρ,e} γ)(Ω) = μ(γ)^e ρ(C Ω + D)⁻¹ f(γ · Ω)`. -/
theorem multiplierSlash_apply (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) (Ω : SiegelUpperHalfSpace g) :
    multiplierSlash ρ e γ f Ω =
      ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e • ρ (autFactor γ Ω)⁻¹ (f (γ • Ω)) := by
  rw [multiplierSlash_def, Pi.smul_apply, slash_apply]

/-- The twisted slash by the identity is the identity. -/
@[simp]
theorem multiplierSlash_one (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (f : SiegelUpperHalfSpace g → V) : multiplierSlash ρ e 1 f = f := by
  simp [multiplierSlash_def]

/-- **The twisted slash is a right action**: `f ∣_{ρ,e} (γ δ) = (f ∣_{ρ,e} γ) ∣_{ρ,e} δ`. -/
theorem multiplierSlash_mul (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ δ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e (γ * δ) f = multiplierSlash ρ e δ (multiplierSlash ρ e γ f) := by
  simp only [multiplierSlash_def, SlashAction.slash_mul, smul_slash, map_mul, Units.val_mul,
    Complex.ofReal_mul, mul_zpow, mul_smul,
    smul_comm (((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e)]

/-- The twisted slash is additive. -/
@[simp]
theorem multiplierSlash_add (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f f' : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e γ (f + f') = multiplierSlash ρ e γ f + multiplierSlash ρ e γ f' := by
  simp [multiplierSlash_def]

/-- The twisted slash is complex-linear. -/
@[simp]
theorem multiplierSlash_smul (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (c : ℂ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e γ (c • f) = c • multiplierSlash ρ e γ f := by
  simp only [multiplierSlash_def, smul_slash, smul_comm c]

/-- **On `Sp_{2g}(ℝ)` the twisted slash is the slash**, since symplectic matrices have
multiplier `1`. -/
@[simp]
theorem multiplierSlash_inclusion (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GLSymplectic (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ) f =
      f ∣[ρ] γ := by
  simp [multiplierSlash_def]

/-- **Changing the exponent scales the twisted slash by a power of the multiplier**:
`f ∣_{ρ,e+e'} γ = μ(γ)^{e'} (f ∣_{ρ,e} γ)`. -/
theorem multiplierSlash_exponent_add (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e e' : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ (e + e') γ f =
      ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e' • multiplierSlash ρ e γ f := by
  have hμ : ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (GSpPos.multiplier_pos γ).ne'
  rw [multiplierSlash_def, multiplierSlash_def, zpow_add₀ hμ, mul_comm, mul_smul]

end Multiplier

/-! ### Genus one -/

/-- **In genus one the twisted scalar slash is Mathlib's slash**: for `γ ∈ GSp⁺_2(ℝ)` and
`f : ℍ → ℂ`, the slash `f ∣_{det^k, k-1} γ` of `f` read on `H_1` is Mathlib's weight-`k` slash
`f ∣[k] γ` of `γ` read as a `2 × 2` matrix, `det(γ)^{k-1} (c τ + d)^{-k} f(γ τ)`. -/
theorem multiplierSlash_detPowerRep_comp_symm (k : ℤ) (γ : GSpPos (Fin 1) ℝ)
    (f : UpperHalfPlane → ℂ) :
    multiplierSlash (detPowerRep ℂ 1 k) (k - 1) γ (f ∘ siegelUpperHalfSpaceOneEquiv.symm) =
      (f ∣[k] GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv
        (γ : GL (Fin 1 ⊕ Fin 1) ℝ)) ∘ siegelUpperHalfSpaceOneEquiv.symm := by
  have hdet := GSpPos.det_reindex_pos γ
  funext Ω
  simp only [Function.comp_apply, multiplierSlash_def, Pi.smul_apply, slash_detPowerRep_apply,
    smul_eq_mul, ModularForm.slash_apply_of_det_pos k hdet, GeneralLinearGroup.val_det_apply,
    abs_of_pos hdet, GSpPos.multiplier_eq_det_reindex, det_siegelFactor_eq_denom,
    siegelUpperHalfSpaceOneEquiv_symm_smul, coe_siegelUpperHalfSpaceOneEquiv_symm_apply]
  ring

end TauCeti.SiegelModularForm
